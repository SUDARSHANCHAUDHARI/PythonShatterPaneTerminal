#!/usr/bin/env python3
"""A pane of glass in a steel frame in an old tiled room: click it and it shatters (truecolor half blocks, no dependencies).

Run:       python3 shatterpane.py [--pieces few|many] [--force F] [--bounce B] [--seed N]
Snapshot:  python3 shatterpane.py --at 2.5 [same options]   (one plain-text frame; the pane is hit at t = 0)
Checks:    python3 shatterpane.py --selftest | --dump-fracture | --dump-physics

Keys:  Enter break · P pieces · Up/Down force · Left/Right bounce · R new pane · Space pause · Q/Esc quit
Mouse: click the glass and it breaks from that point.

The PAGE section below is a line-for-line port of the pure code in the three.js page
(ThreeJSShatterPane/index.html): polyArea, clipRect, fracture, breakAt's shard set-up, contact, stepShards and the
three.js r170 Vector3/Quaternion methods they call. checks/js-twin.mjs runs the page's own functions and compares.
"""
import argparse
import base64
import json
import math
import os
import random
import re
import select
import shutil
import signal
import struct
import sys
import time
import zlib

try:
    import termios
    import tty
except ImportError:  # non-POSIX: run without keyboard or mouse controls
    termios = tty = None

CONTROL = False      # --selftest-control: clipping off and the contact impulse reversed, so the checks must fail


def lehmer(seed):
    """The seeded rand of the page's checks/fracture-check.mjs: s = s * 16807 % 2147483647, returned as s / 2147483647."""
    s = seed

    def rand():
        nonlocal s
        s = (s * 16807) % 2147483647
        return s / 2147483647
    return rand


# ================================ JS MATH ================================
# The shard physics is chaotic: two bounces that differ in the last bit of one sin() are centimetres apart two seconds
# later. CPython's libm and V8 round differently in the last bit (measured: 4-35% of inputs, see the twin check), so the
# PAGE code below calls these instead of math.*: Math.hypot exactly as V8 computes it (a Kahan sum, bit-identical to
# node's), and fdlibm's sin, cos, exp and atan2. checks/js-twin.mjs installs the same fdlibm functions into the page's
# Math, so both sides run the same arithmetic and agree to the last bit.
def _words(x):
    b = struct.unpack("<Q", struct.pack("<d", x))[0]
    hi = b >> 32
    return (hi - (1 << 32) if hi & 0x80000000 else hi), b & 0xFFFFFFFF


def _from_words(hi, lo):
    return struct.unpack("<d", struct.pack("<Q", ((hi & 0xFFFFFFFF) << 32) | (lo & 0xFFFFFFFF)))[0]


def js_hypot(a, b):
    """V8's Math.hypot for two arguments: normalise by the larger, Kahan-sum the squares."""
    a, b = abs(a), abs(b)
    if a != a or b != b:
        return math.inf if math.inf in (a, b) else math.nan
    mx = a if a > b else b
    if mx == math.inf:
        return math.inf
    if mx == 0:
        return 0.0
    s = comp = 0.0
    for v in (a, b):
        n = v / mx
        summand = n * n - comp
        pre = s + summand
        comp = (pre - s) - summand
        s = pre
    return math.sqrt(s) * mx


_S1, _S2, _S3, _S4, _S5, _S6 = (-1.66666666666666324348e-01, 8.33333333332248946124e-03, -1.98412698298579493134e-04,
                                2.75573137070700676789e-06, -2.50507602534068634195e-08, 1.58969099521155010221e-10)
_C1, _C2, _C3, _C4, _C5, _C6 = (4.16666666666666019037e-02, -1.38888888888741095749e-03, 2.48015872894767294178e-05,
                                -2.75573143513906633035e-07, 2.08757232129817482790e-09, -1.13596475577881948265e-11)


def _k_sin(x, y, iy):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix < 0x3E400000 and int(x) == 0:
        return x
    z = x * x
    v = z * x
    r = _S2 + z * (_S3 + z * (_S4 + z * (_S5 + z * _S6)))
    if iy == 0:
        return x + v * (_S1 + z * r)
    return x - ((z * (0.5 * y - v * r) - y) - v * _S1)


def _k_cos(x, y):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix < 0x3E400000 and int(x) == 0:
        return 1.0
    z = x * x
    r = z * (_C1 + z * (_C2 + z * (_C3 + z * (_C4 + z * (_C5 + z * _C6)))))
    if ix < 0x3FD33333:
        return 1.0 - (0.5 * z - (z * r - x * y))
    qx = 0.28125 if ix > 0x3FE90000 else _from_words(ix - 0x00200000, 0)
    iz = 0.5 * z - qx
    a = 1.0 - qx
    return a - (iz - (z * r - x * y))


_NPIO2_HW = [0x3FF921FB, 0x400921FB, 0x4012D97C, 0x401921FB, 0x401F6A7A, 0x4022D97C, 0x4025FDBB, 0x402921FB,
             0x402C463A, 0x402F6A7A, 0x4031475C, 0x4032D97C, 0x40346B9C, 0x4035FDBB, 0x40378FDB, 0x403921FB,
             0x403AB41B, 0x403C463A, 0x403DD85A, 0x403F6A7A, 0x40407E4C, 0x4041475C, 0x4042106C, 0x4042D97C,
             0x4043A28C, 0x40446B9C, 0x404534AC, 0x4045FDBB, 0x4046C6CB, 0x40478FDB, 0x404858EB, 0x404921FB]
_INVPIO2 = 6.36619772367581382433e-01
_PIO2_1, _PIO2_1T = 1.57079632673412561417e+00, 6.07710050650619224932e-11
_PIO2_2, _PIO2_2T = 6.07710050630396597660e-11, 2.02226624879595063154e-21
_PIO2_3, _PIO2_3T = 2.02226624871116645580e-21, 8.47842766036889956997e-32


def _rem_pio2(x):
    """x = n pi/2 + y0 + y1 for |x| up to 2^19 pi/2 (fdlibm's medium-size reduction)."""
    hx = _words(x)[0]
    ix = hx & 0x7FFFFFFF
    if ix < 0x4002D97C:
        if hx > 0:
            z = x - _PIO2_1
            if ix != 0x3FF921FB:
                y0 = z - _PIO2_1T
                return 1, y0, (z - y0) - _PIO2_1T
            z -= _PIO2_2
            y0 = z - _PIO2_2T
            return 1, y0, (z - y0) - _PIO2_2T
        z = x + _PIO2_1
        if ix != 0x3FF921FB:
            y0 = z + _PIO2_1T
            return -1, y0, (z - y0) + _PIO2_1T
        z += _PIO2_2
        y0 = z + _PIO2_2T
        return -1, y0, (z - y0) + _PIO2_2T
    if ix > 0x413921FB:
        return None                     # past 2^19 pi/2: only a runaway (the control run) gets here
    t = abs(x)
    n = int(t * _INVPIO2 + 0.5)
    fn = float(n)
    r = t - fn * _PIO2_1
    w = fn * _PIO2_1T
    if n < 32 and ix != _NPIO2_HW[n - 1]:
        y0 = r - w
    else:
        j = ix >> 20
        y0 = r - w
        i = j - ((_words(y0)[0] >> 20) & 0x7FF)
        if i > 16:
            t = r
            w = fn * _PIO2_2
            r = t - w
            w = fn * _PIO2_2T - ((t - r) - w)
            y0 = r - w
            i = j - ((_words(y0)[0] >> 20) & 0x7FF)
            if i > 49:
                t = r
                w = fn * _PIO2_3
                r = t - w
                w = fn * _PIO2_3T - ((t - r) - w)
                y0 = r - w
    y1 = (r - y0) - w
    if hx < 0:
        return -n, -y0, -y1
    return n, y0, y1


def js_sin(x):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return _k_sin(x, 0.0, 0)
    if ix >= 0x7FF00000:
        return x - x
    red = _rem_pio2(x)
    if red is None:
        return math.sin(x)
    n, y0, y1 = red
    n &= 3
    if n == 0:
        return _k_sin(y0, y1, 1)
    if n == 1:
        return _k_cos(y0, y1)
    if n == 2:
        return -_k_sin(y0, y1, 1)
    return -_k_cos(y0, y1)


def js_cos(x):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return _k_cos(x, 0.0)
    if ix >= 0x7FF00000:
        return x - x
    red = _rem_pio2(x)
    if red is None:
        return math.cos(x)
    n, y0, y1 = red
    n &= 3
    if n == 0:
        return _k_cos(y0, y1)
    if n == 1:
        return -_k_sin(y0, y1, 1)
    if n == 2:
        return -_k_cos(y0, y1)
    return _k_sin(y0, y1, 1)


_LN2HI, _LN2LO = (6.93147180369123816490e-01, -6.93147180369123816490e-01), (1.90821492927058770002e-10, -1.90821492927058770002e-10)
_INVLN2 = 1.44269504088896338700e+00
_P1, _P2, _P3, _P4, _P5 = (1.66666666666666019037e-01, -2.77777777770155933842e-03, 6.61375632143793436117e-05,
                           -1.65339022054652515390e-06, 4.13813679705723846039e-08)


def js_exp(x):
    hx = _words(x)[0]
    xsb = (hx >> 31) & 1
    hx &= 0x7FFFFFFF
    if hx >= 0x40862E42:
        return math.exp(x)            # |x| >= 709.78: overflow, underflow or not finite (never reached here)
    k, hi, lo = 0, 0.0, 0.0
    if hx > 0x3FD62E42:
        if hx < 0x3FF0A2B2:
            if x == 1.0:
                return 2.718281828459045
            hi = x - _LN2HI[xsb]
            lo = _LN2LO[xsb]
            k = 1 - xsb - xsb
        else:
            k = int(_INVLN2 * x + (0.5, -0.5)[xsb])
            t = float(k)
            hi = x - t * _LN2HI[0]
            lo = t * _LN2LO[0]
        x = hi - lo
    elif hx < 0x3E300000:
        return 1.0 + x
    t = x * x
    twopk = _from_words(0x3FF00000 + (k << 20), 0) if k >= -1021 else _from_words(0x3FF00000 + ((k + 1000) << 20), 0)
    c = x - t * (_P1 + t * (_P2 + t * (_P3 + t * (_P4 + t * _P5))))
    if k == 0:
        return 1.0 - ((x * c) / (c - 2.0) - x)
    y = 1.0 - ((lo - (x * c) / (2.0 - c)) - hi)
    if k >= -1021:
        if k == 1024:
            return y * 2.0 * 8.988465674311579539e307
        return y * twopk
    return y * twopk * 9.33263618503218878990e-302


_ATANHI = (4.63647609000806093515e-01, 7.85398163397448278999e-01, 9.82793723247329054082e-01, 1.57079632679489655800e+00)
_ATANLO = (2.26987774529616870924e-17, 3.06161699786838301793e-17, 1.39033110312309984516e-17, 6.12323399573676603587e-17)
_AT = (3.33333333333329318027e-01, -1.99999999998764832476e-01, 1.42857142725034663711e-01, -1.11111104054623557880e-01,
       9.09088713343650656196e-02, -7.69187620504482999495e-02, 6.66107313738753120669e-02, -5.83357013379057348645e-02,
       4.97687799461593236017e-02, -3.65315727442169155270e-02, 1.62858201153657823623e-02)


def _atan(x):
    hx = _words(x)[0]
    ix = hx & 0x7FFFFFFF
    if ix >= 0x44100000:
        if x != x:
            return x
        return _ATANHI[3] + _ATANLO[3] if hx > 0 else -_ATANHI[3] - _ATANLO[3]
    if ix < 0x3FDC0000:
        if ix < 0x3E400000:
            return x
        idx = -1
    else:
        x = abs(x)
        if ix < 0x3FF30000:
            if ix < 0x3FE60000:
                idx, x = 0, (2.0 * x - 1.0) / (2.0 + x)
            else:
                idx, x = 1, (x - 1.0) / (x + 1.0)
        elif ix < 0x40038000:
            idx, x = 2, (x - 1.5) / (1.0 + 1.5 * x)
        else:
            idx, x = 3, -1.0 / x
    z = x * x
    w = z * z
    s1 = z * (_AT[0] + w * (_AT[2] + w * (_AT[4] + w * (_AT[6] + w * (_AT[8] + w * _AT[10])))))
    s2 = w * (_AT[1] + w * (_AT[3] + w * (_AT[5] + w * (_AT[7] + w * _AT[9]))))
    if idx < 0:
        return x - x * (s1 + s2)
    z = _ATANHI[idx] - ((x * (s1 + s2) - _ATANLO[idx]) - x)
    return -z if hx < 0 else z


_PI, _PI_O_2, _PI_LO = 3.1415926535897931160E+00, 1.5707963267948965580E+00, 1.2246467991473531772E-16


def js_atan2(y, x):
    if x != x or y != y:
        return x + y
    hx, lx = _words(x)
    ix = hx & 0x7FFFFFFF
    hy, ly = _words(y)
    iy = hy & 0x7FFFFFFF
    if x == 1.0:
        return _atan(y)
    m = ((hy >> 31) & 1) | ((hx >> 30) & 2)
    if (iy | ly) == 0:
        return y if m < 2 else (_PI if m == 2 else -_PI)
    if (ix | lx) == 0:
        return -_PI_O_2 if hy < 0 else _PI_O_2
    if ix == 0x7FF00000 or iy == 0x7FF00000:
        return math.atan2(y, x)       # infinities (never reached here)
    k = (iy - ix) >> 20
    if k > 60:
        z = _PI_O_2 + 0.5 * _PI_LO
        m &= 1
    elif hx < 0 and k < -60:
        z = 0.0
    else:
        z = _atan(abs(y / x))
    if m == 0:
        return z
    if m == 1:
        return -z
    if m == 2:
        return _PI - (z - _PI_LO)
    return (z - _PI_LO) - _PI


# ================================ PAGE (port of index.html's pure code) ================================

# ---------- fracture (index.html lines 165-259) ----------
def poly_area(poly):
    a = 0
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        a += x1 * y2 - x2 * y1
    return a / 2


# Sutherland-Hodgman against the rectangle |x| <= hw, |y| <= hh.
def clip_rect(poly, hw, hh):
    if CONTROL:
        return poly
    edges = [(1, 0, hw), (-1, 0, hw), (0, 1, hh), (0, -1, hh)]   # inside when nx*x + ny*y <= d
    out = poly
    for nx, ny, d in edges:
        src = out
        out = []
        n = len(src)
        for i in range(n):
            p, q = src[i], src[(i + 1) % n]
            fp, fq = nx * p[0] + ny * p[1] - d, nx * q[0] + ny * q[1] - d
            if fp <= 0:
                out.append(p)
            if (fp < 0 and fq > 0) or (fp > 0 and fq < 0):
                t = fp / (fp - fq)
                out.append([p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t])
        if len(out) < 3:
            return []
    return out


def fracture(px, py, w, h, spokes, rings, rand):
    hw, hh = w / 2, h / 2
    far = js_hypot(hw + abs(px), hh + abs(py))
    base = rand() * math.pi * 2
    angles = []
    for i in range(spokes):
        angles.append(base + ((i + (rand() - 0.5) * 0.6) / spokes) * math.pi * 2)
    # Spoke gaps stay under 1.6 x 2pi/spokes, so a chord across one is at least outer*cos(0.8 x 2pi/spokes) from the hit.
    outer = (far / js_cos((0.8 * math.pi * 2) / spokes)) * 1.02
    pt = []
    for i in range(spokes):
        row = [[px, py]]
        for k in range(1, rings + 1):
            r = outer if k == rings else outer * math.pow(k / rings, 1.8) * (1 + (rand() - 0.5) * 0.12)
            row.append([px + js_cos(angles[i]) * r, py + js_sin(angles[i]) * r])
        pt.append(row)

    # Each crack is a jagged polyline shared exactly by the shards on both sides; short ones stay straight.
    def jag(a, b):
        dx, dy = b[0] - a[0], b[1] - a[1]
        ln = js_hypot(dx, dy)
        n = min(6, math.floor(ln / 0.12))
        out = [a]
        for s in range(1, n):
            t, off = s / n, (rand() - 0.5) * (ln / n) * 0.5
            out.append([a[0] + dx * t - (dy / ln) * off, a[1] + dy * t + (dx / ln) * off])
        out.append(b)
        return out
    spoke_edge, ring_edge, ring_kept = [], [], []
    for i in range(spokes):
        j = (i + 1) % spokes
        spoke_edge.append([])
        ring_edge.append([])
        ring_kept.append([])
        for k in range(rings):
            spoke_edge[i].append(jag(pt[i][k], pt[i][k + 1]))
        for k in range(rings + 1):
            # The outer ring lies outside the pane and stays straight; rings around the hit are broken.
            ring_edge[i].append(None if k == 0 else [pt[i][k], pt[j][k]] if k == rings else jag(pt[i][k], pt[j][k]))
            ring_kept[i].append(k == 1 or k == rings or (k > 1 and rand() < 0.65))

    def follow(poly, line):          # append a polyline, skipping its first point (already there)
        for s in range(1, len(line)):
            poly.append(line[s])
    shards, lines = [], []
    for i in range(spokes):
        j = (i + 1) % spokes
        k0 = 0
        for k1 in range(1, rings + 1):
            if not ring_kept[i][k1]:
                continue
            cell = [pt[i][k0]]       # the cell between spokes i and j, from ring k0 out to ring k1
            for k in range(k0, k1):
                follow(cell, spoke_edge[i][k])
            follow(cell, ring_edge[i][k1])
            for k in range(k1 - 1, k0 - 1, -1):
                follow(cell, spoke_edge[j][k][::-1])
            if k0 > 0:
                follow(cell, ring_edge[i][k0][::-1])
            cell.pop()               # the walk ends where it started
            poly = clip_rect(cell, hw, hh)
            if len(poly) >= 3 and abs(poly_area(poly)) > 1e-7:
                shards.append(poly)
            k0 = k1
        for k in range(rings):
            lines.append((spoke_edge[i][k], 0.55 + rand() * 0.45))
        for k in range(1, rings):
            if ring_kept[i][k]:
                lines.append((ring_edge[i][k], 0.25 + rand() * 0.5))
    return shards, lines


# ---------- scene numbers (index.html lines 262-265, 297, 309, 313-314, 339-341, 457-458, 543, 548) ----------
PANE_W, PANE_H, PANE_D = 3.0, 2.0, 0.012
BAR = 0.05                         # steel frame bar width
PANE_Y = BAR + PANE_H / 2          # pane centre height; the frame stands on the floor (y = 0)
G = 9.8
EYE = 1.6                          # the photo's eye height: the camera stays there
FOV = 40                           # PerspectiveCamera(40, ...), vertical degrees
SUN_RAW = (0.8415, 0.1264, 0.5252)  # the brightest 0.05% of the HDR (hdr-check.mjs), normalized below
SUN_COLOR, SUN_INTENSITY = 0xFFEFCB, 1.5
SHADOW_OPACITY, SHADOW_HALF = 0.3, 6   # ShadowMaterial({ opacity: 0.3 }) on a 12 x 12 floor plane at the origin
PIECES = {"few": (12, 8), "many": (20, 13)}
FORCE_RANGE, BOUNCE_RANGE, SLIDER_STEP = (0.2, 2.0), (0.0, 0.6), 0.05   # the panel's sliders
FRICTION = 0.45
REST_SPEED = 0.25
EPSILON = 2.220446049250313e-16    # Number.EPSILON


class Settings:
    def __init__(self, pieces="many", force=1.0, bounce=0.15):
        self.pieces, self.force, self.bounce = pieces, force, bounce


class Shard:
    __slots__ = ("pos", "q", "pts", "invI", "start", "vel", "ang", "grounded", "poly", "size")

    def __init__(self, pos, pts, invI, start, vel, ang, poly, size):
        self.pos, self.q, self.pts, self.invI, self.start = pos, [0.0, 0.0, 0.0, 1.0], pts, invI, start
        self.vel, self.ang, self.grounded, self.poly, self.size = vel, ang, False, poly, size


# ---------- breaking (index.html breakAt, lines 471-526) ----------
def break_at(hx, hy, settings, rand):
    """The shards and crack lines breakAt() builds: rand stands in for Math.random, called in the page's order."""
    spokes, rings = PIECES[settings.pieces]
    polys, lines = fracture(hx, hy, PANE_W, PANE_H, spokes, rings, rand)
    line_pos, line_dist, line_bright = [], [], []
    max_dist = 0
    for pts, bright in lines:
        for s in range(len(pts) - 1):
            for p in (pts[s], pts[s + 1]):
                line_pos.append((p[0], p[1]))
                line_dist.append(js_hypot(p[0] - hx, p[1] - hy))
                line_bright.append(bright)
    shards = []
    half_d = PANE_D / 2
    for poly in polys:
        cx = cy = 0
        for x, y in poly:
            cx += x
            cy += y
        cx /= len(poly)
        cy /= len(poly)
        dist = js_hypot(cx - hx, cy - hy)
        max_dist = max(max_dist, dist)
        pts = []
        size = 0
        for x, y in poly:
            size = max(size, js_hypot(x - cx, y - cy))
            for z in (-half_d, half_d):
                pts.append((x - cx, y - cy, z))
        # Only the pieces right at the hit are punched away from the viewer; the rest drops almost straight down.
        punch = settings.force * max(0, 1 - dist / 0.45) * 1.6
        if dist > 1e-4:
            inv = 1 / dist                                  # Vector2.divideScalar multiplies by 1 / scalar
            dx, dy = (cx - hx) * inv, (cy - hy) * inv
        else:
            dx = dy = 0
        start = 0.5 + dist * 0.07 + rand() * 0.08
        vx = dx * punch * 0.3 + (rand() - 0.5) * 0.08
        vy = dy * punch * 0.2
        vz = -punch + (rand() - 0.5) * 0.15 * settings.force
        k = 0.8 + punch * 3
        ang = [(rand() - 0.5) * k, (rand() - 0.5) * k, (rand() - 0.5) * k]
        shards.append(Shard([cx, PANE_Y + cy, 0], pts, 6 / max(size * size, 1e-4), start, [vx, vy, vz], ang,
                            [(x - cx, y - cy) for x, y in poly], size))
    far = [d for d in line_dist if d < 3]
    max_dist = max([max_dist] + far)
    return shards, (line_pos, line_dist, line_bright), max_dist


# ---------- three.js r170 math, the methods contact() and stepShards() call ----------
def quat_mul(a, b):
    """Quaternion.multiplyQuaternions(a, b), [x, y, z, w]."""
    qax, qay, qaz, qaw = a
    qbx, qby, qbz, qbw = b
    return [qax * qbw + qaw * qbx + qay * qbz - qaz * qby,
            qay * qbw + qaw * qby + qaz * qbx - qax * qbz,
            qaz * qbw + qaw * qbz + qax * qby - qay * qbx,
            qaw * qbw - qax * qbx - qay * qby - qaz * qbz]


def quat_normalize(q):
    x, y, z, w = q
    ln = math.sqrt(x * x + y * y + z * z + w * w)
    if ln == 0:
        return [0.0, 0.0, 0.0, 1.0]
    ln = 1 / ln
    return [x * ln, y * ln, z * ln, w * ln]


def apply_quat(v, q):
    """Vector3.applyQuaternion."""
    vx, vy, vz = v
    qx, qy, qz, qw = q
    tx = 2 * (qy * vz - qz * vy)
    ty = 2 * (qz * vx - qx * vz)
    tz = 2 * (qx * vy - qy * vx)
    return (vx + qw * tx + qy * tz - qz * ty, vy + qw * ty + qz * tx - qx * tz, vz + qw * tz + qx * ty - qy * tx)


def quat_from_unit_vectors(f, t):
    """Quaternion.setFromUnitVectors."""
    r = f[0] * t[0] + f[1] * t[1] + f[2] * t[2] + 1
    if r < EPSILON:
        r = 0
        if abs(f[0]) > abs(f[2]):
            q = [-f[1], f[0], 0, r]
        else:
            q = [0, -f[2], f[1], r]
    else:
        q = [f[1] * t[2] - f[2] * t[1], f[2] * t[0] - f[0] * t[2], f[0] * t[1] - f[1] * t[0], r]
    return quat_normalize(q)


def quat_slerp(a, b, t):
    """a.slerp(b, t), returned as a new list."""
    if t == 0:
        return a
    if t == 1:
        return list(b)
    x, y, z, w = a
    cos_half = w * b[3] + x * b[0] + y * b[1] + z * b[2]
    if cos_half < 0:
        ow, ox, oy, oz = -b[3], -b[0], -b[1], -b[2]
        cos_half = -cos_half
    else:
        ox, oy, oz, ow = b
    if cos_half >= 1.0:
        return [x, y, z, w]
    sqr_sin = 1.0 - cos_half * cos_half
    if sqr_sin <= EPSILON:
        s = 1 - t
        return quat_normalize([s * x + t * ox, s * y + t * oy, s * z + t * oz, s * w + t * ow])
    sin_half = math.sqrt(sqr_sin)
    half = js_atan2(sin_half, cos_half)
    ra = js_sin((1 - t) * half) / sin_half
    rb = js_sin(t * half) / sin_half
    return [x * ra + ox * rb, y * ra + oy * rb, z * ra + oz * rb, w * ra + ow * rb]


# ---------- physics (index.html contact and stepShards, lines 552-625) ----------
# Impulse at a contact point (local rLocal), restitution e, then friction. Returns whether it pushed.
def contact(s, r_local, e):
    qx, qy, qz, qw = s.q
    vx, vy, vz = r_local
    tx = 2 * (qy * vz - qz * vy)
    ty = 2 * (qz * vx - qx * vz)
    tz = 2 * (qx * vy - qy * vx)
    rx = vx + qw * tx + qy * tz - qz * ty
    ry = vy + qw * ty + qz * tx - qx * tz
    rz = vz + qw * tz + qx * ty - qy * tx
    ang, vel = s.ang, s.vel
    ax, ay, az = ang
    cy = az * rx - ax * rz + vel[1]
    if cy >= 0:
        return False
    if -cy < REST_SPEED:
        e = 0
    nx, ny, nz = ry * 0 - rz * 1, rz * 0 - rx * 0, rx * 1 - ry * 0        # rxn = r x UP
    j = (-(1 + e) * cy) / (1 + s.invI * (nx * nx + ny * ny + nz * nz))
    if CONTROL:
        j = -j
    vel[1] += j
    k = s.invI * j
    ax += nx * k
    ay += ny * k
    az += nz * k
    # Friction against the sliding part of the contact velocity, up to FRICTION x the normal impulse.
    cx = ay * rz - az * ry + vel[0]
    cy = 0
    cz = ax * ry - ay * rx + vel[2]
    slide = math.sqrt(cx * cx + cy * cy + cz * cz)
    if slide < 1e-6:
        ang[0], ang[1], ang[2] = ax, ay, az
        return True
    inv = 1 / slide
    cx, cy, cz = cx * inv, cy * inv, cz * inv
    nx, ny, nz = ry * cz - rz * cy, rz * cx - rx * cz, rx * cy - ry * cx
    jt = min(FRICTION * j, slide / (1 + s.invI * (nx * nx + ny * ny + nz * nz)))
    dx, dy, dz = cx * -jt, cy * -jt, cz * -jt
    vel[0] += dx
    vel[1] += dy
    vel[2] += dz
    invI = s.invI
    ang[0] = ax + (ry * dz - rz * dy) * invI
    ang[1] = ay + (rz * dx - rx * dz) * invI
    ang[2] = az + (rx * dy - ry * dx) * invI
    return True


def step_shards(shards, dt, t, bounce):
    exp, sqrt = js_exp, math.sqrt
    for s in shards:
        if t < s.start:
            continue
        vel, pos, ang = s.vel, s.pos, s.ang
        vel[1] -= G * dt
        pos[0] += vel[0] * dt
        pos[1] += vel[1] * dt
        pos[2] += vel[2] * dt
        w = sqrt(ang[0] * ang[0] + ang[1] * ang[1] + ang[2] * ang[2])
        if w > 1e-6:
            inv = 1 / w
            half = w * dt / 2
            sn = js_sin(half)
            s.q = quat_mul([ang[0] * inv * sn, ang[1] * inv * sn, ang[2] * inv * sn, js_cos(half)], s.q)
        qx, qy, qz, qw = s.q
        # The y of applyQuaternion for every corner, written out (this loop is most of the frame time).
        ys = [vy + qw * (2 * (qz * vx - qx * vz)) + qz * (2 * (qy * vz - qz * vy)) - qx * (2 * (qx * vy - qy * vx))
              for vx, vy, vz in s.pts]
        min_y = math.inf
        for y in ys:
            min_y = min(min_y, y)
        if min_y + pos[1] < 0:
            # Push at the middle of every corner touching the floor: one corner tips it, all of them bounce it.
            lx = ly = lz = 0
            count = 0
            lim = min_y + 0.002
            for p, y in zip(s.pts, ys):
                if y < lim:
                    lx += p[0]
                    ly += p[1]
                    lz += p[2]
                    count += 1
            inv = 1 / count
            pos[1] -= min_y + pos[1]
            contact(s, (lx * inv, ly * inv, lz * inv), bounce)
            # Keep pushing, corner by corner and with no bounce, until no corner is still coming down.
            for _ in range(3):
                pushed = False
                py = pos[1]
                for p, y in zip(s.pts, ys):
                    if y + py < 0.0005 and contact(s, p, 0):
                        pushed = True
                if not pushed:
                    break
            s.grounded = True
        if s.grounded:
            # Rolling and air losses on the floor, so shards come to rest instead of rocking for ever.
            k = exp(-dt * 2.5)
            ang[0] *= k
            ang[1] *= k
            ang[2] *= k
            vel[0] *= exp(-dt * 1.5)
            vel[2] *= exp(-dt * 1.5)
            # Once nearly still on the floor, ease it flat so it does not balance on a corner.
            if (vel[0] * vel[0] + vel[1] * vel[1] + vel[2] * vel[2] < 0.01
                    and ang[0] * ang[0] + ang[1] * ang[1] + ang[2] * ang[2] < 1):
                n = apply_quat((0, 0, 1), s.q)
                flat = quat_mul(quat_from_unit_vectors(n, (0, 1, 0) if n[1] >= 0 else (0, -1, 0)), s.q)
                s.q = quat_slerp(s.q, flat, min(1, dt * 6))
                k = exp(-dt * 8)
                ang[0] *= k
                ang[1] *= k
                ang[2] *= k


def frame_substeps(shards, dt, t, bounce):
    """The page's frame(): three substeps keep floor contacts steady."""
    for k in range(3):
        step_shards(shards, dt / 3, t - (dt * (2 - k)) / 3, bounce)


# ============================================ END PAGE ============================================


def ease(x):
    return x * x * (3 - 2 * x)


class Scene:
    """The page's breaking state and its frame(): clock, broke, the shards, the crack reveal and the camera glide."""

    def __init__(self, settings, rand):
        self.settings, self.rand = settings, rand
        self.shards, self.lines, self.broke = [], None, None      # broke = (t0, maxDist)
        self.clock = 0.0
        self.at, self.frm, self.to, self.vt = 0.0, 0.0, 0.0, 1.0  # the page's view = { at, from, to, t }
        self.reveal = self.opacity = 0.0

    def break_at(self, hx, hy):
        if self.broke:
            return False
        self.shards, self.lines, max_dist = break_at(hx, hy, self.settings, self.rand)
        self.broke = (self.clock, max_dist)
        return True

    def break_random(self):
        """Enter on the page: a hit somewhere in the middle 40% of the pane."""
        if self.broke:
            return False
        hx = (self.rand() - 0.5) * PANE_W * 0.4
        hy = (self.rand() - 0.5) * PANE_H * 0.4
        return self.break_at(hx, hy)

    def reset(self):
        self.shards, self.lines, self.broke = [], None, None
        self.reveal = self.opacity = 0.0
        self.frm, self.to, self.vt = self.at, 0.0, 0.0

    def step(self, dt):
        dt = min(dt, 1 / 30)                 # the page caps a frame at 1/30 s, so a slow frame is slow motion
        self.clock += dt
        if self.broke:
            t = self.clock - self.broke[0]
            # 0 to 0.3 s: the cracks run out; 0.55 s on: shards fall, cracks fade, the camera tilts to the floor.
            self.reveal = self.broke[1] * 1.6 * ease(min(t / 0.3, 1))
            self.opacity = 0.85 * (1 - min(1, max(0, (t - 0.55) / 0.3)))
            frame_substeps(self.shards, dt, t, self.settings.bounce)
            if t > 0.55 and self.to != 1:
                self.frm, self.to, self.vt = self.at, 1.0, 0.0
        self.vt = min(1, self.vt + dt / 1.6)
        self.at = self.frm + (self.to - self.frm) * ease(self.vt)

    def still(self):
        """Shards at rest by the page's physics-check.mjs measure: |v| < 0.01 m/s and |w| < 0.05 rad/s, on the floor."""
        n = 0
        for s in self.shards:
            v, w = s.vel, s.ang
            if s.grounded and v[0] * v[0] + v[1] * v[1] + v[2] * v[2] < 1e-4 and w[0] * w[0] + w[1] * w[1] + w[2] * w[2] < 0.0025:
                n += 1
        return n


# ---------- the room: the page's own 1k HDR, baked into ROOM_DATA / ENV_DATA by --bake-room ----------
EXPOSURE = 2.4                      # renderer.toneMappingExposure (index.html line 156), ACES filmic
CROP_AZ, CROP_EL0, CROP_EL1, CROP_SCALE = 50, -58, 14, 0.75   # the part of the photo the camera can see, in degrees
ENV_W, ENV_H = 128, 64              # the whole HDR, box-filtered, for reflections and the steel's light
HDR_REL = "../../ThreeJS/ThreeJSShatterPane/textures/abandoned_tiled_room_1k.hdr.b64.txt"


def srgb_to_linear(v):
    return v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4


def linear_to_srgb(v):
    """three.js's LinearTosRGB, clamped to 0..1."""
    v = 0.0 if v < 0 else 1.0 if v > 1 else v
    return v * 12.92 if v <= 0.0031308 else math.pow(v, 0.41666) * 1.055 - 0.055


def hex_linear(c):
    return tuple(srgb_to_linear(((c >> s) & 255) / 255) for s in (16, 8, 0))


def aces(r, g, b):
    """three.js r170 ACESFilmicToneMapping at EXPOSURE, then sRGB: display values 0..1."""
    k = EXPOSURE / 0.6
    r, g, b = r * k, g * k, b * k
    r, g, b = (0.59719 * r + 0.35458 * g + 0.04823 * b, 0.07600 * r + 0.90834 * g + 0.01566 * b,
               0.02840 * r + 0.13383 * g + 0.83777 * b)

    def fit(v):
        return (v * (v + 0.0245786) - 0.000090537) / (v * (0.983729 * v + 0.4329510) + 0.238081)
    r, g, b = fit(r), fit(g), fit(b)
    return (linear_to_srgb(1.60475 * r - 0.53108 * g - 0.07367 * b), linear_to_srgb(-0.10208 * r + 1.10813 * g - 0.00605 * b),
            linear_to_srgb(-0.00327 * r - 0.07276 * g + 1.07602 * b))


def build_lut(scale, size):
    """Linear radiance to display value through the same ACES curve, per channel (exact along grey)."""
    return [aces(v, v, v)[0] for v in ((i + 0.5) / scale for i in range(size))]


LUT_SCALE, LUT_SIZE = 512, 512 * 40
LUT = build_lut(LUT_SCALE, LUT_SIZE)
LUT_MAX = LUT_SIZE - 1
SRGB_LIN = [srgb_to_linear(i / 255) for i in range(256)]


def decode_hdr(raw):
    """Radiance .hdr with new-style RLE scanlines (what RGBELoader reads) to (W, H, RGBE bytes, rows top to bottom)."""
    end = raw.index(b"\n\n") + 2
    nl = raw.index(b"\n", end)
    dims = raw[end:nl].split()
    if len(dims) != 4 or dims[0] != b"-Y" or dims[2] != b"+X":
        raise ValueError("unsupported HDR orientation %r" % raw[end:nl])
    H, W = int(dims[1]), int(dims[3])
    pos, data = nl + 1, bytearray(W * H * 4)
    for y in range(H):
        if raw[pos] != 2 or raw[pos + 1] != 2 or ((raw[pos + 2] << 8) | raw[pos + 3]) != W:
            raise ValueError("scanline %d is not new-style RLE" % y)
        pos += 4
        for c in range(4):
            x, base = 0, y * W * 4 + c
            while x < W:
                n = raw[pos]
                pos += 1
                if n > 128:
                    n -= 128
                    data[base + x * 4:base + (x + n) * 4:4] = bytes([raw[pos]]) * n
                    pos += 1
                else:
                    data[base + x * 4:base + (x + n) * 4:4] = raw[pos:pos + n]
                    pos += n
                x += n
    return W, H, data


def rgbe_float(r, g, b, e):
    """RGBELoader's decode: byte * 2^(e - 128) / 255."""
    if e == 0:
        return 0.0, 0.0, 0.0
    s = math.pow(2.0, e - 128.0) / 255.0
    return r * s, g * s, b * s


def float_rgbe(r, g, b):
    m = max(r, g, b)
    if m < 1e-30:
        return (0, 0, 0, 0)
    e = math.frexp(m)[1]                       # m / 2^e in [0.5, 1), so every byte stays <= 255
    s = 255 / math.pow(2.0, e)
    return (min(255, int(r * s + 0.5)), min(255, int(g * s + 0.5)), min(255, int(b * s + 0.5)), e + 128)


def pack(data, filter_width, row_bytes):
    """PNG's Sub filter (each byte minus the one filter_width before it in the row), zlib, base64, 100-char lines."""
    out = bytearray(len(data))
    for i in range(len(data)):
        out[i] = (data[i] - data[i - filter_width]) & 255 if i % row_bytes >= filter_width else data[i]
    text = base64.b64encode(zlib.compress(bytes(out), 9)).decode()
    return "\n".join(text[i:i + 100] for i in range(0, len(text), 100))


def unpack(text, filter_width, row_bytes):
    data = bytearray(zlib.decompress(base64.b64decode("".join(text.split()))))
    for i in range(len(data)):
        if i % row_bytes >= filter_width:
            data[i] = (data[i] + data[i - filter_width]) & 255
    return data


def crop_size(W, H):
    return round(2 * CROP_AZ / 360 * W * CROP_SCALE), round((CROP_EL1 - CROP_EL0) / 180 * H * CROP_SCALE)


def bake_room(path):
    """ROOM_DATA (the visible part of the photo, ACES at EXPOSURE, sRGB bytes) and ENV_DATA (the whole HDR, RGBE)."""
    raw = base64.b64decode(open(path, encoding="ascii").read())
    W, H, data = decode_hdr(raw)

    def px(x, y):
        o = ((y % H) * W + (x % W)) * 4
        return rgbe_float(data[o], data[o + 1], data[o + 2], data[o + 3])

    def sample(phi, lat):                      # bilinear, three.js's equirect: u = phi / 2pi + 0.5, v = lat / pi + 0.5
        fx = (phi / (2 * math.pi) + 0.5) * W - 0.5
        fy = (0.5 - lat / math.pi) * H - 0.5
        x0, y0 = math.floor(fx), max(0, min(H - 2, math.floor(fy)))
        wx, wy = fx - x0, min(1.0, max(0.0, fy - y0))
        a, b, c, d = px(x0, y0), px(x0 + 1, y0), px(x0, y0 + 1), px(x0 + 1, y0 + 1)
        return [(a[i] * (1 - wx) + b[i] * wx) * (1 - wy) + (c[i] * (1 - wx) + d[i] * wx) * wy for i in range(3)]
    CW, CH = crop_size(W, H)
    room = bytearray()
    for r in range(CH):
        lat = math.radians(CROP_EL1 - (r + 0.5) / CH * (CROP_EL1 - CROP_EL0))
        for c in range(CW):
            phi = -math.pi / 2 + math.radians(((c + 0.5) / CW * 2 - 1) * CROP_AZ)
            room += bytes(int(v * 255 + 0.5) for v in aces(*sample(phi, lat)))
    env = bytearray()
    bx, by = W // ENV_W, H // ENV_H
    for ey in range(ENV_H):
        for ex in range(ENV_W):
            acc = [0.0, 0.0, 0.0]
            for y in range(ey * by, ey * by + by):
                for x in range(ex * bx, ex * bx + bx):
                    p = px(x, y)
                    acc[0] += p[0]
                    acc[1] += p[1]
                    acc[2] += p[2]
            env += bytes(float_rgbe(*(v / (bx * by) for v in acc)))
    return ('ROOM_SIZE = (%d, %d)   # from a %dx%d HDR\nROOM_DATA = """\n%s\n"""\nENV_DATA = """\n%s\n"""\n'
            % (CW, CH, W, H, pack(room, 3, CW * 3), pack(env, 4, ENV_W * 4)))


class Room:
    """The baked photo and HDR, decoded once: sampling by direction."""

    def __init__(self):
        self.CW, self.CH = ROOM_SIZE
        room = unpack(ROOM_DATA, 3, self.CW * 3)
        self.dr = [room[i] / 255 for i in range(0, len(room), 3)]
        self.dg = [room[i] / 255 for i in range(1, len(room), 3)]
        self.db = [room[i] / 255 for i in range(2, len(room), 3)]
        env = unpack(ENV_DATA, 4, ENV_W * 4)
        self.env = [rgbe_float(*env[i:i + 4]) for i in range(0, len(env), 4)]
        # The ambient cube: (1/pi) x the cosine-weighted radiance around +x, -x, +y, -y, +z, -z (what an
        # environment-lit diffuse surface facing that way gives back per unit albedo).
        cube = [[0.0, 0.0, 0.0] for _ in range(6)]
        for ey in range(ENV_H):
            lat = math.pi / 2 - (ey + 0.5) / ENV_H * math.pi
            dw = math.cos(lat) * (2 * math.pi / ENV_W) * (math.pi / ENV_H)
            for ex in range(ENV_W):
                phi = (ex + 0.5) / ENV_W * 2 * math.pi - math.pi
                d = (math.cos(lat) * math.cos(phi), math.sin(lat), math.cos(lat) * math.sin(phi))
                L = self.env[ey * ENV_W + ex]
                for k in range(6):
                    c = d[k // 2] * (1 if k % 2 == 0 else -1) * dw / math.pi
                    if c > 0:
                        for i in range(3):
                            cube[k][i] += L[i] * c
        self.cube = cube

    def ambient(self, n):
        """Diffuse light per unit albedo for a surface with unit normal n (the ambient-cube blend)."""
        out = [0.0, 0.0, 0.0]
        for axis in range(3):
            w = n[axis] * n[axis]
            side = self.cube[axis * 2 + (0 if n[axis] >= 0 else 1)]
            for i in range(3):
                out[i] += side[i] * w
        return out

    def blurred(self, d, cone=math.radians(30)):
        """HDR radiance averaged over a cone around d: the steel's roughness 0.4 reflection, roughly."""
        ln = math.sqrt(sum(v * v for v in d))
        d = [v / ln for v in d]
        cut = math.cos(cone)
        acc, wsum = [0.0, 0.0, 0.0], 0.0
        for ey in range(ENV_H):
            lat = math.pi / 2 - (ey + 0.5) / ENV_H * math.pi
            cl, sl = math.cos(lat), math.sin(lat)
            for ex in range(ENV_W):
                phi = (ex + 0.5) / ENV_W * 2 * math.pi - math.pi
                c = cl * math.cos(phi) * d[0] + sl * d[1] + cl * math.sin(phi) * d[2]
                if c > cut:
                    w = (c - cut) * cl
                    L = self.env[ey * ENV_W + ex]
                    acc[0] += L[0] * w
                    acc[1] += L[1] * w
                    acc[2] += L[2] * w
                    wsum += w
        return [v / wsum for v in acc] if wsum else acc

    def env_at(self, dx, dy, dz):
        """HDR radiance in a direction (nearest texel of the box-filtered HDR)."""
        phi = math.atan2(dz, dx)
        lat = math.atan2(dy, math.sqrt(dx * dx + dz * dz))
        ex = int((phi / (2 * math.pi) + 0.5) * ENV_W) % ENV_W
        ey = min(ENV_H - 1, max(0, int((0.5 - lat / math.pi) * ENV_H)))
        return self.env[ey * ENV_W + ex]


# ---------- the look: the page's materials, reduced to what a terminal pixel can show ----------
GLASS_COL, GLASS_ATT, GLASS_ATT_DIST, GLASS_IOR = 0xF0F6F2, 0x9FD8C8, 0.6, 1.52      # the glass material (line 377)
EDGE_COL, EDGE_ATT, EDGE_ATT_DIST, EDGE_THICK, EDGE_TRANS = 0xC4E8D8, 0x7CC4A6, 0.3, 0.05, 0.35   # glassEdge (line 395)
STEEL_COL, STEEL_METAL = 0x2C2D30, 0.85                                               # steel (line 403)
CRACK_COL = (0.93, 0.97, 0.96)                                                         # the crack shader (line 447)
F0_GLASS = ((GLASS_IOR - 1) / (GLASS_IOR + 1)) ** 2
F0_COAT = 0.04                                                                         # clearcoat 1 (line 380)
GLASS_T = tuple(c * a ** (PANE_D / GLASS_ATT_DIST) for c, a in zip(hex_linear(GLASS_COL), hex_linear(GLASS_ATT)))
EDGE_T = tuple(EDGE_TRANS * c * a ** (EDGE_THICK / EDGE_ATT_DIST) for c, a in zip(hex_linear(EDGE_COL), hex_linear(EDGE_ATT)))
_sl = math.sqrt(sum(v * v for v in SUN_RAW))
SUN = tuple(v / _sl for v in SUN_RAW)
SUN_LIN = tuple(SUN_INTENSITY * c for c in hex_linear(SUN_COLOR))
OUTER_W = PANE_W + BAR * 2
# The steel stand: (w, h, d, x, y, z) for each box, as bar() is called on index.html lines 412-417.
BARS = [(BAR, PANE_H + BAR * 2, 0.06, -(PANE_W + BAR) / 2, PANE_Y, 0), (BAR, PANE_H + BAR * 2, 0.06, (PANE_W + BAR) / 2, PANE_Y, 0),
        (OUTER_W, BAR, 0.06, 0, PANE_Y + (PANE_H + BAR) / 2, 0), (OUTER_W, BAR, 0.06, 0, BAR / 2, 0),
        (0.08, 0.03, 0.5, -(PANE_W + BAR) / 2, 0.015, 0), (0.08, 0.03, 0.5, (PANE_W + BAR) / 2, 0.015, 0)]
LOOK_A, LOOK_B = (0, PANE_Y, 0), (0, 0.1, -0.3)
NEAR = 0.05


def schlick(f0, c):
    m = 1 - c
    m2 = m * m
    return f0 + (1 - f0) * m2 * m2 * m


class View:
    """Per terminal size: pixel ray tables and the page's resize() camera positions."""

    def __init__(self, cols, rows):
        self.cols, self.rows = cols, rows
        PW, PH = cols, rows * 2
        self.PW, self.PH = PW, PH
        self.aspect = PW / PH
        self.tv = math.tan(math.radians(FOV) / 2)
        self.AX = [((px + 0.5) / PW * 2 - 1) * self.tv * self.aspect for px in range(PW)]
        self.AY = [(1 - (py + 0.5) / PH * 2) * self.tv for py in range(PH)]
        # Back off just far enough that the whole frame fits with a 12% margin, on wide and tall screens alike.
        d = max((PANE_H + BAR * 2) * 1.12 / (2 * self.tv), (OUTER_W * 1.12) / (2 * self.tv * self.aspect))
        self.cam_a, self.cam_b = (0.3, EYE, d), (0.3, EYE, d * 0.85)
        self.sky = self.cam_a                   # the grounded skybox is centred on camA


class Cam:
    def __init__(self, view, at):
        a, b = view.cam_a, view.cam_b
        self.p = tuple(a[i] + (b[i] - a[i]) * at for i in range(3))
        look = tuple(LOOK_A[i] + (LOOK_B[i] - LOOK_A[i]) * at for i in range(3))
        f = [look[i] - self.p[i] for i in range(3)]
        n = math.sqrt(sum(v * v for v in f))
        self.f = tuple(v / n for v in f)
        rx, rz = -self.f[2], self.f[0]                # forward x up
        n = math.sqrt(rx * rx + rz * rz)
        self.r = (rx / n, 0.0, rz / n)
        fx, fy, fz = self.f
        rx, _, rz = self.r
        self.u = (-rz * fy, rz * fx - rx * fz, rx * fy)   # right x forward
        self.key = (view.cols, view.rows, round(at, 6))

    def project(self, view, p):
        dx, dy, dz = p[0] - self.p[0], p[1] - self.p[1], p[2] - self.p[2]
        vz = dx * self.f[0] + dy * self.f[1] + dz * self.f[2]
        if vz < NEAR:
            return None
        vx = dx * self.r[0] + dz * self.r[2]
        vy = dx * self.u[0] + dy * self.u[1] + dz * self.u[2]
        iz = 1 / vz
        return ((vx * iz / (view.tv * view.aspect) + 1) * 0.5 * view.PW, (1 - vy * iz / view.tv) * 0.5 * view.PH, iz)

    def ray(self, view, sx, sy):
        """World direction through screen point (sx, sy) in pixels."""
        ax = (sx / view.PW * 2 - 1) * view.tv * view.aspect
        ay = (1 - sy / view.PH * 2) * view.tv
        return tuple(self.f[i] + self.r[i] * ax + self.u[i] * ay for i in range(3))


def spans(pts, PW, PH):
    """Pixel rows of a polygon (screen points), even-odd at pixel centres: [(py, first px, last px)]."""
    n = len(pts)
    ys = [p[1] for p in pts]
    ra = max(0, int(math.ceil(min(ys) - 0.5)))
    rb = min(PH - 1, int(math.floor(max(ys) - 0.5)))
    out = []
    for py in range(ra, rb + 1):
        yc = py + 0.5
        xs = []
        for k in range(n):
            xa, ya = pts[k][0], pts[k][1]
            xb, yb = pts[(k + 1) % n][0], pts[(k + 1) % n][1]
            if (ya <= yc < yb) or (yb <= yc < ya):
                xs.append(xa + (yc - ya) * (xb - xa) / (yb - ya))
        xs.sort()
        for k in range(0, len(xs) - 1, 2):
            ca, cb = max(0, int(math.ceil(xs[k] - 0.5))), min(PW - 1, int(math.floor(xs[k + 1] - 0.5)))
            if ca <= cb:
                out.append((py, ca, cb))
    return out


def depth_plane(pts):
    """1/z over the screen as a*x + b*y + c, from the widest triangle of the polygon's points."""
    n = len(pts)
    best, tri = 0.0, None
    for i, j, k in ((0, n // 3, 2 * n // 3), (0, 1, 2), (0, n // 2, n - 1)):
        (x0, y0, _), (x1, y1, _), (x2, y2, _) = pts[i], pts[j], pts[k]
        den = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
        if abs(den) > best:
            best, tri = abs(den), (pts[i], pts[j], pts[k], den)
    if tri is None or best < 1e-9:
        z = sum(p[2] for p in pts) / n
        return 0.0, 0.0, z
    (x0, y0, z0), (x1, y1, z1), (x2, y2, z2), den = tri
    a = ((z1 - z0) * (y2 - y0) - (z2 - z0) * (y1 - y0)) / den
    b = ((x1 - x0) * (z2 - z0) - (x2 - x0) * (z1 - z0)) / den
    return a, b, z0 - a * x0 - b * y0


def hull(points):
    pts = sorted(set(points))
    if len(pts) < 3:
        return pts

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


class Layer:
    """What does not move while the camera holds still: the photo, the steel, the frame's shadow, the intact pane."""

    def __init__(self, room, view, cam):
        PW, PH = view.PW, view.PH
        n = PW * PH
        self.R, self.G, self.B = [0.0] * n, [0.0] * n, [0.0] * n      # display values
        self.LR, self.LG, self.LB = [0.0] * n, [0.0] * n, [0.0] * n   # linear light behind the glass (what transmission sees)
        self.Z = [0.0] * n                                            # 1/z of the steel, 0 = nothing
        self.pane = None
        floor = [False] * n
        self.photo(room, view, cam, floor)
        self.steel(room, view, cam)
        self.shadow(view, cam, floor)
        self.glass(room, view, cam)

    def photo(self, room, view, cam, floor):
        """The grounded skybox: the photo by direction from its centre; the floor (y = 0) by where the ray lands."""
        R, G, B, LR, LG, LB = self.R, self.G, self.B, self.LR, self.LG, self.LB
        PW, AX, AY = view.PW, view.AX, view.AY
        px_, py_, pz_ = cam.p
        sx, _, sz = view.sky
        fx, fy, fz = cam.f
        rx, _, rz = cam.r
        ux, uy, uz = cam.u
        CW, CH, dr, dg, db = room.CW, room.CH, room.dr, room.dg, room.db
        az_k = CW / (2 * math.radians(CROP_AZ))
        el_k = CH / math.radians(CROP_EL1 - CROP_EL0)
        el1 = math.radians(CROP_EL1)
        atan2, sqrt, lin = math.atan2, math.sqrt, SRGB_LIN
        floor_lim = -0.06 * 40                   # GroundedSkybox: below y = -height * 3/2 of a radius-40 sphere is flat
        for py in range(view.PH):
            ay = AY[py]
            bx, by, bz = fx + ux * ay, fy + uy * ay, fz + uz * ay
            row = py * PW
            for px in range(PW):
                ax = AX[px]
                dx, dy, dz = bx + rx * ax, by, bz + rz * ax
                i = row + px
                if dy < 0:
                    t = -py_ / dy
                    hx, hz = px_ + dx * t, pz_ + dz * t
                    floor[i] = -SHADOW_HALF <= hx <= SHADOW_HALF and -SHADOW_HALF <= hz <= SHADOW_HALF
                    qx, qz = hx - sx, hz - sz
                    if -EYE * 40 / sqrt(qx * qx + EYE * EYE + qz * qz) < floor_lim:
                        dx, dy, dz = qx, -EYE, qz
                phi = atan2(dz, dx)
                lat = atan2(dy, sqrt(dx * dx + dz * dz))
                fc = (phi + math.pi / 2) * az_k + CW / 2 - 0.5
                fr = (el1 - lat) * el_k - 0.5
                if 0 <= fc < CW - 1 and 0 <= fr < CH - 1:
                    c0, r0 = int(fc), int(fr)
                    wc, wr = fc - c0, fr - r0
                    k = r0 * CW + c0
                    w00, w01, w10, w11 = (1 - wc) * (1 - wr), wc * (1 - wr), (1 - wc) * wr, wc * wr
                    r = dr[k] * w00 + dr[k + 1] * w01 + dr[k + CW] * w10 + dr[k + CW + 1] * w11
                    g = dg[k] * w00 + dg[k + 1] * w01 + dg[k + CW] * w10 + dg[k + CW + 1] * w11
                    b = db[k] * w00 + db[k + 1] * w01 + db[k + CW] * w10 + db[k + CW + 1] * w11
                else:                                    # outside the baked crop: the box-filtered HDR, tone mapped
                    r, g, b = aces(*room.env_at(dx, dy, dz))
                R[i], G[i], B[i] = r, g, b
                LR[i], LG[i], LB[i] = lin[int(r * 255 + 0.5)], lin[int(g * 255 + 0.5)], lin[int(b * 255 + 0.5)]

    def boxes(self):
        for w, h, d, x, y, z in BARS:
            xs, ys, zs = (x - w / 2, x + w / 2), (y - h / 2, y + h / 2), (z - d / 2, z + d / 2)
            yield xs, ys, zs

    def steel(self, room, view, cam):
        """The stand: each visible box face, flat shaded from the HDR's ambient cube and the sun, then ACES."""
        a = hex_linear(STEEL_COL)
        diff = [(1 - STEEL_METAL) * c for c in a]
        f0 = [0.04 * (1 - STEEL_METAL) + c * STEEL_METAL for c in a]
        PW = view.PW
        for xs, ys, zs in self.boxes():
            faces = [((1, 0, 0), [(xs[1], ys[0], zs[0]), (xs[1], ys[1], zs[0]), (xs[1], ys[1], zs[1]), (xs[1], ys[0], zs[1])]),
                     ((-1, 0, 0), [(xs[0], ys[0], zs[0]), (xs[0], ys[1], zs[0]), (xs[0], ys[1], zs[1]), (xs[0], ys[0], zs[1])]),
                     ((0, 1, 0), [(xs[0], ys[1], zs[0]), (xs[1], ys[1], zs[0]), (xs[1], ys[1], zs[1]), (xs[0], ys[1], zs[1])]),
                     ((0, -1, 0), [(xs[0], ys[0], zs[0]), (xs[1], ys[0], zs[0]), (xs[1], ys[0], zs[1]), (xs[0], ys[0], zs[1])]),
                     ((0, 0, 1), [(xs[0], ys[0], zs[1]), (xs[1], ys[0], zs[1]), (xs[1], ys[1], zs[1]), (xs[0], ys[1], zs[1])]),
                     ((0, 0, -1), [(xs[0], ys[0], zs[0]), (xs[1], ys[0], zs[0]), (xs[1], ys[1], zs[0]), (xs[0], ys[1], zs[0])])]
            for n, quad in faces:
                c = [sum(p[i] for p in quad) / 4 for i in range(3)]
                v = [c[i] - cam.p[i] for i in range(3)]
                if v[0] * n[0] + v[1] * n[1] + v[2] * n[2] >= 0:
                    continue                                  # facing away
                pts = [cam.project(view, p) for p in quad]
                if None in pts:
                    continue
                ln = math.sqrt(sum(x * x for x in v))
                v = [x / ln for x in v]
                vn = v[0] * n[0] + v[1] * n[1] + v[2] * n[2]
                refl = [v[i] - 2 * vn * n[i] for i in range(3)]
                amb, spec = room.ambient(n), room.blurred(refl)
                sun = max(0.0, n[0] * SUN[0] + n[1] * SUN[1] + n[2] * SUN[2]) / math.pi
                fr = schlick(0.0, -vn)
                lin = [diff[i] * (amb[i] + SUN_LIN[i] * sun) + (f0[i] + (1 - f0[i]) * fr) * spec[i] for i in range(3)]
                disp = aces(*lin)
                a_, b_, c_ = depth_plane(pts)
                for py, ca, cb in spans(pts, PW, view.PH):
                    yc = py + 0.5
                    for px in range(ca, cb + 1):
                        iz = a_ * (px + 0.5) + b_ * yc + c_
                        i = py * PW + px
                        if iz > self.Z[i]:
                            self.Z[i] = iz
                            self.R[i], self.G[i], self.B[i] = disp
                            self.LR[i], self.LG[i], self.LB[i] = lin

    def shadow(self, view, cam, floor):
        """The stand's shadow on the 12 x 12 m ShadowMaterial floor: 30% darker wherever the sun is blocked."""
        mask = bytearray(view.PW * view.PH)
        for xs, ys, zs in self.boxes():
            pts = []
            for x in xs:
                for y in ys:
                    for z in zs:
                        k = y / SUN[1]
                        pts.append((x - SUN[0] * k, z - SUN[2] * k))
            scr = [cam.project(view, (x, 0.0, z)) for x, z in hull(pts)]
            if None in scr:
                continue
            for py, ca, cb in spans(scr, view.PW, view.PH):
                row = py * view.PW
                for px in range(ca, cb + 1):
                    mask[row + px] = 1
        k = 1 - SHADOW_OPACITY
        for i in range(len(mask)):
            if mask[i] and floor[i] and self.Z[i] == 0:
                self.R[i] *= k
                self.G[i] *= k
                self.B[i] *= k

    def glass(self, room, view, cam):
        """The intact pane: what is behind it, through the glass, plus its two reflections, then ACES (per channel)."""
        hw, hh, zf = PANE_W / 2, PANE_H / 2, PANE_D / 2
        corners = [(-hw, PANE_Y - hh, zf), (hw, PANE_Y - hh, zf), (hw, PANE_Y + hh, zf), (-hw, PANE_Y + hh, zf)]
        pts = [cam.project(view, p) for p in corners]
        out = {}
        if None in pts or cam.p[2] <= zf:
            self.pane = out
            return
        a_, b_, c_ = depth_plane(pts)
        PW = view.PW
        lut, mx = LUT, LUT_MAX
        for py, ca, cb in spans(pts, PW, view.PH):
            for px in range(ca, cb + 1):
                i = py * PW + px
                iz = a_ * (px + 0.5) + b_ * (py + 0.5) + c_
                if iz <= self.Z[i]:
                    continue
                d = cam.ray(view, px + 0.5, py + 0.5)
                ln = math.sqrt(d[0] * d[0] + d[1] * d[1] + d[2] * d[2])
                c = -d[2] / ln                                   # the pane's normal is +z
                F, Fc = schlick(F0_GLASS, c), schlick(F0_COAT, c)
                env = room.env_at(d[0], d[1], -d[2])
                kt = (1 - F) * (1 - Fc)
                kr = F * (1 - Fc) + Fc
                r = self.LR[i] * GLASS_T[0] * kt + env[0] * kr
                g = self.LG[i] * GLASS_T[1] * kt + env[1] * kr
                b = self.LB[i] * GLASS_T[2] * kt + env[2] * kr
                out[i] = (iz, lut[min(int(r * LUT_SCALE), mx)], lut[min(int(g * LUT_SCALE), mx)], lut[min(int(b * LUT_SCALE), mx)])
        self.pane = out


class Frame:
    def __init__(self, layer):
        self.R, self.G, self.B, self.Z = layer.R[:], layer.G[:], layer.B[:], layer.Z[:]


def quat_matrix(q):
    x, y, z, w = q
    return ((1 - 2 * (y * y + z * z), 2 * (x * y - z * w), 2 * (x * z + y * w)),
            (2 * (x * y + z * w), 1 - 2 * (x * x + z * z), 2 * (y * z - x * w)),
            (2 * (x * z - y * w), 2 * (y * z + x * w), 1 - 2 * (x * x + y * y)))


def draw_shards(fr, layer, room, view, cam, shards):
    """Each shard's face toward the camera, depth-tested: the room behind it through the glass, its reflection, and
    its cut edges in the pale green edge glass. A 12 mm side is under a pixel here, so the edges are drawn as an outline."""
    R, G, B, Z = fr.R, fr.G, fr.B, fr.Z
    LR, LG, LB = layer.LR, layer.LG, layer.LB
    PW, PH = view.PW, view.PH
    lut, mx, ls = LUT, LUT_MAX, LUT_SCALE
    cpx, cpy, cpz = cam.p
    edge_amb = room.ambient((0.0, 1.0, 0.0))
    edge_d = [0.65 * c * a for c, a in zip(hex_linear(EDGE_COL), edge_amb)]
    for s in shards:
        m = quat_matrix(s.q)
        nx, ny, nz = m[0][2], m[1][2], m[2][2]
        px_, py_, pz_ = s.pos
        vx, vy, vz = px_ - cpx, py_ - cpy, pz_ - cpz
        zf = PANE_D / 2
        if nx * vx + ny * vy + nz * vz > 0:                   # the back face is the one toward the camera
            nx, ny, nz, zf = -nx, -ny, -nz, -zf
        pts = []
        for lx, ly in s.poly:
            wx = px_ + m[0][0] * lx + m[0][1] * ly + m[0][2] * zf
            wy = py_ + m[1][0] * lx + m[1][1] * ly + m[1][2] * zf
            wz = pz_ + m[2][0] * lx + m[2][1] * ly + m[2][2] * zf
            p = cam.project(view, (wx, wy, wz))
            if p is None:
                break
            pts.append(p)
        else:
            ln = math.sqrt(vx * vx + vy * vy + vz * vz) or 1
            vx, vy, vz = vx / ln, vy / ln, vz / ln
            c = -(vx * nx + vy * ny + vz * nz)
            F, Fc = schlick(F0_GLASS, c), schlick(F0_COAT, c)
            env = room.env_at(vx + 2 * c * nx, vy + 2 * c * ny, vz + 2 * c * nz)
            kt = (1 - F) * (1 - Fc)
            kr = F * (1 - Fc) + Fc
            tr, tg, tb = GLASS_T[0] * kt * ls, GLASS_T[1] * kt * ls, GLASS_T[2] * kt * ls
            er, eg, eb = env[0] * kr * ls, env[1] * kr * ls, env[2] * kr * ls
            a_, b_, c_ = depth_plane(pts)
            for py, ca, cb in spans(pts, PW, PH):
                yc = py + 0.5
                row = py * PW
                for px in range(ca, cb + 1):
                    iz = a_ * (px + 0.5) + b_ * yc + c_
                    i = row + px
                    if iz <= Z[i]:
                        continue
                    Z[i] = iz
                    R[i] = lut[min(int(LR[i] * tr + er), mx)]
                    G[i] = lut[min(int(LG[i] * tg + eg), mx)]
                    B[i] = lut[min(int(LB[i] * tb + eb), mx)]
            # The cut edges: pale green, lit by the room, with a little of what is behind showing through.
            n = len(pts)
            for k in range(n):
                x0, y0, z0 = pts[k]
                x1, y1, z1 = pts[(k + 1) % n]
                steps = int(max(abs(x1 - x0), abs(y1 - y0))) + 1
                if steps > 4 * (PW + PH):
                    continue
                for j in range(steps):
                    w = j / steps
                    x, y = x0 + (x1 - x0) * w, y0 + (y1 - y0) * w
                    if x < 0 or y < 0 or x >= PW or y >= PH:
                        continue
                    i = int(y) * PW + int(x)
                    if (z0 + (z1 - z0) * w) * 1.002 < Z[i]:
                        continue
                    er_ = lut[min(int((LR[i] * EDGE_T[0] + edge_d[0]) * ls), mx)]
                    eg_ = lut[min(int((LG[i] * EDGE_T[1] + edge_d[1]) * ls), mx)]
                    eb_ = lut[min(int((LB[i] * EDGE_T[2] + edge_d[2]) * ls), mx)]
                    R[i] += (er_ - R[i]) * 0.6
                    G[i] += (eg_ - G[i]) * 0.6
                    B[i] += (eb_ - B[i]) * 0.6


def draw_cracks(fr, view, cam, sc):
    """The crack lines on the front of the pane, revealed out from the hit and faded, as the page's crack shader does."""
    if sc.opacity <= 0 or not sc.lines:
        return
    pos, dist, bright = sc.lines
    R, G, B, Z = fr.R, fr.G, fr.B, fr.Z
    PW, PH = view.PW, view.PH
    zf = PANE_D / 2 + 0.0008
    hw, hh = PANE_W / 2, PANE_H / 2
    reveal, op = sc.reveal, sc.opacity
    exp = math.exp
    cr, cg, cb = CRACK_COL
    for k in range(0, len(pos), 2):
        (ax_, ay_), (bx_, by_) = pos[k], pos[k + 1]
        da, db = dist[k], dist[k + 1]
        if da > reveal and db > reveal:
            continue
        a = cam.project(view, (ax_, PANE_Y + ay_, zf))
        b = cam.project(view, (bx_, PANE_Y + by_, zf))
        if a is None or b is None:
            continue
        steps = int(max(abs(b[0] - a[0]), abs(b[1] - a[1]))) + 1
        for j in range(steps + 1):
            w = j / steps
            d = da + (db - da) * w
            lx, ly = ax_ + (bx_ - ax_) * w, ay_ + (by_ - ay_) * w
            if d > reveal or abs(lx) > hw or abs(ly) > hh:
                continue
            x, y = a[0] + (b[0] - a[0]) * w, a[1] + (b[1] - a[1]) * w
            if x < 0 or y < 0 or x >= PW or y >= PH:
                continue
            i = int(y) * PW + int(x)
            if (a[2] + (b[2] - a[2]) * w) * 1.002 < Z[i]:
                continue
            al = op * bright[k] * (0.45 + 0.55 * exp(-d * 1.5))
            R[i] += (cr - R[i]) * al
            G[i] += (cg - G[i]) * al
            B[i] += (cb - B[i]) * al


class Renderer:
    def __init__(self, room):
        self.room, self.layer, self.key = room, None, None

    def render(self, sc, view):
        cam = Cam(view, sc.at)
        if cam.key != self.key:                      # the camera moved (or the size changed): rebuild what holds still
            self.layer, self.key = Layer(self.room, view, cam), cam.key
        layer = self.layer
        fr = Frame(layer)
        if not sc.broke:
            R, G, B, Z = fr.R, fr.G, fr.B, fr.Z
            for i, (iz, r, g, b) in layer.pane.items():
                R[i], G[i], B[i], Z[i] = r, g, b, iz
        else:
            draw_shards(fr, layer, self.room, view, cam, sc.shards)
            draw_cracks(fr, view, cam, sc)
        return fr


def click_point(sc, view, col, row):
    """The pane point under terminal cell (col, row), both 0-based in the picture, or None (the page's raycast)."""
    cam = Cam(view, sc.at)
    d = cam.ray(view, col + 0.5, row * 2 + 1.0)
    zf = PANE_D / 2
    if abs(d[2]) < 1e-9:
        return None
    t = (zf - cam.p[2]) / d[2]
    if t <= 0:
        return None
    lx, ly = cam.p[0] + d[0] * t, cam.p[1] + d[1] * t - PANE_Y
    if abs(lx) <= PANE_W / 2 and abs(ly) <= PANE_H / 2:
        return lx, ly
    return None


# ---------- terminal output ----------
RAMP = " .,:-~=+*vxo%#&W@"
HUD_BG, HUD_FG = (18, 17, 16), (243, 241, 236)    # the page's --card and --ink
STATUS_ROWS = 2
MIN_W, MIN_H = 40, 16
FPS_CAP = 30
MOUSE_ON, MOUSE_OFF = "\x1b[?1000h\x1b[?1006h", "\x1b[?1000l\x1b[?1006l"   # SGR click reports
MOUSE_RE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
ESC_PREFIX_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*|O)")      # a sequence cut off mid-way
CSI_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*[@-~]|O.)")          # any complete CSI or SS3 key sequence
ARROWS = {"A": "up", "B": "down", "C": "right", "D": "left"}


def to_bytes(fr):
    return ([int(v * 255 + 0.5) for v in fr.R], [int(v * 255 + 0.5) for v in fr.G], [int(v * 255 + 0.5) for v in fr.B])


def to_ansi(fr, view, lines):
    r8, g8, b8 = to_bytes(fr)
    PW = view.PW
    out = ["\x1b[H\x1b[48;2;%d;%d;%dm\x1b[38;2;%d;%d;%dm" % (HUD_BG + HUD_FG)]
    for s in lines:
        out.append(s + "\r\n")
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        last = None
        for x in range(PW):
            cell = (r8[a + x], g8[a + x], b8[a + x], r8[b + x], g8[b + x], b8[b + x])
            if cell == last:
                out.append("\u2580")
            else:
                out.append("\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm\u2580" % cell)
                last = cell
        if k < view.rows - 1:
            out.append("\r\n")
    return "".join(out)


def to_text(fr, view):
    r8, g8, b8 = to_bytes(fr)
    PW, n = view.PW, len(RAMP) - 1
    rows = []
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        s = []
        for x in range(PW):
            m = (max(r8[a + x], g8[a + x], b8[a + x]) + max(r8[b + x], g8[b + x], b8[b + x])) / 510
            s.append(RAMP[min(n, int(m * n + 0.5))])
        rows.append("".join(s).rstrip())
    return rows


def status_lines(sc, W, paused, fps):
    st = sc.settings
    spokes, rings = PIECES[st.pieces]
    if not sc.broke:
        state = "intact · click the glass"
    else:
        t = sc.clock - sc.broke[0]
        still = sc.still()
        state = ("cracking" if t < 0.5 else "broken") + " · %d shards, %d at rest" % (len(sc.shards), still)
    parts = ["shatter pane", state, "pieces %s (%dx%d)" % ("more" if st.pieces == "many" else "fewer", spokes, rings),
             "force %.2f" % st.force, "bounce %.2f" % st.bounce]
    extra = "t %.1fs%s%s · Enter/click break · P pieces · \u2191\u2193 force · \u2190\u2192 bounce · R new pane · Space pause · Q quit" % (
        sc.clock, " · %.0f fps" % fps if fps else "", " · paused" if paused else "")
    full = " · ".join(parts)
    if len(full) <= W:
        lines = [full, extra]
    else:
        lines = [" · ".join(parts[:2]), " · ".join(parts[2:]) + " · " + extra]
    return [(" " + x)[:W].ljust(W) for x in lines]


_pending = ""   # unfinished escape sequence carried over to the next read


def read_keys(fd):
    """Keys pressed since the last frame: names ("up", "enter", "esc", letters), plus ("mouse", b, x, y, down)."""
    global _pending
    fresh = ""
    while select.select([fd], [], [], 0)[0]:
        chunk = os.read(fd, 64)
        if not chunk:
            break
        fresh += chunk.decode(errors="ignore")
    data, _pending = _pending + fresh, ""
    keys, i = [], 0
    while i < len(data):
        if data[i] == "\x1b":
            if data[i + 1:i + 2] in ("[", "O") and data[i + 2:i + 3] in ARROWS:
                keys.append(ARROWS[data[i + 2]])         # plain arrows; Shift/Ctrl+arrows carry a ;2 and fall to CSI_RE
                i += 3
                continue
            m = MOUSE_RE.match(data, i)
            if m:
                keys.append(("mouse", int(m[1]), int(m[2]), int(m[3]), m[4] == "M"))
                i = m.end()
                continue
            if fresh and ESC_PREFIX_RE.fullmatch(data, i):   # split mid-sequence: finish it next frame
                _pending = data[i:]
                break
            if data.startswith("\x1b[<", i):   # malformed mouse report: skip it, never treat it as Esc
                i += 3
                continue
            m = CSI_RE.match(data, i)          # Home, End, PageUp, F-keys, Shift+arrows...: ignore, don't quit
            if m:
                i = m.end()
                continue
            keys.append("esc")
        elif data[i] in "\r\n":
            keys.append("enter")
        else:
            keys.append(data[i].lower())
        i += 1
    return keys


def nudge(value, lo, hi, step):
    """A panel slider moved one step: kept on the slider's own grid (k / 20), so 1.05 is the 1.05 the page would read."""
    k = round(value / SLIDER_STEP) + step
    return min(hi, max(lo, k / round(1 / SLIDER_STEP)))


# ---------- checks ----------
# Hit points as fractions of the pane, as in the page's fracture-check.mjs: centre, near an edge, a corner, off-centre.
HIT_FRACTIONS = [(0, 0), (0.383, 0.067), (-0.397, -0.493), (0.1, 0.467)]


def fracture_rand(seed, spokes):
    return lehmer(seed * 9301 + spokes)


def dump_fracture(seeds=3):
    """JSON lines: every shard and crack of fracture() for both piece settings, four hit points and a few seeds."""
    out = []
    for name in ("few", "many"):
        spokes, rings = PIECES[name]
        for fx, fy in HIT_FRACTIONS:
            hx, hy = fx * PANE_W, fy * PANE_H
            for seed in range(1, seeds + 1):
                shards, lines = fracture(hx, hy, PANE_W, PANE_H, spokes, rings, fracture_rand(seed, spokes))
                out.append(json.dumps({"pieces": name, "hit": [hx, hy], "seed": seed, "shards": shards,
                                       "areas": [poly_area(p) for p in shards],
                                       "lines": [[pts, bright] for pts, bright in lines]}))
    return out


# Two runs: the page's defaults at 60 fps, and fewer pieces, full force and bounce at the 1/30 s cap.
PHYSICS_RUNS = [
    {"pieces": "many", "force": 1, "bounce": 0.15, "hit": [0.31, -0.22], "seed": 7, "dt": 1 / 60, "frames": 420},
    {"pieces": "few", "force": 2, "bounce": 0.6, "hit": [-1.1, 0.6], "seed": 11, "dt": 1 / 30, "frames": 210},
]
PHYSICS_EVERY = 6


def shard_state(s):
    return [s.pos[0], s.pos[1], s.pos[2], s.q[0], s.q[1], s.q[2], s.q[3], s.vel[0], s.vel[1], s.vel[2],
            s.ang[0], s.ang[1], s.ang[2], 1 if s.grounded else 0]


def dump_physics():
    """JSON lines: breakAt's set-up, then every shard's state every few frames, stepped the way the page's frame() does."""
    out = []
    for run in PHYSICS_RUNS:
        st = Settings(run["pieces"], run["force"], run["bounce"])
        shards, (lpos, ldist, lbright), max_dist = break_at(run["hit"][0], run["hit"][1], st, lehmer(run["seed"]))
        out.append(json.dumps({"run": run, "count": len(shards), "maxDist": max_dist,
                               "lineDist": ldist, "lineBright": lbright, "linePos": lpos,
                               "start": [s.start for s in shards], "invI": [s.invI for s in shards],
                               "init": [shard_state(s) for s in shards]}))
        clock, t0, dt = 0, 0, run["dt"]
        for f in range(1, run["frames"] + 1):
            clock += dt
            frame_substeps(shards, dt, clock - t0, st.bounce)
            if f % PHYSICS_EVERY == 0:
                out.append(json.dumps({"frame": f, "s": [shard_state(s) for s in shards]}))
    return out


def square_shard(y, tilt_deg, half=0.1):
    """The page's physics-check.mjs test piece: a square plate, turned 0.3 rad in its plane, laid flat, tilted about x."""
    pts = []
    for x, yy in ((-half, -half), (half, -half), (half, half), (-half, half)):
        for z in (-PANE_D / 2, PANE_D / 2):
            pts.append((x, yy, z))
    # Euler(-pi/2 + tilt, 0, 0.3) in three.js's XYZ order: q = qx * qy * qz.
    ax, az = -math.pi / 2 + math.radians(tilt_deg), 0.3
    qx = [math.sin(ax / 2), 0.0, 0.0, math.cos(ax / 2)]
    qz = [0.0, 0.0, math.sin(az / 2), math.cos(az / 2)]
    s = Shard([0.0, y, 0.0], pts, 6 / (2 * half * half), 0, [0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [], math.hypot(half, half))
    s.q = quat_mul(qx, qz)
    return s


def selftest():
    ok = True

    def report(name, passed, detail):
        nonlocal ok
        ok = ok and passed
        print("%s  %s: %s" % ("PASS" if passed else "FAIL", name, detail))

    # 1. The seeded rand is the minimal standard generator: 16807, 282475249, 1622650073 from seed 1.
    r = lehmer(1)
    got = [round(r() * 2147483647) for _ in range(3)]
    report("lehmer(1) = minstd", got == [16807, 282475249, 1622650073], "%s" % got)

    # 2. The pinned math: known answers, and within an ulp or two of CPython's libm over a sweep.
    known = [(js_hypot(3, 4), 5.0), (js_sin(0.5), 0.479425538604203), (js_cos(0.5), 0.8775825618903728),
             (js_exp(-0.1), 0.9048374180359595), (js_atan2(1.0, 1.0), math.pi / 4), (js_sin(math.pi / 6 * 7), -0.4999999999999997)]
    bad = [(a, b) for a, b in known if a != b]
    worst = 0.0
    rr = lehmer(5)
    for _ in range(20000):
        x, y = (rr() - 0.5) * 20, (rr() - 0.5) * 20
        for a, b in ((js_sin(x), math.sin(x)), (js_cos(x), math.cos(x)), (js_exp(x), math.exp(x)),
                     (js_atan2(y, x), math.atan2(y, x)), (js_hypot(x, y), math.hypot(x, y))):
            worst = max(worst, abs(a - b) / max(abs(b), 1e-300))
    report("pinned math", not bad and worst < 4.5e-16, "%d known answers off, worst relative gap to libm %.2e over 100000 calls"
           % (len(bad), worst))

    # 3. Shards tile the pane (the page's fracture-check.mjs): areas sum to W x H, every one counter-clockwise, no
    #    shard crosses itself, every vertex on or inside the pane. Both piece settings, four hit points, 10 seeds.
    def cross(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    runs, worst_area, problems, counts = 0, 0.0, [], []
    for name in ("few", "many"):
        spokes, rings = PIECES[name]
        for fx, fy in HIT_FRACTIONS:
            hx, hy = fx * PANE_W, fy * PANE_H
            for seed in range(1, 11):
                shards, _ = fracture(hx, hy, PANE_W, PANE_H, spokes, rings, fracture_rand(seed, spokes))
                total = 0.0
                for poly in shards:
                    a = poly_area(poly)
                    total += a
                    if a <= 0:
                        problems.append("inside-out shard")
                    n = len(poly)
                    for e1 in range(n):
                        for e2 in range(e1 + 2, n):
                            if e1 == 0 and e2 == n - 1:
                                continue
                            p, q, u, v = poly[e1], poly[(e1 + 1) % n], poly[e2], poly[(e2 + 1) % n]
                            if cross(p, q, u) * cross(p, q, v) < -1e-18 and cross(u, v, p) * cross(u, v, q) < -1e-18:
                                problems.append("self-crossing shard")
                    for x, y in poly:
                        if abs(x) > PANE_W / 2 + 1e-9 or abs(y) > PANE_H / 2 + 1e-9:
                            problems.append("vertex outside the pane")
                worst_area = max(worst_area, abs(total - PANE_W * PANE_H))
                counts.append(len(shards))
                runs += 1
    report("shards tile the pane", worst_area < 1e-5 and not problems,
           "%d runs, worst |sum of areas - %.1f| = %.2e m2, %d..%d shards, %d problems%s"
           % (runs, PANE_W * PANE_H, worst_area, min(counts), max(counts), len(problems),
              " (first: %s)" % problems[0] if problems else ""))

    # 4. Free fall: before it touches anything a shard follows y0 - g t^2 / 2. The page's step (velocity first, then
    #    position) puts it below that by exactly g dt t / 2 at every step: y_n = y0 - g dt^2 n (n + 1) / 2.
    s = square_shard(2.0, 0)
    dt, t, off = 1 / 180, 0.0, 0.0
    for _ in range(90):                         # 0.5 s: 1.2 m of fall from 2 m, nowhere near the floor
        step_shards([s], dt, t, 0.15)
        t += dt
        gap = (2.0 - G * t * t / 2) - s.pos[1]
        off = max(off, abs(gap - G * dt * t / 2))
    report("free fall", off < 1e-12 and not s.grounded,
           "after %.2f s y = %.6f m, g t^2/2 says %.6f; the gap is the step error g dt t/2 = %.4e at every step (worst miss %.1e)"
           % (t, s.pos[1], 2.0 - G * t * t / 2, G * dt * t / 2, off))

    # 5. Flat drop from 1 m with bounce 0.5 (physics-check.mjs 1): the rebound peaks at e^2 x 1 m = 0.25 m.
    s = square_shard(1 + PANE_D / 2, 0)
    bounced, peak, t = False, 0.0, 0.0
    while t < 1.2:
        step_shards([s], 1 / 180, t, 0.5)
        t += 1 / 180
        bounced = bounced or s.grounded
        if bounced:
            peak = max(peak, s.pos[1] - PANE_D / 2)
    report("rebound e^2", abs(peak - 0.25) < 0.03, "peak %.4f m after a 1 m drop at bounce 0.5 (expected 0.250)" % peak)

    # 6. Corner landing at 60 deg (physics-check.mjs 2): it tips over and ends flat on its face, still.
    s = square_shard(0.6, 60)
    t = 0.0
    while t < 4:
        step_shards([s], 1 / 180, t, 0.15)
        t += 1 / 180
    n = apply_quat((0, 0, 1), s.q)
    still = math.sqrt(sum(v * v for v in s.vel)) < 0.02 and math.sqrt(sum(v * v for v in s.ang)) < 0.1
    report("corner landing", abs(n[1]) > 0.995 and abs(s.pos[1] - PANE_D / 2) < 1e-3 and still,
           "face normal y %.4f, rest height %.4g m (half the thickness is %.3f), |v| %.1e, |w| %.1e"
           % (n[1], s.pos[1], PANE_D / 2, math.sqrt(sum(v * v for v in s.vel)), math.sqrt(sum(v * v for v in s.ang))))

    # 7. Shards come to rest and stay there (physics-check.mjs 3, shortened): squares of five sizes dropped tumbling
    #    from 0.5 m, at both substeps the page can use (1/180 s at 60 fps, 1/90 s at the 1/30 s cap), still by 20 s.
    worst_still, worst_w, failed = 0.0, 0.0, []
    for dt in (1 / 180, 1 / 90):
        for half in (0.015, 0.03, 0.06, 0.1, 0.2):
            for tilt in (12, 60):
                s = square_shard(0.5, tilt, half)
                s.ang, s.vel = [1.4, -0.9, 2.1], [0.12, 0.0, -0.5]
                t, still = 0.0, None
                while t < 20:
                    step_shards([s], dt, t, 0.15)
                    moving = math.sqrt(sum(v * v for v in s.vel)) > 0.01 or math.sqrt(sum(v * v for v in s.ang)) > 0.05
                    still = None if moving else (t if still is None else still)
                    t += dt
                n = apply_quat((0, 0, 1), s.q)
                if still is None or abs(n[1]) < 0.995 or abs(s.pos[1] - PANE_D / 2) > 1e-3:
                    failed.append("%.3f m at %d deg, dt 1/%d" % (2 * half, tilt, round(1 / dt)))
                else:
                    worst_still = max(worst_still, still)
                    worst_w = max(worst_w, math.sqrt(sum(v * v for v in s.ang)))
    report("squares come to rest", not failed, "%d of 20 drops flat and still, the last by %.2f s, spin left %.1e rad/s%s"
           % (20 - len(failed), worst_still, worst_w, "; not at rest: " + ", ".join(failed[:3]) if failed else ""))

    # 8. A whole broken pane (More, force 1, bounce 0.15, 60 fps): every shard over 5 cm in radius is flat and still
    #    after 12 s. The smallest slivers by the hit are left out on purpose: the page's own code leaves those standing
    #    on an edge and rocking for good (checked by running index.html's stepShards for 60 s in node).
    sc = Scene(Settings(), lehmer(7))
    sc.break_at(0.31, -0.22)
    for _ in range(720):
        sc.step(1 / 60)

    def at_rest(s):
        return (abs(apply_quat((0, 0, 1), s.q)[1]) > 0.995 and abs(s.pos[1] - PANE_D / 2) < 1e-3
                and math.sqrt(sum(v * v for v in s.vel)) < 0.01 and math.sqrt(sum(v * v for v in s.ang)) < 0.05)
    big = [s for s in sc.shards if s.size >= 0.05]
    rocking = [s for s in sc.shards if s.size < 0.05 and not at_rest(s)]
    report("broken pane settles", all(at_rest(s) for s in big),
           "%d of %d shards over 5 cm flat and still after 12 s; %d smaller ones still moving%s"
           % (sum(at_rest(s) for s in big), len(big), len(rocking),
              " (radius %.3f..%.3f m)" % (min(s.size for s in rocking), max(s.size for s in rocking)) if rocking else ""))

    # 9. The camera: from camA the steel frame fills the picture height but for the page's 12% margin.
    view = View(120, 40)
    cam = Cam(view, 0)
    ys = [cam.project(view, (x, y, z))[1] for x in (-OUTER_W / 2, OUTER_W / 2) for y in (0, PANE_H + 2 * BAR) for z in (0.0,)]
    span = (max(ys) - min(ys)) / view.PH
    report("camera framing", abs(span - 1 / 1.12) < 0.03, "frame spans %.3f of the picture height at 120x40 (1/1.12 = %.3f)"
           % (span, 1 / 1.12))

    # 10. The embedded room is the page's own texture: re-bake it from ThreeJSShatterPane when that repo is next door.
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), HDR_REL)
    if os.path.exists(path):
        fresh = bake_room(path)
        env = {}
        exec(fresh, env)
        same = (env["ROOM_SIZE"] == ROOM_SIZE and unpack(env["ROOM_DATA"], 3, ROOM_SIZE[0] * 3) == unpack(ROOM_DATA, 3, ROOM_SIZE[0] * 3)
                and unpack(env["ENV_DATA"], 4, ENV_W * 4) == unpack(ENV_DATA, 4, ENV_W * 4))
        report("room is the page's HDR", same, "re-baked %s: %s" % (os.path.normpath(path),
               "byte-identical to ROOM_DATA and ENV_DATA" if same else "differs from the embedded data"))
    else:
        print("SKIP  room is the page's HDR: %s not found" % os.path.normpath(path))
    return 0 if ok else 1


# ---------- main ----------
def parse_args(argv):
    ap = argparse.ArgumentParser(description="A pane of glass in an old room that shatters when clicked, in the terminal.")
    ap.add_argument("--pieces", choices=["few", "many"], default="many", help="Fewer (12 x 8) or More (20 x 13) pieces")
    ap.add_argument("--force", type=float, default=1.0, help="how hard the hit punches the glass, %.1f..%.1f" % FORCE_RANGE)
    ap.add_argument("--bounce", type=float, default=0.15, help="restitution on the floor, %.1f..%.1f" % BOUNCE_RANGE)
    ap.add_argument("--seed", type=int, help="seed the randomness (hit point and shards) for a repeatable run")
    ap.add_argument("--at", type=float, metavar="T", help="hit the pane at t = 0, print one plain-text frame at T seconds, exit")
    ap.add_argument("--dump-fracture", action="store_true", help="print fracture() results as JSON lines")
    ap.add_argument("--dump-physics", action="store_true", help="print breakAt() and the shard physics as JSON lines")
    ap.add_argument("--selftest", action="store_true", help="run the self-checks (exit 0 pass, 1 fail)")
    ap.add_argument("--selftest-control", action="store_true", help="self-checks with clipping off and the impulse reversed: must exit 1")
    ap.add_argument("--bench", type=int, metavar="FRAMES", help=argparse.SUPPRESS)
    ap.add_argument("--bake-room", metavar="HDR_B64", help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if not FORCE_RANGE[0] <= args.force <= FORCE_RANGE[1]:
        ap.error("--force must be between %.1f and %.1f" % FORCE_RANGE)
    if not BOUNCE_RANGE[0] <= args.bounce <= BOUNCE_RANGE[1]:
        ap.error("--bounce must be between %.1f and %.1f" % BOUNCE_RANGE)
    if args.at is not None and not 0 <= args.at <= 600:
        ap.error("--at must be between 0 and 600 seconds")
    return args


def scene_size():
    W, H = shutil.get_terminal_size((100, 40))
    return W, H - STATUS_ROWS


def write_safely(text):
    try:
        sys.stdout.write(text)
        sys.stdout.flush()
    except BrokenPipeError:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())


def bench(frames, settings):
    W, rows = scene_size()
    view = View(W, rows)
    ren = Renderer(Room())
    sc = Scene(settings, lehmer(7))

    def run(label, n, step):
        tim = {"sim": 0.0, "render": 0.0, "encode": 0.0}
        t0 = time.perf_counter()
        for _ in range(n):
            a = time.perf_counter()
            if step:
                sc.step(1 / 30)
            b = time.perf_counter()
            fr = ren.render(sc, view)
            c = time.perf_counter()
            to_ansi(fr, view, status_lines(sc, W, False, 0))
            d = time.perf_counter()
            tim["sim"] += b - a
            tim["render"] += c - b
            tim["encode"] += d - c
        total = time.perf_counter() - t0
        print("%dx%d %-34s %5.1f fps (%s ms per frame)" % (W, rows + STATUS_ROWS, label, n / total,
              ", ".join("%s %.1f" % (k, v / n * 1000) for k, v in tim.items())))
    run("intact pane", frames, False)
    sc.break_at(0.31, -0.22)
    run("t 0..2.2 s: cracks, fall, camera tilt", 66, True)
    while sc.clock < 8:
        sc.step(1 / 30)
    run("t 8 s on: %d shards on the floor" % len(sc.shards), frames, True)


def main():
    global CONTROL
    args = parse_args(sys.argv[1:])
    if args.selftest or args.selftest_control:
        if args.selftest_control:
            CONTROL = True
            print("control run: clipping off and the contact impulse reversed, the checks must fail")
        sys.exit(selftest())
    if args.dump_fracture:
        write_safely("\n".join(dump_fracture()) + "\n")
        return
    if args.dump_physics:
        write_safely("\n".join(dump_physics()) + "\n")
        return
    if args.bake_room:
        write_safely(bake_room(args.bake_room))
        return
    settings = Settings(args.pieces, args.force, args.bounce)
    if args.bench:
        bench(args.bench, settings)
        return

    if args.at is not None:
        W, rows = scene_size()
        if W < MIN_W or rows < MIN_H - STATUS_ROWS:
            print("Make the terminal at least %dx%d." % (MIN_W, MIN_H))
            return
        sc = Scene(settings, lehmer(1 if args.seed is None else args.seed))
        sc.break_random()
        while sc.clock + 1e-9 < args.at:
            sc.step(min(1 / 60, args.at - sc.clock))
        view = View(W, rows)
        fr = Renderer(Room()).render(sc, view)
        text = [s.rstrip() for s in status_lines(sc, W, False, 0)] + to_text(fr, view)
        write_safely("\n".join(text) + "\n")
        return

    # Everything that can fail is built before the terminal changes, so nothing here can strand it.
    rand = random.random if args.seed is None else lehmer(args.seed)
    sc = Scene(settings, rand)
    ren = Renderer(Room())
    out = sys.stdout
    fd = sys.stdin.fileno()
    old = None
    if termios and sys.stdin.isatty():
        old = termios.tcgetattr(fd)

    def enter():
        if old:
            tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG + (MOUSE_ON if old else ""))
        out.flush()

    def leave():
        if old:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)
        out.write((MOUSE_OFF if old else "") + "\x1b[0m\x1b[2J\x1b[?25h\x1b[?1049l")
        out.flush()

    redraw, suspend = [False], [False]

    def on_suspend(signum, frame):            # Ctrl+Z: only note it; the loop suspends between frames
        suspend[0] = True

    def do_suspend():                         # give the shell a clean terminal, take it back on fg
        suspend[0] = False
        leave()
        signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        os.kill(os.getpid(), signal.SIGTSTP)  # stops here until the shell resumes us
        signal.signal(signal.SIGTSTP, on_suspend)
        enter()
        redraw[0] = True

    if old and hasattr(signal, "SIGTSTP"):
        signal.signal(signal.SIGTSTP, on_suspend)
    enter()
    view, size, paused = None, None, False
    fps, frames, acc = 0.0, 0, 0.0
    last = time.monotonic()
    try:
        while True:
            if suspend[0]:
                do_suspend()
            now = time.monotonic()
            dt, last = now - last, now
            W, rows = scene_size()
            if (W, rows) != size or redraw[0]:
                size, redraw[0] = (W, rows), False
                out.write("\x1b[0m\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG)
                view = View(W, rows) if W >= MIN_W and rows >= MIN_H - STATUS_ROWS else None
                last = time.monotonic()            # building the tables is not scene time
            for k in read_keys(fd) if old else []:
                if isinstance(k, tuple):
                    _, b, x, y, down = k
                    r = y - 1 - STATUS_ROWS
                    if down and not b & 64 and not b & 3 and view and r >= 0 and not sc.broke:   # left press; wheel ignored
                        hit = click_point(sc, view, x - 1, r)
                        if hit:
                            sc.break_at(*hit)
                    continue
                if k in ("q", "esc"):
                    return
                if k == " ":
                    paused = not paused
                elif k == "enter":
                    sc.break_random()
                elif k == "r":
                    if sc.broke:
                        sc.reset()
                elif k == "p":
                    sc.settings.pieces = "few" if sc.settings.pieces == "many" else "many"
                elif k in ("up", "down"):
                    sc.settings.force = nudge(sc.settings.force, *FORCE_RANGE, 1 if k == "up" else -1)
                elif k in ("left", "right"):
                    sc.settings.bounce = nudge(sc.settings.bounce, *BOUNCE_RANGE, 1 if k == "right" else -1)
            if not view:
                out.write("\x1b[H\x1b[38;2;255;255;255mMake the terminal at least %dx%d." % (MIN_W, MIN_H))
                out.flush()
                time.sleep(0.3)
                continue
            if not paused:
                sc.step(dt)
            fr = ren.render(sc, view)
            out.write(to_ansi(fr, view, status_lines(sc, W, paused, fps)))
            out.flush()
            spent = time.monotonic() - now
            frames += 1
            acc += max(spent, 1 / FPS_CAP)
            if acc >= 0.5:
                fps, frames, acc = frames / acc, 0, 0.0
            time.sleep(max(0.0, 1 / FPS_CAP - spent))
    except KeyboardInterrupt:
        pass
    finally:
        if old and hasattr(signal, "SIGTSTP"):
            signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        leave()


# ---------- baked room data (generated: python3 shatterpane.py --bake-room ../../ThreeJS/ThreeJSShatterPane/textures/abandoned_tiled_room_1k.hdr.b64.txt) ----------
# ROOM_DATA: the photo the camera can see (azimuth +-50 deg around -z, elevation -58..+14 deg), ACES at exposure 2.4,
# sRGB bytes, PNG Sub filter, zlib, base64. ENV_DATA: the whole HDR box-filtered to 128 x 64, RGBE, same packing.
ROOM_SIZE = (213, 154)   # from a 1024x512 HDR
ROOM_DATA = """
eNqUvQegpFV5Pj5fL/NNn9u3V3bZQsdCkSKoiCBFRNFojDFqYkk0RRQFEwua2IkaKxgbUowUBRapu/Rl2V227929e/udXr5e/s97
ztyliPn/siyXy8w3XznnOc/7vO3MDR94jWHqURQnUYx/BUGIoygliPgfL4hFIQnjlO1FfTlVVVT2r5K20kkKh0imZRlWRhQlvCpK
ombmVTMjSDLeTJI4lUpC35UVQ9HTsmYkSaSoac9uSrISBq6iW6lUyrfbqpEWZS3wuopmCZLkdepapiSqlqTocRxKihn6tqyaOCFe
SWLcG/6IceRLsh4FNn4mqQQ30ziy/fYf/EjRjdj3X/+2S8pL1uKzgignsZ9K0fFJFKSSGGcI3DaOV/RMSsT7Oq4eBw47Z4Dfo8BJ
Jak4CnH/cYjPxvQ4cYjfI6+Lj0ehL8oqjk+iEOf0O7XA6Xbrc5vu3pLvH1y3bqGq0oDEYeR02rh0t91qNVtJHHcabWtkzc9+c0ez
1cEABkJKFgWcKIkSSRQuO3WpsuCYH//6rsGcVrbUtKksH+yzFiw5svc5PLIsyJJimGaSNeS5qjMykt8/WjEN+eSNA9VWPDk+2z9U
6jqRJqf8IBZEUVZk3wujJHG9cLCcdhw/W8i1ml1ZEk1TDcIok814rqca+EeKEgHz7znukuXDTz+xB7/LshyFIc4fBmG74+L2VFXu
OoHvx7omDfTR3I1PNmYqHUFI6RoOl1OCPDJcGBzIYn4VWXK8JFewVE3Prz7H7D8mDj1ndv/41ocGRpbmhhZYa8/H49Qm9/zgI2fq
mhJjwGMMQpIkqTAM6Wec8vxIxsALooNHKJoYcEUhmOH0GF4rk9FNS9Z0vC7JkiTJWjqnAH4pwbXprlQduFIwoSkhpajAUqRoaa9L
8MMMApBAcOC0gUNJ1X27JWsm5rfbrKQLA0q6CGCEgSNrGRysElYFSQWGY1wOf/GipBBs6Px4TxAb4ztv+/5/AX4A/bmXX9a39FhR
MXBrSeSnCCoBIMSPxGexRgTAi50tJUoEaAJqgGtEXidFn4qAEIBQABZTdCiWTyoOQ6+LFzGYGCKRDgsDuxl6ttuq3fs/m9K58vEn
rVIUOhCD4rsePthttexOR5al6nTFGFp9ZO+zjzw7OtW0lw5kipaGBeEHUV9GXTVU0BetfeaxRzKmksvo2bQWemL/suVh85CsSI4d
uZHa12foinBkrLpo2UAUCxOHpzaesGCuGgTddgqjkaSwGrp2YGUtUAom03a8VsvtK1uu46WzVpxgOmNZFgI/sPJ5PBVQmgIw3Aj8
g3nv68seOjgtKXLgR77np9OqLItBEGgAmKI0G93ZuY6V1oaH8hjPIxONZrMLnGTSqhvQ/IwM5Rcs7sdIhp4fBElxoKyZZnrJ6ebA
2hhzOXdg8pn7+xcss0p9mXVvwvpvTI/+9z+fJ9KcSHEcKzJID6s7JC5MRC8IwQhhIjhetHAgG9GMSJinbDZjptN62iIgqhqmRwT4
VB14w2ddp2Ply8AScIWbFGQVs4d3MVN4xes28KnQcxUjDaCC9AiHKRF3IsmymS2FvmcWB2UjLxK5ObjJwAOYpdDHkQRC/CTgRSEu
GWGGJAXnwRM0Jnbd9t3vamYaw3n+lW8vLV4rKjruFtclZgsJCTgwRWwTCfiUKIHeCHtJErh1zAs4TdFzuBAGMKaHJaoD1oldCYpE
nnQeGIgwwC94JQq82HdoquzmptvukvTsq888yUjjzn232+nU67AOnt112m1YjcrkjNS3zJ7ZX6219hyaAe2MDOTbHQcDu7DPzKiq
sWjdzMFnTVPDulAVGUjvW7Y86Y5jyQN+za5QLuumJkwcaYwsKqqGeXj/kWM3DE3PuLiElc/i8XwHRBxm8hZmJgUCF4R6vZtOa57n
5/KYLzXEjdkuFpCVz6TTBp7Yd+x2yxkY7gcltqpVxplYWaLdtctgYU22Oy7IxAf3+8HUdNPQ1eGhXOx5Y9PtWr1rwrjpiuvFuq4u
GCmV+guiqASYRMvS0xlZ19NLzjL6VmK43OrY5NO/719yDOgls/psUdFq4/vu+OpVmiKGAU7uC7TIYymV6to0yD5uBCcKYtsN+4sm
aEDXdRNWAZSaTsuKKmBZ0jyKnEbAPIZVALlhToEKWCA6H0FbxcFxD351vIVZk1Rwl4dJEhj54F0tnce8e3YjXRyRzQIQgnsGRYe+
I6sG5prYLwqwQIChyLclFbeUAIogNxBRfWL3b7//PQVWPgxe/44ry4vWgBjp3pi95vAjrhMYp0kK0R1wJeDqICuX3UMgiGoUdPEi
FiMxJ5sIhluB8yfORkRIPyM8e+h1utUJArDTfuD2O71EPfP809LZXEJ22/adrtNsYgjBBoqqzI6Ny6VlUWus1QaFxu2OrcGi2S5A
PtKfViNBX3RsY2IHCMd1fBiw2E2VV6xO7HFcPfASL5QzGUEWU1MTjUXL+qMgGB+vrz9xleeG3a5tZYwojExLb9RagIoopDzHyRaL
QNGS1cu7tblMuR/Ao1XkuXPTFVVTFQVmR4etc22nUM43Kg1YeLfbdXAYbESUQEXgb7tlKxgtSXacoNNxsQZzltaxPUgy2w7wFmxf
FKdKebNQyMDggpoUTYYxBLGAl9LLzkv3r8SIufXx2W33lpcci0tn17weszN3cNvWWz+jaUroBxhj1+lGvg9M1asNEm9JgmUNjDiu
B5UCqAF7ZHk1XTMMgBw8BtL2fU/T9Gx5gAjQyJKhIvsI+6aS1QNCcEbiqwCU6LXrmG6325CJmiS8qJpZoMJ3WoqRYfBrmYVBxSzS
yQOXtB9MsGoCP+A90m+iTB8MbNJpYD+giIG/evi5O358I5Qk4Hf+VVcVFx5DCo0gFBF3kYojxUpMGIcCO0mKKdhUisNPoqUn66QS
YYh8G7QZJwkTFioehpQebAI0ShKzwYkxAknkuc1ZWO3A6Tx0y2/qdnLuheemczlcEVYk8l2/2/LsjtPtQArOjU9ofSsEewojhn/a
AGGM0SOROVg2lDCxlh1XO/Q0BAsgkTa1Ts3vW32sFMzARDq2b9upfEGVJWF2sr545QLw2KEDU2tPXON2PRvsl01jpiC2220HoCJB
hQFXNXDXyIqldqOSLQ95JAZg2ECANq1ZISHbIWudRsPKpVvVOmbWAdpgv8PE8wJION1QcatYEYaVhkWuVhp4EMuUbT92vQjUjfuE
scSo5jJGLp/JF7NWLkNrVpCYCyD0n/ROLT/C4Dcxt+3evmXrYYryG96E2Znc9di2314Ly47hBCG43TbMiqIpjVoTax5EYbfbeIrA
82AL4JsA0kzkwc4aAJ7juDio1D8ITBqZIuZWNXNcKJFCk2SAHyMMhACZwBIwUJ8etYqDOAUsNZEY8EPWOeEiEB+BdTbzQ0z7qQQ/
FexnwyuBIZb1LJ6CEEUYiHCSuKfi6J/m5O7ffve7ipmOA/+MC9/Yv2Ij4CqTXEy4E4GDoHAJZgQ/iQFPmIefR64ERICsAmZ0eODS
c0TEcszgkq9C5AnkEfXBHyHHBcvBa8+yM/hbbv/l4fHm2W86M9/XJxIz40Afyy2A8HK6cRBO7t+nFJeqcT2kEfW67TaEfatjY3JH
+i05is/6++/c+40Pg4zhPkDdMPitFf1pzCasfasd53JYC2J9rr1w5QLc4uje8ZUbVjhdF2frHx5sVmq4nSDCyGDBi3anm4G7Ue8s
XLXC7zaNXAlXxU2lYs+1vYAZO2BQz+Qxy7Iq240WMDY7PgGDFzFfAHqVlEAc2Q5QofkQqUFo2x5Uopk28GLHdhcNF6ZmWkCELIqL
lw3nSzkZ9ihJAHWsAUkz+k76C8UsYck7lbHqrof6l28U/G5uwwUY6rFt92+/4181TSXAiApkG64K2m8121gagJbdajK97cJ2wILA
AwOVJTSPAlZ3tlBWTQtuBTkaJngPP/PwXrHCmBwjlxgqKOYT6rtGphCRCYY8s+Go4EXSfiqcGhKBCqZMlGCdzcIQbhjagLGfFrpt
xcgDqABhj7iYlsMBOCmwTYouJTSn9t5+w7fhHRL7vetdhQWr6S0AIw5Jy+GD/DjwGMPwPPxgpmgVCMzIQifgSMIdIEcOb8S8FaLH
iABJa4rzJH4CFTFp/SrOgPt5+s6bd+6duujtF5m5PLPjMsAApsGD+3YXtzq1f19ijShxDfcUYB5bLeZXOoApdFnJTJ919c9/969X
BJ4DHyGTMbx2lF+yym+MAvxhkAQxrE4oplLNhjM4UsCUHR6dWb5quNP1XdcrFTOw6bA6jhuADSDCYUMNQ4XPu2jxALwLwzIxyYAQ
7CkMNGhEIH9WMyyj1SBX0enYpmV2mk1MvG5oYEEQP8iN4iE03QkMLlYe3Jlmy+nvy7lu0HX8gXJ6rgYulQb7s0Mj/TDiECywCSAY
nBqDXDz+3YpZiBn7NfY8UlqyLuXbuXXnA36jT9658/dfVAiueETZc7tiKoZX2261yVQlAvgQXI0xxnlwTsgfWGNwmqppVianWTlM
h6LCd4h5IEWzChTrYGKJ5ovsFNkvRTPpAorug+U0k3kcgB8mGRLOAAjgX1DgBfCzm0Z+AHiDlCSMyYBfi+4fzjJMMMGP1CZ/C/fW
Q5EA+O277TvfUHSinfPf9ReFBatwgEj2PST8QDyxWNBR10Mil1wk1JFb4XNmI8F5NOQCcovZR/BG6Cc0IFz1Ea2Rv6UYFFxymgI9
rPfsPb95dtuhS666NNM/QsdA0Dgdr1PHkfC1wckz+/eEWn8+A1XWtdtNDxPpBbbt4g/s3frFA2d/5uff/pvz660Olr6uSsuGB7TB
pQd2PBUEEeROOpPvtCqKJISRLMsBbniu6pTzStuJuk5Qzqn1lmeaateJBC7i6ebpl768bjuhrhNzdp1Qpp++Ci0lYxTwM4V3IfNh
ugtZHQ4IeK+Q0+tNmLYUPoLXIb1A0SAVTL1PbkIA35rkpR/CFfD8uJDPDA5ki+UCcItVqWqYZPJMcZOF494tGzmMqNucbux+oLR4
PZy1/LrzMHwHHvnNE7++GmpOIGkJRzKQREE39C60AQ23FPtdIQnBhO0WVHQLl4NiNdJgPA0TDR4jaUQaL1H1DBnfdB548O02UERe
caYI5gHOyQozXxW+BuAaeLCnJtfnABUZX7wO4wuf3bfxKdywqBhx4FL4Bcg0sgQ/LU2sIimc/STSfj7OTCgi9ttz+39+ixwiQTj/
Xe8l+JFbJFO8hVlJFj+J+CvkPiTwIxKcH3fFA54Mfsz40sIAIMkAUNyP9FJI6BVENqHsFWgggCoMoUIpLBlHz//x9s2bd1z2nitz
AwsI5HhgzwnsBkDodNsYJsAvUEqlEljdAwKblard7QZ+0O16T+44fPnpq8+55hfvOeO42WYHNwdj9u5zN7iZRb++7Q6w9jEL+gYH
+x97bm/BVAeK2T1HKqoiWrrmQMd5ET0ILUHu2QsUJIrJApFRA4R6vC+ACygUyJhFZAEsvrroXfZLnPT0MQ6Kyd8XIqZdmG6ht1RZ
AIq9MMaI+xEEBZm5heX0KetGBsoZHLBoyRDsuJ62yARTACHsf9UHZC1D2q853dzzYHHRusTr5Ne/AfO4996f7rzz8zhVlFDwmKKK
pHYSp9MieR1G+EMi2qe5g4FRWOBX001oWphFCp5A1ykaE+0qmTJZCRyKpcADFcnjIL0kkCMsk+sqq7AsOJ6cWYq3pPALjmHs4uKc
+DyIUc+UZTMHpwPTJNJHOuqL4Af7SLE7Zpe560EEKAitmf233vANikymUucBfiMr6UiRKT3isTDh8CPTmXArzJwkOdVjM/oDNPLw
IONMmi82NQmPurB5EBgLYnIi5oOn/E6FqDJJxp7bct/vt1z23iuLC5bh7GBmgDNwWpHn4DHdbmtm3+5Y7+8fsHA8HAe71XA63Vaz
2Wy0n9wxdsWZa173qZ+954yNc60uYKDJ4l9feOqyV73uU1d/Gbe7ZmH/0NDA5q27C2l1oJTfPTaDA/KWWW11wI0CFxFE7UKqF6hM
Edjg9wF+JKQS/oBRzOGXYljtgSrFfyefisWYktRRVOIFcsDmYWlqJHUAeLzoBvhJ51w5aAF+lqmWiun+oT7Ql24xJWak4SbkN7yb
nETMZXOmuffhwoI1cbdSPOGtgN/uu7+37/7/IBdIAKXIge9ioDGh8J8wFWAq4m/SQhSUjDyYfpoXnBaiTiSLmiViSQlh4EEBwr+A
6JWYv5linq9EdpnCs1x94QDwHj4LWpDZW1D4cEvwaBERHUXwnHYN/otqlWQ9A3UNMx+4Hd0qgWpAj0xTUciOPBHFoE9JHH5iZ270
1m//O3wi3OLr3/meefZTMAlCT8XRAAvcUyb44S3yXompOKHBBIP9WGgFxJti7hsjFRb0S3EiYHhkvg9zscTIaWJycCczu5+8/Vd3
X/zOSweWrYbXw/IsUei0Sf4F0C3e7N4dTowJyuJZcDUIGx/6rNutzFYefHz3lWcfe8Y/3/SXrzuu0rJxBV0WP/v3Vx1z8Uevet0p
oCxiv6GBRwl+2kBfcffopKZI2bQ+12hTdIh7X/OIElLMOethKBFTHJaEPbaEmK7i2GNUOc9vPZgxhucMyX/h+oMevZxR4Xs7fuSG
cbVDQTm8tWLQOuGYwf6yVSxkoP0AP9ggPVPQLTKIufVXUTAf660129j3SH5wRdSeKZ/yNoz/zv/5xoEHv4mD4TpjKEMmkGDUApce
ym43VCj5wJfEFNRJ5JLyxGlUA2ZdJmdQ1hzHge1O50taOgeYCTyUIdBPZs8NcicpLIdpDcFXvtPBi4Q6wA8vkfbToIvsdo2CMJqO
50nnBrTCCOc9wMOzG+QF+45qEL1rZoH+N/TJ843gekhM+knd6uGf//sXctkMlv3ZV76ruHANIRMYi2OyJnHQG1ahF8fDWynyQWSC
GZYZzVnEwTmfbqNFgQ+SP0Ksq6V63CIwTctIgWR2i0nCsD6285ff/9lbr7psYPkaPom4Bm4bshPimaL+gJ+vjKxY4HaakNmh60Ke
wS+enZy596Fn33Hu+tP/8afvPfO4WsfG+BmK9PmrP7D8TR969xnHQ4+tBvwGypuf3ZuzjMG+4p7RCcAgk9arrW6KUTSjvxRnbPwG
BUcLn/4mLBBB9wMDQDHlHsTI1JJNY0tKZB9MzTNf74j5IQuZKcfsZk0lo4NJko4XTTRcXAUfXNZvnbxuZOGCgq4p2UIOfzXDkHVL
0Q0wQGbtlWSFMeWtmfb+zTnAz66WT7wE4//czV8+8OC3YCjDiGYgpshqxNxVSsMAE2QiMf4pqEU3sDuwzHDnAe0UhZoFLW1peho2
SLdyGgu5AGhsBiOCIqVCDD7jAB7k0zz8NI8cEAO3xHJwEGPwXEzAiSDn2oqZ0XIjLPACqoRQ7KpGLqIQtAb0U/CNzGVIsegwoPAO
CzJ2q+O3feerumEKcfy6K64qLT6WfGRgjDSbwE1qinmszDNK9QKG5EfP26YeN0apHt0JzHALhLHAYbDkXNjTSuw8gF+bwQ9r+uCN
37jhrVddPnzMCbj5mOJ+duiSz0sHhMHc3m22Jy1auxoDC63rdZqubQOZlZnZPz6y7W1nHfuaf/jJx950cttxFRhWU33/X79z2Rs+
dM3bTsc1B8vFdLZ06PChXBqy3mo2qxQuiMRaq9OXhdGR8vl0u4PFKIQhgSWIYtcP4b8A+LBIJDvwigdXOzI0OB8CX3N47EY3AFzT
htzqwp1JBczWAqUhs9MQeFChEHt+GONToFzAD4fgU3UbF4FGFdaM5E5YN1IqWtms1TfUZ1hpMoKqAfBg5hn8FIJfc6ZzcEthyXFG
/xIe1918w8f33v81wIngRyQd8TwCLVjcLikirPQQk4HBdOp113EwqGAV3aQqApZWgB0MjExes/IiyTyBa3sW95NklphgIUByEzAI
XreFy4HtFEaMmBZynFn0g/vIMLVatl/NDNCZKbVhQAmA8ViNgdbL0rIMhUSU7nKzgoNb0/vu+tH3mPaLX33hxf0rT8TxoP0UNzcM
fjzuxwmMRaRJ8qa4RBdYCpgFFRnwgoR5IAIL7CQcjWRwj7oeEc+MxKHLfWLg/0dfvv4t77hk0frX8FQjcaLTCp1OTCnPzuzebUGs
L16/Ee5/6HUDBw4ajG8LXnCnVhkpZU/64Hd/96X3UI5bkwuFzOCCY5a8/m+euPGTJBIEyXHFNCXek1rVyedpQucqTqEvp2mUeMj1
leHLADCe40jkjqXsrkMRmCCQVch0Ce4q7rNZb4CdYMLgQsJABR4F81zbLfbn5yYrmiZ5Lrw50XUD6AIqO/H8bCaNz7ZaNrxauNyu
5zfbLmYMhEjJCvgCqjQ4kCsXM8OLhtJZC9YQ8KOYP5BkpjNr356SdCxPr12tbb9ryVl/CdPptmuY2Qe++qF9D3+fhbkwOzHlnik8
SxFvFtVPUQwnoMALvBI5iQyd8tpBEML7kFSdZJgkU5YWxhfOgiQyILCMFeMJwA+aExaW87iZ62NyzsDggxAxRNBF5HqwoynrKslQ
5EZxRLX6KXQTulwJqOliHHL4RS+CnwLbxbJm5N105g7e/cNvyRQgiF990SWFRWvZJUQ2dzJzGiSuErldFPhbLDbY00I9+EVHPWUe
IeyhkUWvUyyLJ/SEIAUVQ7fNot+a16n913Wfe/MVFy858XV0afZ5sB/8DkqjuHbl4I6uHQ+tWErh78jHW7AFgeviF0XyRbu74b3f
ePZXV4MnMIDpjJU2+haf98H9930rDAIobKfr5vsKuNX6zGx5qA8GdmaiMrBsFYYXQ50u9HWr0ykaQKgU8vi6zRr0c+h2cMO5/kGI
d6jlTmUiXRro1uZUXRcAP9dNZzP16encwGBn7gik25F9B8BLgC7MHOgOLKTSHxloxCNbWbPTtjutbr4IBRt1Og78BhhGTNzAYLE0
UE5nMkShrqeaaat/RFFVY+mbExGuR+jWpw/e96N0/zCe9+BTW5U4sjL64ad+STwchiCrwHMx7ACR52M6IkWKoS1TVKmitqrV0G6n
yC8G/ALm2GqsoEXFAaqZ0a08hW3J+IpYXMxGCZQRFlKKDlfFgL0k1efZ9NN3RJYpBhpFeOgsawuqwFNQ0q24QLX6WOSQlRwchR+M
b8wrXlL84PkotMDgN3rPj+D5aoDLqW99GzwsqLX5fLTM8APwetx08oXDywx4nEHgOlvoecrcq2XwE/kvXO9RLomlPDj+2DmhWAKS
1p3a9z776TdceuGKU86hYaGShoTsLyvTgr6t7IfxFYZXrsT4wxMJfRurjxXRtKSUKzvdde/5j523fi4kL9GxsnlTLyw8528O/vEG
ioTHsY1JL2cEWW/OzpaG+5PQnT4yN7hyHWgDH8D4tysTOgX24ViRAfWdrqhagd3EtJYXLQt9KieDBdSzJadVA/x4WkYzjW6rke0b
dmqTqmlNHjjgeXANPcaimMpQM7RsPt2otXBWM61Twsb1jKzVbXVd1yfMUDhQ6B8s58plVYHYhhjLmPmyrBuSImkj56Zk8hnd6uGd
v/tebbqmKjIWH1ijkDcPPfkLSAEYV8xm6MGOhLCZOC3mRE4FgJ9AZTlKu1YB/GI4+RFFHJj8I4KluoI4BjDgYuO6Mnm+VO8HjKlm
Fu8SwCj7pmCC4PlirCXNxLCLLPvAJL3CEiSkTiVZgSY38kOAH4vlOjzup5p5qtFSdAYAihmwXAbL53L4CVKncmjTT7+JdSELyUkX
XpEfXsWgJfF4XY+yeixH/EZ1BcAwS/kxI0tBZmI/CiirzFURjuo9coeZRyxwN5kRKFPpVANDfiZL4dzwj3973uVvXXHyOcwFiFg2
BLbDI+UF+O19xvbEBWvWYdZxsNOc88GNnoNfFSFUve7ad12//ZbP4rTQhIaZzmUGFp7z1/s3fQtkCEeuU29lcpogG+1arThQwBmm
xipDq9dKGAwmLSix2z/CDBk9aui7Alk9GEpRt7K+F5Kq99qKkXFaDc1gCj+IDcvo1qt6JhfA7uSKM6MHu13bs13fcxknRIVyoTTY
f+TAoZj4k1wZmD9F05yu7YP3UiH+G0RJf3++NNCX7xvCh4AH1cqzXL+g9r8mpeYjt+1M7dj3yJ2zR+ayGUtW5Wy5L2m3wH4SM5f4
CVcgRf6p6sEpAxggYym+CE8q6TSqkYOFHFC0KwxheWPmb7HaUd8A5xb7RKq7AqtIzATLsmaK5HgSQeF/MQtwOjDaLI1L0T9KnrLk
FPNNVIwnq5GzAT/FKrPCPA/ykXK+LO4nMfjx8iru87JACKvWY+Nyz39eHQkKnI3XXvF+PT8EHCW9MAOjLwJOzHK7rNBlvsCPhQMD
ToY8n0J4DBwIZoFlgUGVBDMWrGYmO+nVoFJwNorY8QmrW/juJz989sVvWX3aBSyoSCiFaQ6cJvN1ksq+Z7vdcNHGkwl+vut1Gr5n
B8w3Ce16OnTXXHX91l9fQ7VGnmfoatYqLzr3AzvvuF41TEh/u+NmCiYu1a53CgP5wHZqlcbIqjWM0vGoru9HKtRRTPmmXkmkrIBm
KDUpJJB5ZsYCccEhtZt1ikbIVE1qWobTbhu5QmN2xkybjcoMXoQCDMNAU1WsK5AVPtjtOnBsnW4XZ3AcL5tL02GOZ1na+EQNtLNk
+Ug2n7UAAywVKmPNwLhjUNTieik9EHut7sTWA5sfqM3Ulq/fuORNH5aNzMFbvnz4yZ8zJID0lMB3MIqEKLo4+V+uF1BdhJhyWnWv
3YKugLPj+3gciad1cXC2UNStArk5pPuoGpXK5OCMURhQ4/l9PCvRF5wOtwtiZG6szh1tTl+UwKUgHjzftp4fVtJlIIEOk3AzTg9+
qp70VCXBj0WMKWlO6FMNoPqxn36u0e6YmnLG+7+UYqKuF86n6BXlKQKnJbOT8BgXw7DKi6kIfiQeKDxO8Kaa5zhmOrDHdex3uihD
M4U0WKyGHFtWAwb4/ejTHz3pzDPWn/c2yoxzcRhAz/hU22w3q/u3djscflS45XXqIKjAsxNIx7AjdaqrrvjC6APfCVzwoavCo0gp
i8/729EHbqBIqeN02262TP5dq1rLD5Qj358dnxo5Zl0qgj8YKqqAk+lpA/RI3hCrzMG4eG7kdFoqXGDXtYplt9NSDCtwuqpp4CFg
kfW07juupBlwB4y0VZ8YxQO2Gm3Hhq9hBERAgpnJWPm8lrZmDuxlhcRUc4dTwW1SDK02W2u1nBXHLMmV87pVZI6PxEwP7I5sDh8v
mwOR1/Lrh2e2P+Z1w9XnvV0ZWIvRG73lS3sf/C+JKi6pLMr3HPYLFkWAQYAVBdgxDDig22j4VA9DERWYTMPMwPuGVwGwpXMFPQ07
q2HugD4ixjAg+mPwi5mU6mU9WL6DlfCRAmTlczEP5BIaqYhdgQnQC3A9yimqqvKoNrUHP09WTBYVEZj2C16oGeDwU/Qnb7q21e1m
09rJf/EFFvR62Z8Eegna6QVYMvqF+ErNR/zoJ8FPZP4si4QxZz6ZjwTyIjEWyUm48uMF+QLFFvwbP/vR1ccdf+ol7xNZSoV8K4If
nRAisD66vVltLTr+VTFZPd/rNjBQFIKGgXbrmtdaccnnDj34n57TiUhd61j8Sy/4BLSfopuh69htL9tXwGA15yrAISxRdXp25Jhj
KfITJyD9IIgh5CTNYomZEJcADEBQTqcDN9cD5HQDxgXGF3SgGAZWm293qJLKIwfQdzsQhF6rQoWyzXa70YTj4PkRpJNhmpl8ntIo
rk1S31BBWU67Bc9dTVuz45OVSmf1scusnKXqJiv2VPFDy+RTgqIPnSSZfQlutzVZeX6z78VLT7tYyi3EYB68+d8Ogf0EQInlfCO+
3gVgL4FmSGD/fagpgeoqbbuGG+vKigpfXTPSIf2hWcsW+3BRXBG3BPrD8RA6AtXGm1z79eAXE/wwJgRCijbryXzlEov26BFxb8pu
zuqZPq0wzOmRfgaemi6w6jVzvteDh0REjg1W0KrjyCd+8hk7CLKmcsJV//ZK8CMygkl92Uuh06Kyc5Z6ZjxHceyI6v18VllKmXaW
mPNSzGSz+gSJCz9upin5G4UgzN985bN9C5ac896PY9Vwow8Y00oRJCK7sZ3VycryV5+FMaFYA4iACgKpVj+wq2bUXfHWz0Lpud12
imofQAf+sjf/4957v8nyRD7cFCNLoc7a9GyulAYZwhwvWLkCnJ6CnejU0/mikc1j1uEUi1BOHsZTtlvtbrtjmGqn0QAvOd2Onslm
CiWZytSlwLGNLLxjB84jloOsqq3pQ67tgfpqc3VNB/xi3VBhVXUTuJINU4cXoJsGi1F0ssX8zJGpqfGp2bnO0iV9xf5ScXAQfCBp
afIBjHRKVPWhV0lmCWvTb07Wdz/q+6klr71ISA9gfA7+6jq4Hgr1FRGDRDzyTEPqpSJPTIIwIusG/R/4rlubxTqi0lDfB94oLhhR
4DxfHuRpOLgGrADB4BxFxYGsKp5RVK9GhSXXKI/GxB5mLQDiGahoNul4SI5M2WBZD5AkOUQQjQqVC8p6hqUniFlZkFBhIReRMS3Y
z3jsx1d3HLdczh339mv/D/Bz25QWpAg5z6nxD/L0FAuxBA6YgaXh5PnIjMAVZSrpsSLTft593/tXx0+94a8+SvU8TJuA2Sg6BND6
TmNsB5TP0pPPYKqDYjIUrSYX2Jk78GxRiVZeft3231zbabVlMYZ4z5rZJW/+5P57vi2QcvbDIGUVMj5MabWtKrHb6SSSnusvUWSr
25keHR1ZvsjKpQMffE43BrMeOF5CWcWEScHY7npEi2Go6RR61kwdjwfqgzMLdIBMuh2707Hxq+NSBBvKgjrIVJm1mIF4FOgxiDFF
UYy0lqLWkXB2plmttWudcOP6RcOLR4pDI8AAqId6gnSTRNXwaZKeB4e49fHO2HNhJA1vfJ2UGcTI7Qf8nviFqqQi8g6p4QhzLVB1
mYOZwtgBYFQ5L8No+k5txm61QD0eBINhhjA7ARWT5IplzczAQID9AAcqd49jHhIhSx1QqZJEwh7uEoUBIdK8dpVKsDCbzGwxRKmg
dmoT8LqqVdCzg1QvxyRiSE1w+CCkY7pXgMeiNL2smSD2DL2iP/rDq90wKuWt4668llXb/j/BL3I7lJ5TuFEWXlQAIhz9lGc3AD8W
NpR4GUnCE6RJLx3MvZunf/u9w/uPXPi3/6wYOQrIJGTcqfAMXjaM76HnYK8WHf8aDlaQHsuG+FQZUzmoeY0lF/zz2JaboMDxoiLL
UhCMnPXB6W2/xZNGsJ2NRn5oCLINs6BIIF5YbsXqG8Ro+91WY3zfwKp10H6UK/QDgpnTgnkRFJOWigii62I2oarAddBLgBRum0xV
4IG9SXD6XqtaaVaquULa6XR98K0H6yPzQBU40DA0K5ehFIpIgWxW+0GNabMH9+3ZNzM4WOwf6utbtISCIRSeClm9sW4uOUfUSLp7
9XFnZn8YSwOrT5EyAxivw7d/+eDj/42lQDQmyGR8SVNBqHjwp8RUwGiR6rHxCtiv22riTlzHBRUDhKziIUln8nDNqAaGlB9VwFCj
B9WgCryQnrtgsJc8+oefXqcGuNI0Eh5ESpozV5EK/3xHz/arVqn3QRWyp4ODmSE2uP5nIRfei5GwVhEqfwBbPv6TTztBXMilN779
cy+A50XaDxOTkrSXvhbi/OQ4U/Fe6kWc+RL4+XaDlWBJjPcSHs1OceeC2Qseg9n78C3bNj9x8Uc+BbXAABoyo+zSUgL8Du9sNpqL
178qojYlvO6xqlesMr8zvUdza0ve9I/jT/6ORGXklBYsT9xGZuXZkIVCkgJ4WhP704MrU5Qsw4SoUJ2inmNVvgm8hoP3fbNvxbGK
pqUY5jGiXnMG4JN1LAQPxuvAc8/LCjmM1FNGzbAUpAWKCL3QWhgbsAmIM4CzGTObhSUC/wb22S/252G++wb7FV2HD03pDKh9zWQR
L3lu37N/uOvptCatWbtowTFrEsb2uDHW6yGbS84VFAtiw6kd9mYPxIlcWnminB3COB6+7UsHttykqSIlqKFPmPgTKd3gY8yFxGeR
Blkgc9ntzk5BRWDy280m7/LAmMMFSlsZeEzpfJmKXjQDlCvyilN401qaVY94zFxGEnUMRaKiB92GROVVShJ0U+J84RNr14XB1bPU
aElxP0qRmIz9DOb5Eq/O90gmLP4nMO1H7jYQvuVHnwpiMZdPb7zis69sfBN4AcqfwI8b33Sql8/lNVYh71ZgVUqe160zj4O3MKRY
aXSKU3HMItI8JTe29f4td9918Uc+rWWKrL4mZLVajP0CB/CrVaorTj6LCxJqm4oiSoh4DlzytGGUjz0vmSdtth6jF3P40Rj4PEu/
2KeKd992bX5kMciKVX+RivA6DbAfeIDRt/uDr/10UVYulbLwO6ginwmnhOrXMc5UQMXD734UeT41StqOD1/GieJj1y1esKA/benZ
fAa+c0KlRwaAq6YBMBNTPLvzkTtueeS8yy/WdS12phXdkqmz2yQrLIjGktcLSjqhrMe4M70Xj95/zKliZgDwG/3Nvx3Y/GP4OxF1
DkY0ljGvT1bIaGJ0ohAmH7TmQeY2Kk7HJoKMIpmEYsxqqRQrl4cnYmTyWBP8L8cSVS8wwMSUvNAo7KyZPfg5Tcg5KoTwO7zKncfW
WArP1jJ9arpE8IsY/ChBbFLOl1UbgvNZGJm5HvOeL1U4CMkj3/8XItyc9WfY75WMb0KlFZSsIfYTXvSp+CiAYcbAfvOOkjivDxMG
vIR3HrFUcjK157EHbrn5ko9+Rs+WGfwodg3fhBXeO7Wx5+uzcytOObsXfuxVP0F9dTGnqizll5w0Dz+KYb0Mfm6zIetsAULL0XKT
wbw8voR7O3jPV7MDw3Q2UBmso2G6nTZwBeebcJUSb/vPn55/+RuIvlhXC3xYgThf40KaOfIRL8/gfI7DOpXZe269b81JqyHq4PxS
5hjzS9VUumIV8V+ocWjM2ecfefgPT17wt5+BFHQmHoPmIxZSDZYdFfWFZ4uqReWmjUl39gA07MCaV4tmCav1wC+vG3vmV9QDHrqA
h0jtdQGBgaQ+1ZND8uEkgB/cUq9Zs9sdQlNAjm1Iq4cAkCv14WF1q0D+rWawElOBiyG2U0GUUGkoc2MBvzCCMxTYDSqGAUlST7fI
gKfwUkPITs0qqxaP+82zn55mTZcMflQkT1E4xnucAKntAsP28Pc/BRLL5TMbrrjm/wC/wKFSiR78Un8KP5hsKoBM4p7TwZDWq71n
eUOuBPH7zL4n7/vFLy764MfSxRFBFHo+L60+Wj6AX3VqYvWr38g1w3zeOAURGNpVcHpx5Wl/nv0SuKPQuKy4JlI1jQY59EUmWfHa
oU1fyw2OJBQyIp0lqWrgOCwywARqkrr3pz9/3WVvUa0cWz3UIC/IKmVOWYyoV+TMgrTM5cfkyIHduut731u0ZtmStWuMXMmnHm0N
c0Hwy/SR1aGEaTK7476nHth27t99Eb6qffiPgB/1MjBHAJdSh04TWY+Y35xxZ/d5tju47rWiWcQ1D/zic2Nbf0PFJ5FDiTCZ2qtj
xjAUTOgFRSjWR4/UqNqtDtXBeJQ5pcIxNkH58oBmmLzihWAPn6JXkc6KZ0gBUfKClXKR9oMu8O0mlXKB/dw2L1kR2QHM+DrwfBWz
QIkSqqoy2f4bZtLTfmQTWTcQz3ZF3BGGFsFifPD7n8bVczlrw9s/+3+EnwCJ/mfhF0OZd3h7HW+O4+UHCX9OXsbPcirN6X233/D1
Sz/yz5nyAlZYSMQYedTViKvM7Hu6UW0c89o38M0WmCkn6sb6chtHpKDTv/HihLMrDBBTyy+GH9Q3dDW3TySwReGoFYb5HnvgGzC+
EPAYdXjHOAlcDKZJyFsHdB+5+bbT33YpOYY9pFHGFw9CspyTeRLz9CgrPKPVgWm6579+sPrU45ad+BqwSLc6qWXyAAP0lmpRkktU
FNzr3M57n3v4uTM/fH0qcu1D9ycsxcmqjomdtAVn4GAaBsBvbh+Met+a10gEv3j/L68de/Y2uqXIwyixPGzIQ/0Ri9fxoiPeYuO3
G90WzYLngSqjmJL0lGfLlQY1OEXpHMcBbW7A7RHGUNWZCeIV9Zh5ldp8oCTBfjQOIhlfllZg6blIAM2yKB+HH7WHaOmQuuEMVq1q
8DTxkWfuNXPF5vThoNtK6dl2q17MKktPOnfLr38ESZzJGMe94/858ELwo+QmC0f/OfgFBD/OfmQX5aRX7scCL6wzjidX2rOHb/32
9Zd8+JO5waUcRWzgXIEy2n7l0HO1mZnVr7mAx6u5yaYVB0ZoHBG60wMnXkFdD2KvOTo1313ClR+P/BD6UoQZkZsAliuEfjjy0Lez
I6vx2cDzWeOeDEziLWhsaliO48d/+7vTr7iS+hBZppKijm4HypC1Coq9emgCTCJy7UQBp9amH//kxDecObDqRMxFpzpD3T0y9Rpr
uQGJHEywX1Td/cCuzc+85oNfh5lo7rqNpxJUHV5AmmrKh04nGw1J2ZwC+2FRlNe8loxvHO7/+bVj235LMZCIsj+Mo0IeyAp9N+lp
bJ6xAlI6drtF+yG4Lg06q5UF5+RK/bgW9fmSJ6IrRiaZT3KxXVkAbZuXPfOSFWI/rv1os4IuN6A8y0/xsdCXjSw83x781HTE2pFw
fZngRw08O+/8YTqXqYzuAWhd2Wo73uTe5/vyaWpyLvdnLG3D26555cALORTyy+BHnqkkCeQR/y/s152HX681+GjBCyuG6fVX2PXp
X3/tuove/5HiojW94gTWs0nPFfjVw9trM9OrAL9eyDDhQUsQvt8cD2uHBk+6Ik5JvPxVehn7kTCjciNWBmzLLLpFuzZprGjcbVa3
32wOrMJHA8flmHVbNdpyR6S0Oxb1wzffcsZlbyUpQRFb+LQOLtO3/vzErbJda9zAafMEzfwFKWT0wE9/esIF5xcXr2U7nNBq813f
zPcxsU1ur5gKG4ce37npwVd98OsJlVLdQ9IR3gHZQdrGRxl8rcgiZsz47o19r7z29JSWxTPu+dk1h57+DduAxaO6C83AkmGlKSqM
LW3qwuqaBMpYO06z1e104ZjD+MJD90Nq2wHv5Ut9mm6Y2SJt06NqulVMuEki10NntrfL271ZYbzEap5bTDZAAHfYcpO4OOSQk3UL
9pe1h8Q8Q8e0H/d8I94/C5Fb2fXw9LbNhw8eFrIFqk5MUla+lCmVMml9w+VX/0l8j/NT9ErwoyZfQX4p/F489ZEfsKKpXgEMOQU9
3daD3/wfpzn7i+s/fcG73zew+lS+awcGkNXtUKFs7cjzzdmZ5ae+8QX09pLFXipsO5M7B064zAsS3t+kqkrotDS4MPyu4rA5dyTb
v5AFuiMqqqQYSajoKiRgaM/W9z2g5QZFqhsBT3YhwGCC2YCLgUM1h0/+/r7TLr6QF+pAP+GJyss2WIteK2ChiSq9TimAXksCi/26
rYN/vP+/vrPu9Wdl+hfrmRLLYPsQ8JqZVVglM63E2G2Obtn90KMn/9VXMSnu1OMAKO9AxKzRZjVDZ4iqydhv2pt+HrIhu+zElE6R
gedvunpy550SKQoKktMmGN0W5B88axqWKKI+JxaiF8N24HidVpvilkCgT88OsGl6Gp4vfBOed4MJllgTB1NlVGkQs31RJJbvwAoK
PYpy0OOJSkQZf5mxB0kdrGru+2PN6pk+Fur32OsudbqRdNSIIUFKrD2tM3tg8ol7R5/fWbE9XRY1ScwNjRiZrKnKJ77zmtTL2YwR
GgwlDfVL+BA8QEusZ3znw30vgh9Gdd74xr1G9XntlxxN2VD9QVI7vON3P7zh9AveDIzhWZzakUN//AX8NW1w2dDak9uVKRDYohPP
na+DiLyZvd09D+gL1lgL19d2PThy2vuCENNZA42ouX6/Np5fuoFIjxpS25UDTxWXbsCKF+MEjIFVQ5ECTQMAQnu6svthvTAMYxWG
WNQtLGG/2+L77VBVf7e7c/Pjp7z+TFbnLbEuZGf4hAvU3CKmH+WegedbkfACHSikw088+IOvL9ywvrRkFbQ9VUZRUESnmB7rNSNz
GXYbBzfv2/LUiX/55chpupNbeFMzTqZZOQyRvvAcUTHp1Iz9rNKgnBkS02WM5/M3fnpy512U/yIhD3gYnt0h+Gk624onpu39GMmL
QRsmwm41QwpF+kEQuS5F89LZXCZfUkjyGbzGj1fQ8ZYVlqAnaSSxSj/VyAUUZCP8sE2r5gsPWLqNcr6UwY9UqwD2o2J7qniRIQMU
I0umnHdBsjgznmZm/9P24Z31ySObtzw9MlRSFTE7MKxbOUMVT7rqWsZ+wsvZjz6u/KnxJb0tqS+NNr8o8BJRaWhP7PGk8NGesHn2
41Q4tWvLH278wdqTTzzpLe+VyJdJtffcUz+8p6sNPXrHbdm0dsqFVy46/pwX1oPb6jx502xcNg3ZH9u66h1fiSIqL/cO3O+YS6X6
joHT/hLnheYHupJE1fqX4XdZy0GpTD9z++qLP2jkygBK0J2d3f5Ha8Ea8v9ht7q0SwCei0yJZvqu7XS9XZs3n3Lu6ewhBKZI7ZFT
r1DS/XTvItuSkfYS6S0Mlkmp2XN7Hvnh145941tyQ8vmK5SoIIq2DzLy1C8Drzn2m/s37d3yzInv/WIEH2ri4cBuU2mrGOu5PmBd
W/R6gTYECP3WjDuzNzuwMKXm5Ww/bmHnjZ+Z2HEHc+cp3SZTAziYM1R1jYfBJZEl0GAWw67bsd0uVcGyDXJAfrFhmGmwTabAEr4q
0EvwY+WjrDcv6tWHkOozeNIWC5MdIDGbZrMe4YRt2KKGLPlF2wAaWQ4/VgOjUsWLbjHHWWelyBJvjcTyn3jyzvbs1O5nt1rFfNBu
pMsDRiY3ODK06k0febmR/V+NL7mZPVi+MvzAwPOtbQKroO51MR6lRH52tzl347UfL48MnXHJVcWRVZCszfHnD91307I3f2h82wM7
H/jDq6/80NCaVx81vrQXyoE/1lxZSpxgdMuit1yrmNlEkIPWHAxwY+e9Q6e9m1qJndbc7sfU3KCgpmf3PmkWl0opcW7/U8ec9Qaq
mReFsFuZ3v7H7MI1lI6kdkW6uYi8ddqqETcIrnjq7rtPP211ouWx0OzKBDTR4MkXmkMbqFGaOVSszxTTQS1v+Anr3Nh732O//PEp
b/8Lq28xL3Rku5qItMedZnHNjtFpH7x/9yOPnfje6yEgvaktXqsC1YaJtsojmERt4TmCSK2CXn0iqB4wLEvtXyMaeUzo9h/9y8SO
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
"""
ENV_DATA = """
eNpMvQecZVWVPrr2uTnHyjl0VYfq3A1NNzTQ5ChBEAURUBQcHAw4o0OL//ccdMYZZMw6mFBUokhGkNBNauhAh+qq7urKOd26Od97
1vvWuYXv3/4uVXXvuefsveL3rb32NvbprntNisimKTLj578fiSiTUqQRk/xj4weTXvmTcAnhUirqld/lu/LSjL8qn2nL7yv10fXK
eM+sLT9Hq9xXx3/KXPk9g1/yeIhc57dqlCkxxQs6yVg+eob6x7OIrCaNrLiXRftoXLjX8nhLOhmjt+BzuUbGZAxEnrl8jfwsL89p
eejG32WuzJWp8tyPZFB5duUNtTwWDJHS+E9Or4xdZLJ7Y5izeK+4fG+5l3xmPOv/up88h4258z/mpC//rSn1D5nLXOR7vPy5yE5+
VuSpKtP6v8YvX638rMicjZmojx5tvGNe1oXI592Ptd9b1tQ/5iY6MeN3qwyqrJOm62RmHeNgQ3cpzM2OzzSbieYKMk9FdhjOCqdG
4XKZvn9sSd29wsMR6E7mKOOQ56hlHdTZNfrZYFJV2TQK4aXhmhiuzesfyUdRFH/f2u7m759Iqk+2uHk8WaJa2ITosQo//zCWVG4o
Xp4rYxXdFytKoxq7ifwWZYyxVK7I8CO5iTxEF2JbJa7ITzfmqpEZ15vFpvAzuay/LMak45n6sq2LrZUw37FsmW5dHeaZfJny5f/f
T2xcpgYrUQ5yS2AOWSgvK3aNn7P4zjxeMt9qjK8a82h3mehXIynlwzxcGKD4n2HTy/qWOX1kd/J7xVYq9izzE7l+NO+P7LKgV+wq
LzYmNoGRx2GY8vrGaj+nMJ4UJpXB+ylccOzieuhfI5PNQn672bAXkUuqWBn7eLJAi5kSpXFtAnJxQL5X9FRzDH+vC9jo6UPTapOD
yIOHVsGwvncyof4V+v/uQFIZ9qcqtveNlT7OYEw5yHIqV6Y5KHwWL5gAbfBq9MZcTm0JmskCOSzgeXb8zOKbaSgiaDZxE+yt2qbo
4bGUcd/isj06TOLj0M2yddfAvgJWEwVxY5FVHvNI4CXmJfMR+XjMlaAhdlAQP6RlESplPLfahbvhKXGJQcZ3luMP/ndOm59HMjp5
MB6r6KFYJFOxRNZSiX40EFcfxSrRwUe/O0xkjBNDM/xB9CT2NQdh3Nbu4qFEiTrw4W/HM0rG7oUByL3dhk2o5diCOFNmw7ZsuJfP
rBnz9uN6mUEKN3TCgOQamUNpOT5ZcO0inrMAmS8WylTCHObx+20tLha9//z8ut0yd/ElqNaQfxR2+qk1fl4qKFrC5I/N5WgMY7xj
fTWHPBb+9z2TSA86ndtopf5kXhVhC0rsCg6jDFslum11gGdTJXKKTeO5ZXyehL9EoXMX/MyL50GEchtDViPQ+Xi2RKlCUZ1TY6NJ
jEF80gunq7ZZeAEGWAOhaNB5CD9/O5JUluWY58c14vdiDzVOs+EbIq8Ynic3tyjxaX05+kEnRl7QjDgjsVv+RiijGAb+UU4LOczU
7bNRtES0gOtEDzFc2w+nMeO7Tvh6m0mnVR4zhS0V3X4PNv/1Li/HMMfCch4pYoCS2xh6yy/7ZdKwDTZioczlBO45mCnTZp+FGyCX
vy/k1Qa/lSQuyLB1jBriMPQtYxW9lj/KOVzxeXmZl/2hIPnRaqF5zD+FGWVlbvkS3b02yIlyJRg+1B9TLoz7yas777Xh/knMfS6W
URsCkB/mNJtiPrpYpK9vrOJh6LHVb6OpPLMNlqUyBdo/l1YtHqVykMv+hQJ1V/s46LKSF3oI2xX94uCckjhWxLydlop9Xdvg5qml
EnyyTG7ofilbseXlFG7EqANLebqk0U4NNlbjsNsi3nsb9/94nYuN3Ib/1OJ+j4wmlV3mi1ctfN2JOYkMDBxRruSoj2KoxEn5suQk
sSmRuw+xSnKQ+KYHY/v+QNqIK1/rdHGyKPJAHoYMcyYzLcIGFPQ5mJN4QBTUdNqKmPfEeEqFLMrI1zY8X3QiMV/0U1zWzT2dHo7j
l/xyzpdctwR/yBjXMfkwhvVBi6Fbuc5s1nhwqQi/KqnVXouRk1K4NrWMj8zL8VTsWuZoXsY3achpVuIqDNnstlJWci5e92wJ8QMH
I6orbCWxS5l/LE/0yZ4Qn5jL03+eVbv7q9vCnECch+Dot8diqoDn3d3j48mCMvJ+b7xIAb+DZSzeTEq9O5uF7WiINYjnGMpnVvlZ
Yq3bZabv4ln/dnoVLyXL9KfjUdWAHNfoN9NJBP9ZjK3eAd/E/beHXZyCT7sQO7OQh+gggvmLrx3H8+7pdtKRRFGNYVxpyH+7z8Zi
Kx7I6ffQfRDPx63IB8HVIpCI7UjsSZfZkLPoQORpwX2bgE3Wek300GjGgCFwNcOv7mxzMh5t2EuZKz4s8jUt53rRa8JmpflSReZH
M7qBNTbaEYtg1IybiF34Ma4HBxLK9xEYpY/wVyUxF8oVW7irw8MLGGcEgvsoJ6UwAPG9Zq+ZVuE1kijSOPxsNQxzKF1WEsvT0IHM
JV2uxKGP7MuBx7kR/7N4fx6fl5HDGfb0Wejj9emM8uIeYq8TsSLylWAvZcT/RcTyS5t9/If+JfX9Df7doktjvhJLMB/J819c6+N5
hr7tFupbLNChaIm/tMZLfbNxVeWzUAl6ehLxTjCc6C5RrvhvCj7rwBirnSYjdhYgV4mBn4O9/bwvpr64pZZl7n3zS0ri/1qnnY/j
wkymiHxX4QESN1cHnXxgJqoZuAdjPj9g49+NpZX4bTtivFNw2nK8Ftmal/Gl5Mwp2PkKj4neWMwr0Wkc4/hii5OjcMIw5GVH7GXD
l8jAfxIbilTBRDBbI35ml/GfhlhfwssG24daDHzx+EhCiR+FYHsOyWN4xhJ8R3C/YM4vtLm5DNv4DXKUxCcjDv0DJyIGYDyfBq6d
xnciiMsS4yQP+RA7G2DUx6IFipY1NuusViIWJzAOiV0VG19mO8vcyQIZJmFp9+1q4vFIhvbMpNWWFhe9MZKi1XUBboKsgohRcGp6
eGBJhZFvgmYjadDgUoH+ck71bpGBHfpKAuiazEZqJydG3YbxHIHwru0M8pvQ/9HBRW0bFNBYhYwhPARy1kySX2AzYuPif5DHWLRI
i8Dsq1yagUsyEsdhB1ngzh7YeBnfjWIOo4hDHnz/K91+fnkmS95C0Rir2Ow88EBvLKsuq7UauPmD+aKB/+R6i6rEUsHKtuX4J34x
hzmtRv56P1pQYjM31Npga8qIEwF86fuDKfWVDjcvYRzzeIZgWPnnN0ssgd2Jn2FOFjiC4PGkkStNdDynaGuVg16DH1ziZnpyNKGc
y+RQbCcNef3buiCnoQc3ZPbjviUltpGQOI/XDQ1O/t1wUvkhm/Ky736t0819yPvCNaK4RnzYuKNZ5kiYq4m9sLsT6ZJaknwk+Kpc
waqVuGeiMcjoq+Cb5oCT8rkCHc8XVacXMQ128njfogpiLGbcNYLrGnBPLVeETjUjzr0Fh3XDAYu3d+zOwNCPL+Yoj3HUOSqfLyJG
zcIR0hYzXdQe4JPJImVnYmolHp7EnAOwF5mM+E1eciV+/nYyo25q9/AwcFwNYj7US0nE/FOI5x7BmBj3Eua8tBxPL+v0cUoz0dHR
qKqHrTS77FyCPwhmlbyTgz2u92vqFPzh2dEsdSOXhEwVXiPSEh1kpWagRJcMeyor8c+xlE5fb3XyA0NpJX7yVfCRqbKicdiCC9e6
oF9bpQBhyNUEJ4pItMb91iNP/OxkXIk9CZ74RKuX53Uz1SGnvruQo20OnR6F/4sOhCvKPIQfCHMqCV9WlZiRxif/tiHM/44cKNf8
6xofzyTy9LtTCfggpMWVvCOc5J87XLwAOY1BbnAzqgc4GowXqMNrZWBxVTQ4HHSvVWJNja3CTSQfWeHfX90c5gHg8C6PjQ8As3G2
SK+OJ1UrdGmCzpssbMSfguhK8D/iTmfAThurbdR7Wf3uTK5k1AQEq4lfWZY56AT8boCsVLaayaGXqdtURlwFzoF9zcBmhGtkMC4P
ksdpVRb64XBGCd+8C/IWbpmCYCTeCC6ICkYRWUFmbjzvnam8gdnW+S3Ui3zk9FnB2XSqLpk5BzuU8ZxKFGhnjUmN4WZ/GcnSJo/J
eD+K54ruJU8IfjNyT1lXgjEv9FvZKvGcK745UKr4XBACd+ALS4jLGnynChzvz8BvEvvuBmYfwTOqca+0cHqdDc5Py7Urk99NGWWi
Fp+dn+6fVTUQTo25giGEW0hM8oA7Sx794cmYkrxSEFtAIA3AxwB56S7kvweAuTXwhjthm0+Pp5XIuQA9pnEj4WPCNSWWDMAONgRM
5LaY+ZmxjDIvV3GEFwrOlPtd2uLh/x0E39hZy3+fSamBCHExl1dfXu/nx/EcZzZPpVKFc0QQf+XencjbWxC7n5zIqjuNGg3TkV3h
3dpy/U8wqHDi/HJ9STDMSwl8BnkFlE7dVp26YJu8XFuQOsvPoXOnpRLrJP99CZhqGsnz8emcqkKMED4pPOyuLh8/jPcAp+kWcMvj
s2kaihRIh68IftqHpHhmjYUkJ662WLgb+Poo/HihWFLNiPvHwAE2wP/n8Lmopkhk8HjR1WRBV8ILLwxYWXzrP06l1OXNsEFcWItx
C06wQT9/nc2peowpjnvcCd49jtxmXq53QV2wmWXOZuAgyEKv5OpNLUHKIE6ZzWZ+fmDeiO1evKyS+zF3Fr0hbxicHYKD6ozazn+e
rOQJqakJppY62ydWhlhw2Ew0TX68/5vxrJK53LXKx4MFNnL8EvQvHE1yhxii0yiiImaUygZ2/CzsddZkokeh/yu6fcjBFn5xKAUe
XqIqPLvHIs8D98OchgB2w3CSVq+VFuHP0VSBipi/zCEM23xjZ2i3YOkgBj+BayX+xIVvGLyXaXuLjzfVuuhFYAd3CehxmccWlrmI
cK8g7tUEuT48kVEBm/B1jRYNvAJ/w8U1+CwM/pjB2BeQR6pDdpJaEMP4hYNlMTfx2SA4xnQByTavuAbzDiN/TaYLaitizouTOWq1
VOJtfrlGKjbanysbsfq8oI2l/iH47xhIiYPl2SWqx7z3AAeKDi6qtfP+hSKtQvBeBTw8h/w2jXECbxvcpFLbFN1WMGHawIKKbl4d
pjibJOfwO2MRA9NJPJW6iuDVf91Qyw8en1e1ALCSc62CPsBxfRhgC2Lw/w4hY0odFO+vbQlwfyRHQOpUJXEEdrIC/E8wkfBH0bnY
lBtYfgT5YhRKbAPmMkktLFsw+KVwbDGRfuD6FOyuBbnpCnCLKRClkM9Gzx+dVxrGdVWTlf44klE7qu18ZDZX4SFS74DcJJa4IK/v
rPPtlgQVhC20Ams2YjwCbaR0okPXb0ZKpJst1AZ51cO+zJiD+JrkPKk1uEyVOrlwEnm5cc/fj2eU1GM6PJVXLwL0dvjmE4g7Wxrd
lMJ1IQigqcpJz4+kOOww02kdbjIjR3+ImLAFRtyLfF+LMT4+GFfnhs00ihwh9cXCcoz0Qk/twBgfLBWUcEPxs1E4kmC7GPKL8JJj
qZLBMWrtZj4CsFdvIYN3Q2wGj5O8tQb5R/C++LnwNzPwXghkKQYH6MPrqp56TsZSKoH4fzKWpatrrMjz4L0SV6GrJdi0gd9KlZqv
1EodsEGPYHnJV7DjAnTkBcYIem1GPW3bGtjL26NqV52N8sAiHvhkd8BGaYx7Et+fxvhq4C9J5PG+pTxirhlZWGJMCTlZp4agndow
7teA8f3IzWPw21X1Lpb5xLJ5NRSpcCnhFXbosAt6FV0dBt4XnnLvai/nWBm17ad21exeC/sSzCmBVXJFBOMVzin6FA5XRKwJQ68Z
cAiNKuscDoxb8mB4Ga9KLU5i7wODafW1LjfP5Su1yjrE7geQI+o8VmrEoHrA+0eSeerG+3+LYy744gfQufC1kNti1IXXwB9CCMbV
yJX3n0iqdfg7Abk0Q6ZidxKXhSOYTKwuC9v5fxHvP4989iH8flu9m1+ZTqmZVF5tDtl5VcjDVuThPCZzOKkbGOq9maRqx7PObw8Y
2LUafOj7h+eV1HSFF0q8tdvMRl1Cct8IlH1mSxWnc2lVRJxIYIwK+GExljN42yUdIS5Bzx4NPCcP/IXnTcB2jsKo6oNOciGeODCX
zdBxFe77IbB2VVs1W/QivXZ8Voksq+FbIss+5E5VLtMI4uQF7S7yApC9PZ1Wsm4gWHUWcm2vslNO8lG6QGnEzvWI0cJfFtI52Dvs
FPePYpytwIaMey0gWAiek+Qmur20ycXCX5+ZSKsfbA7ubpW4Za3UsxtslTqAPE/q80Owt0vX1vCrp5ZUdbn4j3WoFuQUibUZ4aGC
TSQm4X3QL/op8t4t9Xb+HeKA5NXL8Ty4MM1CbFWIx6+OpagEufsdFsQ6vA8cuzFsZTew+9P4zpY6N9utiK8LeQNjtyOpvjeRpWpr
ZaEsD9u9oN5KvxrOqgTGJzXRy8CnD8Oxz2xy0mOn4kpHTrxzdYjnxJ+kXu+0UD8I/upASMVlPSc5T9ls1sC1dsRPCXiy1sWQZ0ed
1+A1DuTpRweB2WDfX9zZwi+eiKiY1DdkjcCp0cHJLGTp4/l4jqYRe3PFCna8pDXAJfhCGn/PLKaAc/Lg6PAVfEfq9U7hqtDJFRsb
WdNL9GfE63QGPgE9ROHzefjZLMbTDLx2WsjGfwF3FGwm+enqVg+/Hiuo88M2fm8mq67bUM2vTafpMoCOZ4BnGyDDYSRX4f0L0F8J
GmtB3FmArSwK30kX6bx6O51AjBgDR38Q+pd5Sx4XmwhAjwE8DFTJwNizmO/+lKJ14GdVsFfhHXBdWok8IVjnv+B75v9rnRfKoBL0
IXU54Td+4K9Ptvn45wNxJetgsm630mumKuTFGOKWA3FhCrbaixjwzfVetoArnJrOkQ849TcHonRTk4NfWiyoHV4LgxPTNOKt4I9G
j6ZeGMvSGYiDZXDU4WSBzmj2IOcKGbNyEnN/Lwr/hb+NpXV13aoe9dChAZUvJDAeB6cSWQoiBgiP/SHstbvaTlbopg726bJbDHw3
kWZaV+eC7Vjpv96eVnapkyE/CNb3QAhLqTyd1R7k94diBt6PIa6tqwnyaCRL5UKObm4L8OFUkaYg+wheN3VVcwpzsMPmcnj/Z73z
MDILfXVdNf/u2JzaXO+lo2MR+CuuBY+uhcxfnoVdYExS383gtQac7YWZnNoBEvthvKwmMM+zqyy8ZzajquAfM9Cp2IBwq7IZeRP6
roJO1zU4qAz8dziap9lkmb7YE2SpXf2fjYHdUtcV/Ca1GdGr1K4kXorux/GdQUT3RmBKO2JYtCj1kgqXF1zt06SehL8l/iPICBf4
2XBaSS4SoyjCnzQ4uQfxzQI7k/wxjft2wtZ31VrpqakCBaCHS1a4+eRMnvbDh69ocwL3E70wkECeV0bN/LSwheIAZCfw2oH4ty5k
BoYuGjXP3lgBvFIj4TMp+M+tnT5+F/l+RbWDtJoO1QHSOzRyil6Yi6kcnt+IeW5tctCqKivd/35E3bQmwFboVeRbhVhgRa7+zYeL
alNTiI/NZKmt2k9uE1MIthnyu8iJOdkx1+/uGVY65vTlnc0cg85yxSJ9CH0tJHJ0IfLxwbE4jWBsn1oR5P2JIjBMnu5YV8svwb7h
nmSCqdYgjm4CJnpg77Biq02dX6Wx8MYJ6G0G9mRGDCkqzcAYYvf/dkY1/+BoVAnGvLI5SAfnM+Sy6bwJGDmFnPPn4YSxBvmVnoDB
Jx+dyKnTEBuymBvSn7GmetVKHzg20zPHl9SfzgzvHkpWCmGNwhNgB4KDJM5LLfg45L0I1t2IOM3FkoEJ2nCd1HyNdXeu8MAInnUK
zz8TxiHYU+orvx0FN8R1JqcDMmPqdoGXYD5pTOTyGhu/D2xbFXJSDXzixaWcCgFYHVks0Fl1dq5HzBoH/9cyRaOee36DnbLIiUcB
/raGbfTUdEZlhc9g6F/v8fPPwH/O85r4MOby8a4Av5mz04HJJbUaQSyMGPR2PK/Ob3fSmjoH/fBQzCASt6wNcB2S/UPHEkpqr7K+
0OCzGhioBnbwQcyCPOXV79zWRQ++06+U00kmi5WSwGG7r9jG//7Eq+pLZ6/in7x2UAFig/eQgcukH2Mwlqcp5IU71gf4naEEHZrO
0nkrwhyoDvMQfN8HLnVofN5YP1rpsRh5bky51A5PiZcSKSpD1g8D+0pMvmtbPUsusUtOwc0PTWXo3BYv/2jfgnZ+k4eVVWfBoUnY
i511o5bYAxk9P5JUXquVCoUCfWFdCDov0bxmpleH42oVckASseA/t1ftvrWlUhN9EfmjDX4p+UL4UgzKHYFOP9FTzX86PKOEx9dC
916NK/0By7ngoz4ewZhSE5L6ndi15Ac7/OOlmKYatDK4aZkmhVfivuc1uvh14A837PhjtTZ6CUBzC3yyd75Ac7jJRc1OYEwTPTeY
oE7EpIvr7PSD3riymY0Cm9FTcecKL4sN/nwso66qsfJ0urLe6XBYwemIbqy3AXuReiVRVLu6vPRb+M2KgIXG4JMWxAsH5Cn6krX+
drw/AZ7SAKy8kGOjryfmqif7tf+pjUSzpmwmg9yZpngsQfNz07Rl+y5es6qHY28/xUf/+mM92FqnFbIZPivkKjvyCQppebIgNj18
dEpVOyprNqkscb3Hw1LzlxzgQkxsQGw/Ek2p0WRO3bNjhfbLQ+P6+d1+msVcfJDXULRg8HYXfETwv/DIVK4Iv4OfWi2IqcRXrnBy
72KeTs5nKQJ/+fgKHx8H5jgdNjCR1dTrg/NUBRtbFbRRGLp7CzLejHg6inn/9IKG3Rc1uPkdxK1t1U76+0hMCZ83L/u/1COieFad
pcJNa2zL62OmSh+D1C9lzU14mXCrW7t8LLWD2qBNfYDY2WlTXHIF1OGJCDBEmT+czwJDlVQQAVAw6THwukY87HTIf19WN2rbGWXi
7c0efhs5zYW5+pFjdlRb6Ce9CeVE7hW93QR8OYNY8Of5nPp0s4OPAj/YwCOzmoXOQm6QtYg3Ennt9BYXPQ2MEgTEq4EMBKcEkR9r
4fcLWTbqU8fm8iTrlFJ36YFcbA47OK+VzB2b6Dfp9aa6NaeZ4vEY5YHthffLT7GHTCZNq1b2cOaJr5Wu+94TJjXfT398/nUqz/bx
rjqlzy3G9ePjM8pSztP1a4J8cCpNXSEn+zULvzcdUx1hO3VBR6+PxFUD/G7vWNnU5FXl7e1uWgJeeOVUTCGd0zfOruf/2jOl1gIX
JyAPqamL7GqcdrIBqVtsZSpDl/PIGROIO2vBew7gWRp094XT22kuusgtwAZOjPv+YzFlBWdsdgnXBRe5qfveIGT6zkIO75np4ERC
nV7jMPxXlz4hxJ2X58Vei0bcWwme5lpe+4gb/RzID7Jmgrfu3hDm/zmZVOd2etWJxZzRR3jVCj+/MJyla3oa9Z+9eljd1uKgB/sS
qgMAIgTsI/46D5stwkF6AlbSkH/GgAHWA9++HC2pO9qcPDqToZciRWXB3AWjmayiqzLdjfj95GRWBdjopKMTRavqtBTpshUeOl5i
tZjJKxt8RHKOB8l2Bew7i9gTwXdjiJfCG9ZXATsi9vhtIr8S+cATPG4HiYxCa8+gB8dqtO6LbjJHI4uUy+eN3oVcNk+J6CKlEzFa
293F+We+XcqfdZdZsENE91Bmsp+qTj7Ol/TUlf73nWHVaU7xJ3pCPIh4+85okq7p8vDvj0SM9Zka+H+1z0GdiEOPHkmbLl/hKgsW
DEMX1cDGx+ayRi36X8+s4ZPg74vQcQ6ymgKe2OZ3qclUkTe0WPk3R5bUHafV8Hg0R5N4JeGrkntTBTtNLMXYYbex5OnTAdYehz9c
2oa8Af28c9PKe0PwxUbI/n3wGReetSrsoD8cW1DN4LjCtS9dU8+OfJa++96E6gCHqXZUYlHZqJGSsVYzC7m2VrnospV+9WhfVLVg
Xk7E2EXYx4mlEt29uYrtiIIvnkpwj5ZXz0pukuUup43WezV6fjZHbRhvvddi9HicLBAtSq0ec/1kyMxF2OhjAwljPVxytRRsGTg9
SyYW3KYcYe0SX4aP5/NqAbqXNZQ1oQpuDph1o35eNpnpLwMpdcs6H4u9Sf3OA7+YQj7ornEaPTZ/7I2pb+5q4v/ei7i9Yi1xuIvX
3P5da3RpEfgqTdlcAX6fo8TcKC3Oz9CZa1ew/tJ/lxbO/aa5xu9FTAHujs9Sw6Ef8aaWUOmNkYjKToyyxOVrEQOykFvfXIZmECRb
wO/ssOXuKid9iDh2TVe9emVwljurzRTwOkhqNILnJ2A3sqYnfXEx4Fvh1DdtrOLe3qhpGvZg86my1OukrS2D+392U5gXwa2kt8Sk
eSiSitLLIxm6ZXOd/sO3poAtWDUFLByA/z1ydde9YoebkF8diAeHZgvUFXTSrw9OK+nDZRjfZ7c2cxG2/9iRKSVrXDngNIn3d672
83i6ZMT/mMmkDmLyrcBPHQEbNXmBL3K6sXKxH7lF1veWwHEn4gW6rtuvv9YfEb4EfVqoBtggazLRlXVW/vNwSkldII0xnQ0/aYbO
Hv5g3ljz2Y7YUwWu8NpsTt2G3P/0YpmuBaZ6dqysDczOq6Yq6XcoK+HNjXheZ8hu1Kl/cjCqvrU9xPOI9yHY7vc/WFLi71/cFOT/
9+15dftaL/+uP6U+DYz0aO+SUpCDcICWnq30sWtu0u986rD9ti9/g+OJJKXTGUolU1RIxWi8/yCdv3kle974n9KRLf9irqurQzw0
UykRoao3d/M5q+pKT0JmNYlxHo7kaB64767TwvzmOH4HF5Aa7NpGD706mlZndAap3elWkXyWnxlaUl7IQHKdAp5bBA7+7JmNshYI
DJGnRTjd9GKaqtO6dnIhQxs3hMtSG4a7UTGXJ1nXiMEujD5rMDOwOei+lk9iDIj1/PeBNH18c63+3JFZ9YsrVtwr9WbhbeuqXRQS
zHJwxuhDFDycg91dva6Bbfk0Pd47q7KlypqEcDLhCF9YG+TnZvPqY2uCat9kWknsaIINCNYSXJXH9avDbu4GL0hkc7AxEx1fzFCn
z8rvDsb4pq4wPfDemJKFoRIw0eWNbvbJmiFi0pDwfNzjueEEIZ0avSuX1tnoF8MZtarKydVeO7+zxGpniNRgtqgiZV11IpZ0+01G
r4HE0J8fjquvnxbi7+2LqG/trOWHDi4oE2xNeqEkhml47pc2evmh3pSSxoca2I3NbqWSGdixcTWdefbF+uGWi202YP8cZCvVc+nx
iC7FKXZiL126tY3ff+TBsvnCfzG11IQppvmokMmS/2/38Nv9c+Utq+oo2XeYBS+nIbNorkSrQg7G0GhdjZ1+fzKjdnYFqafOSfMw
vSf6ZmlDh4908IwOYIMiGPPoQhY2kKeZWJY+tb2Fk7jHCHifby6hHZtK0KzHrmvlYmWtEhz95tNq+dQ8OCaDc0Y08tjE78AnU0Vj
7a7e4+SLN9XoLxyO0M8+vuZe0f3pTS6aWIiroUWgLzw7A/mFJBcCHkeBRQSvCY6V2uYCeMYwctEVwJkngTur3VY1Es2rrQ0eegyx
X/oKump9VBN0GT02YZuFH/twCgG4ZNS0795azQOwxbcnksghJr6l0azPAgi0ADP/14mU+lSLk8W+WhtcZMHY9gzGyQvuYsN9N8K2
5oSrIF+43C5K5IvK49bUVKqgzmx0GPUFKT2shOwW4C+tiAXfey+ipMf7ntOD/MvDUeWCbUudQLirzW6jDHwnKLkb8dUPbGiF/gvK
Qnl7iAI1HXpTwE85m4fcdjteDuoLrtGiZau22L9H1VhzVBg7Xt70uftNh97do+paV1B1OEzaGw/wwZNT5XO2dFLm6D5eQPyPZEV2
BdrV6mYL5FgH4R7J21XvXFrZuUCfO72DHjkyQ+durqGiyUrNiKMjsRItxjK0AKw7H83Ar5FLL13BUscbfG9Y2z8SI601qF+2ykMn
F0tGPWtPX8RYuykVivTPW5o5oWdpbCFFp5YKBv69FDGzAEE9cmSJjn/r3HvfH1pQZ7d4APjT6r2xpEqUzfR52Nks+Pmv4Jvf3NXM
//H3IbV7Zw0/+M60+gxw3jhw5nRKepeYjs5l1bWrw/TSUEK1IneI/lfU+2ELESU9inUeO5/W5CZVkl6/Ep2aTdKlkMGR6RTtGU/R
hrCFHcrKe07O0q091TSCeQ6CO3eGHLSIeZhkLW8xB+6t0SrgirdSGn1+aws/1zel6aaSNG/Rrjv/SUu89GsOOkxGzvpDX1zduNrH
0s8ouq8FvhdOJ3XbFPDzLPDTXVtCLLFesHYIRHEmVaYn+pdUNXKMZrNS3BKgVXf8QL3yxh7zx2+8kRPJNB358DAtLizShq3b2etx
87rGoL73X27Si4JJQfCcwJSrr71ZG3ztUbV9RVgfXMqozvQITyHvzUD38vNTq7ycQC6s9dho0F6jTiV05bWU6NwqB/3pxBJ95rxG
uv/ZQeX1OA28ee3p9RzNKRqdSxn4QzBDDXyxLV1Qb59coAsvX6EfGE0Z9alaPzgffIvhawox5/33Jk1cA6ZZLNH166pYYtizxxN0
WquHnTYbR39w2b3vD8yrmWhSaeWC4jNvU6fAyOwuL3VuuZTeeu4PqqPWzc1vf6+YQP6TfsUU4uY9Z1SxxFhZ93miP6lGEyW1tt5H
dcj7XuSt505FVXtT2Ojxrnfb+P3hRWUH95Qa6gz0e0FHgA+MLlGb22LIIuywcbWW150Ol5I1xH2TSzSNOCe1T6kPdcIvv3Mwou5Z
F+AMYnYEvGjfUkabyih152cu0uxnfcZk/uUdRfwzeiT+50BECe5vAa4FfDL2AUgvmnl5r41QBsknwmMlJvoR38Q/BTf6YEOy0pW0
+mms60qTxeU2haqqjPjvcLlpbmaOPnX7F7lULtMrTz1GV5z4bfHvHVeau6ustLgYoRUbtvH40z/kVCRank3l1HV1OZ5MVtbDJxGH
r+pwcQp+8OxgWl28o5vGs0r1tNdQVTxCj/Yv0A3nNtP9fzmhJDZJr8Pdl3RyWjfR4EyaosmcMb5DfTPqzh6/KkRz/ODJKJ23uUWX
OuprvXNKx7g+v6uNoSx64tkTJktbsCyTnAIvKCMfdwbdiL8p6YHnX31my25VLqqLOjzExax6qfYGbbQcNpPRF6FRfWMzDR95i/yH
/1i8fbOfB+GHc0YewVxiOWNd7oKuKuDXvFrfGADHthrr2E8cX1Cbu2opDHtohP/vH40oyeteJzA5bHgAtjy7lIaNllgrSz+Cif3m
ksQVo4/HZWb4v8VYr9pQbTf6UoSfDQGrCw76WJdf6uPqx2MebWVXg9Zz5We0p//tztLNPT5jR8evD0fU3Rt8/P0DcSW9tVJfw1DJ
Kn3isg4OOUAVBi+Q3gypA/zz1ir+8f4FJdeYpM4fCJLtsjtUsHGFZWpikizCJYGDhfdcf9OneXEhQi89+Ti1f/D7Yv0d/4/59Zdf
Ul/5/A384MN/U+2R95kzydLaZh898fIB+twaWRMlOrqk001rfHwCOb077KIHD8XVZbCBOp+TfvJSv1pV5+Wz1jbRbLJIsWJCHZ2K
K+kzkX1Hd16ymvccX6Al2EAukVTJubjW5TWzJ+SkQ2OZcshmpn58b0WtC3K2kBnjjRydNK3Z3lJmzUSv9M4bi3cb6gPsQBzMFpj7
vnfJ7ngyrYrptMpms8p+9q3qQMRuziQT9NlPXs8hG7DG5Cwd+9XXS37ElumFBBWRV0Rmgmcv6/Rya8BLr46k1MpaL/ibHfrX6U9H
59UZq2qRBwL00N/76arNzdQCjvuTN4ZVEfq+BJhyNg6chDzU5DFTg1Xjxw6M0SUtAXVsIcPxVBp4t2DUGcN2zdgfllrumZaei5WI
lcPw/8b1p6twyK71aY2a/uajpU+u9PAbw8Dp4PeRkq6kT1BqhtJrJfVKwaxl5BThkBAVMLNm9MrYgPeFK3oRa6Qu4JB9OPB5965P
02TObG1pb8X3yuRyuejdd94Ftpb6iE4tTQ3ML/y8uOnr95tffPZFJdzQHW6g8PQ+cOZEacfKaoofP8aFQqV2Ppkh6gdmvwJyy+lu
XkAeXQfe/Pu+BbV9dStl3FX0bjGsra72cGTkHbUYjytVKtLXrlrDfRMJ6p+IGTWQhcW0uqzRqYbn02SC39cnCsWXRuLamioXx6R/
1yL9Y4oGJhPm8aBX//pFLVw2O+mvH4zT+pCPXx2aVTef1aH/9LbTv4W4psq5rLp7ewiYx0eJlnPUicExo99E1sSlZ+T0cJx9srY4
MkUz8TywfAl4NE+3bqriyUiZ9o6l1MZGYD63nUS/Lw7F1TkbWkhqC3948yTdemYrPbR3WIXAa6VwOA0s+5mdnfzQayehC6lHWbh3
fJH8pCvpJbtzo1//5ZGItEnSN8+q4++8Oak+hXz+0mAS/FM36r+rQla15O9QmzoCdNLaYJp9+cnyx1ZA/yfjho9fuT5Ez5yKKwdy
jr68z0cwstGzLTJEPJE4LxxL+mmklumHXUhfn6yIVFXX0HCgS/3TnTeaFrOs/vTYc9p111zEwmmOHx80arENtWF++yc/KN7z0A/N
jz32vEpJkVezk3NxgFcFTKVtK0L0nYdeMWrMUpf+0lkt/Pi+YWMPRmdDHa//4v3myMnDtHcqp2LJDJ6r0aXXXE/v7NlLvoUPdVv0
GOkFxG3NQuOLWbpolZ/N4Gh1XjcdPTKp5ZCL/WE7pdJU7Kj20lNHZ7XNdXZtW6OHH35rgltgCNxeqx8dXUBMsNEnzmzjgVMx7p9L
0JomP//yjrPvu3xDNfUfG1AjS1nVefkXtGRBaQuRKC3NTlE+k6HPnNHOvYf26geGZvk28NdoGTwbMXgSiXUUwP2CzioejhXVlqYA
BRxmw16ePbmkLj+tjX6zZ0Dd2O2lyFLUfCqSl/U1+DWwToeff3yioNd7HSzxdld7kAdnYpSZmVcie5PFwpu7G2hmYojeGMsa/QXT
sLsOvxWcI6Ou6/Yy8oFasNepbd0dZF2/yvyn7/+oJGvkZ3pNRrP90Twr4bCCQcX3pSdH4oAf+VPWh4vivwEn5lI09iUuAFObYAsW
i7myLzRQQz3nXaQSxJaO1jo+NjCp3j9ySt1988UciSZoKZ6huiofm976e0E7Y4flL68eUpJXFHSlotO8Omgu7QG2smWTbAN3qKoJ
Ab8XKJCa5azmpBt3nc4DwdVmRzpGelWTmluM0b4Pjxk4vExmPr82WX61d0w54B9JfO8TwIHd8LF9x2fpbfiBJVvUrlkR4MdGYypo
Nhd3rG2m0cWYSdPLWgQczReNU9DrobeTec1uM5XD1QGWnlyuW2+aAaA8s81bvP+2Xd/+xnVr6ad/3qOu7HDQU/26aVd3DTCz4hc+
nFBfu7iTP1zIaP2Dk6VMMc/CIe8+r5kFx4yDx4/OZWhDXYCLbFbb2kP0/VcH1O6Luxl2qAZgT3eeu4JN0UX64RtDVsm2VS4rN4PD
HQKWqW5rRn6sYh3x7eDQAoWRA3O2Ks2VGDVddf315ff27lftuVOlvSNJqvHaDKx2ZDpJF60M0AunkuqaVjv3mVtVZ8hDLwyMmXwL
o+W5dJmub3FxFlxjGHRHem+kn132EEn9P56TtRTp1a3UsJ/sT6g7NoV4HvZwfD5r8EK3w2LsPfeGa6hQtLFK5U3nrm+j8DkXUrb5
HPDhIkV1C/mAD+b3P0/ud39bHm7eaLYVkyoDjKghN/Qe6xNOXdo3HFHObJyDfjd53E5aAg8M5qKct/poSvfT1d6SNof4+2bGpBxK
8RVr/PThRFSdmMvwrWfW6385NqmkPiOYdRGc6NM723h+PgZfdvHAeFJJf0VW6SqZKpcu3NpGrx+fNCHUaAlgP7WUVJevrOEX5pJa
GuMCHuDzemr1p946pV169nY6WfKXf/BPl357lQd6cWTV/qGI6va61bZqu5IcpWMeg34n7ajyaz5OF3+P3CH90V+/ajVPQfdj4JMj
40u0ph46VGa1qS1E9z/Xq3ZfuoqfOjyphiIZ9eltrfzmOyf1DfVWm9Ran+iL0uY6F50J/P9ywlM+e10LP/92v4EHL1jXTCNTaWVR
Ge3jOzaWf/3im2o6EucGl41Xdri1rg2b1cuvH9aRrGhzk5/q9Ay/lqlX54Fb/urNw2qzJwsWrRl4PpsvwtbMRm+S9F2mjbV9C0n/
jhP6Dzs0Yy1H+tKklh4B1xhcyi/vq1EUxXVfuHw7axY/u+BTvzgwrC657iq2c14NjExSuL6aCksLND4+QUibZfPp55jcVlI/fHKP
uvvaM3l6ZJBeeq+/vKunjlqsBf7xnnHlgl0lYH9NliKnTR6aKnpofcCindnpUceRtOcSBfaoLJ+cSWh2j4cv2xTkDwYn1NRSjmpc
yujJ2NEZ5L8cnFV3X7lBN+Vs9F9/3U9XrXSCf6nyQfBwrVTQLugKaDrikBbLqhkYwxHE+q+dXU+vD8bVQlbXraWyypTMtHr7maUH
bz7tPo+JFWeT6sYzGujHb02oe67qMbDXCLD+AmxO9gXMLGUpKvtNdtUz2ew0hwQ2kyjR6HSaVtSF2WpzqDXA///x7GEl682rwAXH
ltIGlu/223RHLm6VGtJzJ2N0VrOb1jV4uddcWwYvpHSmQOeuaeQ9g0vq65v96q1TC8aakt9h5aBK6Qcmk9QStNFq5JeX+xdUQ9BN
p9W76f0Tc1yFsaxf2UYDUzMqszAFm630csv2FOF0wkVl3dLYe434kWeT0bf9iw/m1e6zaliTfd7w+QHIeBTcwmE1Uyxb2ae8dcsm
/lv/Iq30WE1R3LOpvkGPx5fU5EKU7tm5gvrGZqVej0yhlzvX92jVfgeoVA5+mqWp2Xm6pMtf+mA8pi7t8gJ7AYsXiJYSOXr9/UG6
5fQ2fm6oSMVcltIYdEdtyLDP3lOD6vYLTuO3IZesllLz8YSSel/AZSFZO7huUzW/N5Km8zY08X//9oCp1mfhUeCGy9prygtweW9s
SbNZNdXot1IV+EXJ5eKn++bUwHxGfWp9gJBC6YW+iGr02ej6jTXlZ7607b4N1RZVrQn/LaqAz04H5rIUYwstJDK0mCyQ5ICTMxnq
nYgb/Y5nrfTROHL51BLyJmTnwDO2dNarroYgfe+p/cgdRJuRC0YWUmpDg4e0fFZ///Cg9aYt9TwGX9OLJYqVTVyqbdV7p+PG/onN
HbXc2tlKv/7Dc5r0qkhdxuny6J7cHE8ky3RFV5DfmUyrRJHVuho313kttNKv+E97h5T0UffU20nsvy5Q4YpSo5UY7wd+lTUq2fMj
fTSS/+Fm1ACefwp4ajPsSHo3jyGPTSWgf5v04OnGPVra2rln3QZ+e2TSFI+n6LTVneWRU2O0sc5PTyMub1i3ipIqpzYCA/xtXy/V
OYm2t7jokfdGjb4NwajXbwjzDHhysDpMWilHQxNLVIsIc2ImQo3AHuvagrR3Jq92rq6mX745rm7YVMODqZIy263UAR4XQJyStcj/
eWFAqDL90846/tP7c0YP2g2NXuqbi6p8oaD2TWfVLac18nMncX/k+c0tAdbjMfXarK7vDBS0LK7xuGzqd4cWlJyNIHiKTeby9AMX
3ldnZ/XjZ07RJ3c2qv89tKQ+saOFpcdVfGBmKUNSn/n46S38/olFciMPA8Lh/Rz4f5FKiGclzcrn9jSr7uYa+v7T76v7rt3Kzx84
pUYWEmoD4nTIwvpf3x8xfePcFj40EdNePD6r1Xts3LR2fXkG/hA5cdR8+obu4vsTabpmdS1HYkk6AZ58hqvIR8dn6Xgsh7Fb1O07
Vuiv9k1SMlfmNp+ZV9U46CevD5tkX0sIcVx6CzY1ugyuCFpM08mSUf+VnmGpQ0VLGvktbOQ1h/A9zGs97HMkWqBZ4JpBzEn2E0l+
v2dnAxdYI5PLY+xxGkxbDI5YkPMeykUai6To/BU+moBDTURzNAYbzRk9OibqqHYbPTGyhkTA7kPIpeOJMlUhHkXhq4V0mr6w3se/
ORZXtSEXndMVoFeAl81WO9UA33bXuZXgjwbcR+qlRiOd2WrUqyfhd+KHwvEPHp6ReK8uWRNUNYgPiJdGbe7NkTid3+blXx6YB3VU
uivsYa2YpyaX0oaBnZuciodTZW1Ta7B08t6zv/XX4wtKen4v6HAoDbzilVNRJXVEWQ+RPfqJdJ6u2dbCB8eSFAFv++y2Ov5gPGmc
zeG32mDNFrLYnaq5Nmz0TQM903snJ9SpWelxcNLhE5N8cbPFIvWC9qCNnzy2qF3UHdIPaXXlK7a0M3/4lunUfFoX/5Y6x9oqB4ds
itqQ91NWN788EqOV4MOn5uKURK64bU2IP5iMUk8APu52qLfHU2pNvYua7IoePpkw1ne6Q2byCZc3aUZfh+yTF77PwJoFZTb4XQk5
UrjhYrKC+eaSlb55qR9HcK3wRMEB9+2s4cPzBbLZrMYZFodmc7RrZS0/fXRGfW5bI08gbvg8DpK497v3JlRtwGXskxBeEwVHyOD5
d5zRzA/um1ABrUBXd7gYXAtjBN4eSqqzVgSkl19ZLRbqaA7wvpOL2ufOa+VH3p0wankFs4OcdotRCxZ80lnjZZaepXKBVnpZ8KF6
dSimzu/000MfzKmNNU4eR8y5YnWIxqbT+sHFrGqvdal9E0k+s80tfevGmvnVW1vKD3985X0XbWzn47NJOhtc9T9ePaWaAg6jvmO3
WmgxlTP2e0hNVXrQzmr18xCwmvRIXLq2jnvnM9C3pvZPpbXu5moKQA6yZ/yN3hE1G8+o7ho3jQxP0g3dTrNww3fHk1zIl1QsU5B+
BH1D0EH7R9Ksg6b2w3Fv3lzPByaSRq1UeqplX6n4QEeVFz5NRq1+ETLdVe/g/cCe1TaddOSKzjovvXAyorIg+OILAgJlfU/6kB2w
g3pwDlkH0IsFyiir0bcSBxaXuuDobNqIsbJgWjLOjiC6e3sdiz+fAiaUOk8/DKI56DTWEFrDXv5L74L6ytnN/Ne+JdrZ7KIG5M0H
3pmWIxdIXHYnOHEePtyCPFsL7B9LpGFvecrlkxRyAVfDfqu9drI7bPTMQFyd3uCg4RQRUj0FAg51AjxnTYuPbBr4mttr+Lb078n6
2Sjy1rqOGp4+Oq6GF6JqLWJYGaAVn6ueKicdmUoY+6fPhj2YIimdvU6q9tm0x/ojxv7OAABxZ8BGr45ly3+9dfN9waoqPpnQqLGx
Ab6QpxCA7PRiHBwYOdisY+wJslAJcpHCSIm2NPvo+HiEZH42l4NGF5LUVuWhjc1Vagi80u8EvxubVzed1UmP7e1TycUIwezMsrdq
YinDEYypxmdTl3UhN7htLLhreC6r90fzdOXqapY9Y9KLsZCv7NGVfjPZvwYXpCCwf4/fTCk2s1sXDJqlx0bTanNPPbdYdH3f8KJW
67WoWuQpWcvZiKQsnEXWdiQWWEg3zvVw2zRj72UVdNEPbCN7ML64NSybmyhdll6ggnF+UB8w8KHZLN28sZr3jCTUGSuq2Odx0sMf
zNG29ipOI1c0gmccRu4IuGzUNx1V161roEcOTKhP91TxIGJWFj5UX+sj2d+wmMrQsYUc3dJl431zOSV7jd6dzqgNyGUJPHddvYee
Hc+qGPjbGcgLTuRak+jf5yZLIY1xEbBuQuTFV3vzqm86oax+N4eqG+j4sT6TnC8haefWLWGaS4HTTOY4EHYjbLCWyRZ4M+TxRH+U
Pr+5Wv/bVFn/7pWrv+3y+DiJZ+9Yv5qPnejTnIFabmpZxeXokNoPO9zYGOaFReR+2EIGvCqWylI9AqX0grCOvAY7TuUKtLnWzccW
8uqSDZ3qwTf6tB1d1eSDviYGx4QDmewm5sNLRZWCkV/Z6uQnT6XUrmYnJ5Gj/C4HP3sios6E30iPi9hAPRzR47SRR9b+8wU6mla0
I6TRiyMJY1+L7M+5qcvDD/ctyXlgfGObk38/mKJzWjzqHYBt2W/ZFLKrwUhWSX3fhxhvhf4nkauvX+nH82J0w7oAdFKiRq/JeKYb
uErOKugFHvzbYMKoX65AztrSWsU5ZaL9iP3ndFWBh0Spvr6aF5CP5oH3e8BP4hOz6iC4uwPZxVhv0BVZEXtuXxUw9v/LuRPSV7i1
xcutjiK9gpi9pcFJf4UcWkJOPMdF4So3m912NTARoz3g43LWUFOth6pgJxL7kULpknV1/PLheU4Mz6hrW23ai4u6PjyXVLesD6rx
pZT6YDpHt6710Y8PxeiOzTWk8NwnwbuvWxemofkMz2R1vgA46w+H52n2pzfcVyxaOFE0G2cPmO0eUuAC+4HFGlwlOjERBa4pUI1b
Qx7LST+tYQMzkQTdsr2dfv3WIGxUo0/vWsPHI+DWSIJvHh5SDRadLlkVpIdf69X8VjNvD+qa4GzZMxSGTCUfP4JcXWKNneBmBYuN
N4WsNJep7KkLIYZIXXg0XjDivnGeFjH1wh+/Bkz908Nzagl2clYd7Ad2YNJLJLXQBpeZi8B3PrtJPQM5bGkJ6mdUKW0oVVYd0NGf
epeUxHC54eYaF2RRVJPAf59qsbOcfyFnWcl+oXHEC9nPJz2Xq2sR74cz9NmzOnk0S7CXIk1HMuRUlTNZZH9Vq8dEU+PzqgN4U/Z2
5nJFY/9sJ+zqYCKv1tQ6aVu9k584GudrN9TSLDDDc8fnqRP4KFLU1Q1b6uh3e0ZMXzi7Vf8lxnjH9iYegC4nkCfSJuCVkqIL1ncg
38yrxWicvC4nX762nudPDVoOpK2ly9Y28NDEvOqfiGh1FlbDeGaL16oG5tJ082l1PDCXUsWizhbkuVlylVyqTHmLVY3cf8W3FrNM
eZPDyPOydyGtmymby1FHfYj6JxfJVEqrdc1hPj4VA5+Ssx/AkVN5unhtE304MkeBEPJHwUNL0XnkGSd1I9a99c5+9ek2K712KqLq
vR7OJ6PaezMZJbVfv1XRbT0hPgXdesDRTsZLtBIx6tGTUQOHfgP4UnxQeuaknmuVniNzBVfK/rwTC2mjJ0AungU/jUjxHvFgZdBK
Z4FsnErr0GtJzRc1roYNHQLm/coZtfS9A4vSXkoXdnqM9X/JkZ/aGKb7984Yh7TcsMrLf+6Nqn8+PcyjwOtGP6jDwgeXmNuaa/gE
4rbZYgb/89CHYzHqwM1kH9Pfp9K0q9VDrnSGRiJxdSqWUWv8Nr6g3s0/OjKrrt5YBSxoocd6Y9QA3lON/PrOeMLAytJ7K3griFzz
wlBUu3VLNTvsLn5+LK7SyPdVyN3CXTqrveSuClIY312KpahvKq7G5uN0e4syv5l1lG06AIBF7KSkVsGm+kfntJUAWPNljR8/OEOd
EPSNq310KEk8zO5yp8/Oa4EVZr935bfiZWXUxSweh4pD4Bnkq27wi1MLWchb9siX4fdyFp0ODFoyfHwqmhX8R/FognoX8rQfOena
ra0cdDtpsH9QzceSamu1nX5xcF6taGvQR0antB3A6F145qHJmLGeKT2ib0+mjHWxOzaGeTBapGeGEurLm6v5gQ9m1WeA80fjReMM
IeGJNlXZS74y5OJXR6JK9tDV4W/hbp9d6eNFxIO90xmSnsjPd/vYg7jx6kyOEmwiqTm3An+akPt/cyKifXZLNX0Iva3zWmhfJIec
VDZ6ZwTDS99cNfKb9MtIr/BZ7UG94PbzG+MZ+vyGMB0aT9FcIk/rkPfHAIn6gF8ubHMRJ5ZUhlhtDJvpnaOLPJExcxr2XR/2c0+T
lwbAA8V+t7V46VcfTKvPnruSpodmjPPdbMD+b4HDX7qiUiv67cEpJbh1dZXLWL8EzzH2FtcDZ0r9RMleRcit7+igZVhzyXF/tPv8
ds5grj96Z0wD+KQGs67iyPs+E+vSR/5PZzTQr/uSXAQO+PyOVo7rFnrwmp777t7ZwceAb4XruQAeQHNoMQpMZLMYdRDZtyhcULjI
ymoXTeMzK3xPbHcBOOWp3nlVKJXVZSvD/PeT88ZZd9tb/FQNvPPo0Vm1dV2nbo/Mq9lMXglXkr1Asg5x/dpqY50mBK4+hhz8l76I
+syGWp6M5SmKQJwwziVhAxPLyu1ILG/sOboFdiFnGvz8wwUlvchxXPBJ6HtAeDiukXMVv7DGzz8/HlUXNbg4JvvC5CwehBHpGxF+
2FPloPdmUmoF7GJLrYMe+XBONWCe4gftDitv9puMPRdL+O6rkM3W5hAfBW7YCF4chH89gjh8TluYI7A5T2sLBJykboqp92aTal29
j58azPMtu1bzk3v6lQV+LnsI3fhZ47ZQG/xd+qqk/7XdTnT5eev4iTf71e3ILx8Mz9CrwEFfPLON/wh+6QFmUcYZWGycoTeNvBQE
vZE+dZPXp7zFDEsdW+KS9NcsAY8cBQa5a0czJ1hTe4+MaF6/G5zUVx5LFlT/IvRagEfJuRu495O3bb5vLJI1aiYKdqcXi0aPjhO6
v3lDHU+B70u/nJyJ+b3XBlUreIOsYci6uvAj+Sex4QunN/IDe0aVrDuXwYJu39GiIzaoWjd4xkyRTbGomkrmlPSGyBrSnSDvYt9y
TozU+2rhe08OpYxzdgbBjQXbhW0V7i41/FS+wn3l312IDyPIHe9PAo/Drw5MJen6djebSiXaMy+977qxF0X6La/q8Br9kgnwyays
ZwA/3LipgYuIA7+AD0pN5YpGB42k8TzINYbnHlrMqwByVAj4c5XLyrJZTM6r3J8o0VCO6PNndXOkxMYZGTOINR6WPRAliiQypExy
dnHZWEuWPaT15bzqWtnENUE3/fWdASU9WlKflvNgr9zQRG8dG9HOXV3H8VSZc7BLPZUAZo8rt8MO/F/Nv3l3RF29cwW9eGBY3bGl
SX99Iqnycl6r3Q5MnKcdLX7+/QcTSuoNHXamte0hdRTYMUYW1QLbtuDasXRZDU8t8fqOauFfVAOyI+eZra520k9v2PDtXWvqDV2e
mI7Tx9eG+Rlw2nM7QuwqF2kYOEdqAdK7I+vncl6KnIcmZyY9fmhaffmMRh6CLsQHj00uqes31PPzp6LGeRuyHjgC/PD2RIbrHKTa
/A7qqHHT44en1TVdQZZeUuF1YhNSi5lFHB3LlY19LJLTZc1W/sl5IrJ+I39KfJa9p3JmThwYa32Vi9eFbMZZA/vB4yVUfXTOq9Qv
5Wc7ODjCMMvea9mPMJph+ur2Rk7piPewdWs6ob77/py6aVuHLmtGH4xHjb3Kx4CdPoa8Ln340tMotfuZMvhiJE8rgQcCwPhyfkmT
qUw/f39U3bqxgf8wB94ID/D6/ewtJjVwAWVy+/T981mqgw/JWE+CK640Fahf8xAbuAZ6g66ihSINTC9KX41SiTTdsaWeHz0OnAuZ
3HlON/+xd1rLI5/bkIcj5crZ15ubA7w2bKeH9w4qW9CrgIW1eo+FfV6PfnwqqnZ/bJ3KZ3L0xoEhngGnNSO5+cGptndWAcOm6Pkv
n/3taDQte3C43uegjdUOfgKYZXtrkBOwUTnHT87SoOUzx7LZPBUQJ6R/zQ+bk7NMSharsSdesG5d0Ek/3jusdNnrjfiiwSdP767j
VDxp9PV1B6zIZyb66aF5tTpoQXYyG7rt8VtI9hLIOTBjsZxRn/vE6jDLnsIfwU8/saaK/3B0XskRALLv6GbgR5GjrOvIma9y5of8
LrYqdQQ58+GaLj//5OiSEt5wx9oQ71ssVM44LMk5owWSnvPPbWlgDZj4x/sm1L8iZkpNSHxBxiTbYts9Fvop/MsiMTibV1/DNT/s
i1FLWwO74QcTp8ZUA0CxCdi6F/nU73UY+/Mu6GmkV3onlA4D9Hsc5Pe4jLNe+4E7pZbnczkok0qRS9apvB7KJJa0lvpq/b2BaWo0
S63YapyRGjHbqQP54qH3BrV7zlupOxG3vvP3AfX1S9YY5xnOJ/P01w8GMb4yrQFWUC4nuFCZOlvD6r1TwCCpvOlrl63l/3r6kLLr
Zf3Luzr50GRUrW0J0QejMfV/Llt132Vrao2Dj8z4nkfOTsb4js2mjB76Tujrjx9OqavAOYfmkgZ3k9phvUt4sR2cq0hPDMSNvhnp
rVwTtoG3y5mFTL8/sqCuXF1NJWeA9p8YITe0uqG9yuhhjSdzxlkrbwGDSc5/qU/Owaic3yj7+4agQ9GFrNmJDVy7Ksyyn0h8QWoO
Ypuyti81sTqvzagHyLmidRiHcLKnBmJ0SbPHiHOyz+fRE1F1YauXC7KXGrYylmNjP7Rwni11ThqYT6mPb27VF/NSH4Pck8Y5nMYe
xxrBRA6b0TO478S0WpJzsOVcR2AwOUekdy6hzmoM8HBJI83vNfoLBDe5oONeYN22sJvmCgpcwgrdW8nvtht9aP5SyjhbXc5Z6KwP
UAq420NF+sHrJ9Wt56zk7GIE3CKjLt3Uwi/s7VefOm8t/2TvCe2ynjpuCHhYzj2GCdLB8YjKYqSx2Yhx1mwIccYFHxcspINob2vy
sewTKOXy5HTbVRfsROqO08BiT3xx531js1H66jntfHw+oyQmIEdyjctGaeQX2Ye9AjYwImsj5so5QfOJ7D/2z7UAZMs5sCPIK1es
8Bmyfn0sCZxSpK9cuJp+vW9M1vJUNBI31kRkr1gzYn6H30qzAGQb6ryISyVaGzTT8bGokj3OU9Ct7HWSnC95RXT00f//wDfBZeUs
6f8+MGv0Ccnavmy4vm19FQsfHwW+OQEfm0X+YNjp7evBJfbPKAvs+nM9VfyXwSW1LuhkOc9tCM8wzknGBKSPuQS/lw55iXdXbWzl
YlHOpEaOCnogNxfp0lgBO3vk9SNqrUsZvELOQ5DzRNbDF+zgSi9HiurGMzr41WOTwFQ6bWiuod4cdA5b0MoF8nl95IBsy6UiNdvZ
kHEjYqycLiUrPbnl/u4XDwypKgj8JPKv9FOt8Jpp184e4nyZZd+Qgi6XYPs/e2dEndvhU/tHoiy9vXIAYT3ybBDPkDwofYxnN/vo
j8cX1ZqQheJlTR0fj1ID5L9zVQMf/+Z534pkC6qnBjg5nqF3J9PGmofs45bzegSn5IxzOTW6YEWQ9gzMqSaP1ThrS84NOTSXoXbE
J6nFnN7olj4V2aPNQZ9XDS6mKGWy8tsnZwycdmg6ZaypuKHj8Xhh+ZwpptMaPHxuq5/eG5w3ajMSy89A/pHavXC477w9pb60tZ4l
D8iZVRnj/3xC0V0bpVYse3bM9Pp4khbBRaRvQPauypqwYMfxdNE4k0r61eQMpX/Z0chPTWRpIFow9pXHZF0e+r/1rJXGGVIPvXlS
tULWMejn4k219NyBBXXzzg36A68cVndfuIH/sPe4SputdNnGdh4fnFBndLWyFg7Q3oP9qi8GblxE3r50G/9s7yGtyutltnkosRSl
loCb0naPsY4iZ/ZK7g5akLOQe/xSL4TliU+OLySoDnn4568dV2esrKM3jk+TD3nAh8S1aLEb6093nd3FP8PnN2J8U0spOggOHYSt
iO2etrKRTg1N0mLZjBxYgq/Z6EM57wh8X2r3ms1GHp9TufUivzYUUU/duvVbUksR7mCs98In7zp/Lf/3i4fVF87v4d+83mvIXOrj
V6+q5keA3QRfu4zjP3XjDNab4Vey1vXr3oj6WFdA/X81XXl029WZ/Z5kS7JkyZL3TbZsx04c29k3QoCw9ABpA+npCWmBspUyUM5Q
KMwwnNN0TufMGaC0TadsBcLSnm5DoS3DWshCQiAkzuIsthPH+y55lWxrtfXm3mcm/9mRf/q9977l3u99777DAzOSgCVwLS3zSX17
U7H8Evm1EvZETV232VdbED9wGXFeCOvGvRn2aRQjnvJn8uSvxG7lLvgwTZs+Sm5CXTfqLrM+x0DK+p/RrsQPyzDeMDAK15TaGwvw
EeLl+xoLdRQs+ffIedWeDL0h34VcPC9HJhfk8a+v0v/14TlFn8xyOuHnmZKbGANvs6u+yYQudmXpMSA5B3BXo98rY0kBN00KMpjE
wLO/Xluu9/WOKfacOnx5yKMp5OCUFFrmxedxSXNvSH1t9RIdmsfnEVMcDpc4dRy4FHkCf//WoRZFPM8cJuBf2XAu6gjdtMYPzCDK
qRd0++C0DoEsUROE+joz4Rn5zuoSebN1QjyITSqVFGpuLYXtJi2LvIn3URTAlhg/qBcSg4+WI3/38lxmOm1s7+kdTT+5bYNf3jjS
rf7tior0W23j6oYVVemXD7Wpu69o0HsPnldO8PM7wQVfax5SDuSvXct8+tWTQ4rP4BnuFHDlAnL+9cuK9J/PjKg68OPrl+arl74c
YL1FNxY5EefdJr7mAFtwk+z99jF1XbVPsyfz9ZPDRsNvCOtOTXfuKzywya+pgUE74X6cJncHrioFP+wYjxlM/0rLqLq9qUh3gC+S
Q1Qijr7fNWk4aDViPLWcqMNBLsj+37vX+zXzD7kgeTCJGPFwH/iAC+OidlDUYhPq6H2/Nlt+f6bf0tDUmB7sGZJYllOWFnjBIUUq
c12yr20QY7dJlcehmkNRTf8rhY9TU8npyhZi9HGsUSAjZfT9qSnk8+aAV1v0MEDhxsYNltjUhCqyzEkiFjN7Dn63VSw2h0zNTKvx
afC8dFptLHbJSF8wfTiIeI98xT4H6g+Mx1JqTaVXne8KyupAUbojklSpRAoxbMGy3OdMN48t9rJ977pV+o0PmlUEc/D49jX6qf89
pajvk41gF4mn1C92rvr35bkOvT6QK28c61P3gWf87vBFlYin9CxAzMPABYzXVO753Zc9in0nrMWxZ4saUbc3Fep82MBzzcPqsS0V
+lnEaLrl1mqfJJE3qIMWxdhu9Lvkt6dG1T8DP//62JAyuoGwv9LsxfP51E6lnbLGc01Nrm5ggMH3DuLvS4FnmpE72MfL2F/kskkM
tnKa+B/PYP5sGYsJdQQbC7OQjy1yeZlH7znab3TqWcdinYa6tQmseQ18gArR1ywt1WFwwF74cwmwZHAugZxtNX5ehHH+I5SWyizE
XZ65AZ7i3s03r1mlO9ovStvEvNriAdcITqusilLZWF8qL38MXAAcWO3x6iPIo3a8Wwocw4s44HU7pTtmlXtu3KAXYrPyl09bVDny
NPPAQiohSwrdwjPbFT4HGaM8++5Ry65VRerT0z1Sn2NLnwwr5FmXgGJJD3yiFJ+vzndakNv0+6f6VXR+nr3Hek2+a+GqNTUyG42r
t473AXPMSxC5j9p01Iwj7t9UXaJfOnDOwvjS8eSOnzR3IYZkpOVs37jcs6VGZyfjes+RfsW6pI8697Aj4mzG2qqcTGkHd1qXa5Mo
5nIcuZo5nD37Xtg4z9+5HZmGL1KPhTmca3BlpUee/3JIPbTZrzuxlnPgFi1js7RBubmpRC/Ly5KnPu1R/7K1Sv/8YJd6Ann6Pw/1
K/rVPWuK9Shs/0D3NGKuxXDuJblZBh8OA6fnw5gK8rz6QHtQZpEo2ONFm11R7JaLoVkTT6hnvX1FhSYeYm7he775ZZea1RbZtaFO
nxmfM/15dsTgUvhYJzio3ZktrsSc0VHoB+b1L62TBHCXOzEt3lwP8nmeTAVHhWenPhuMgjfOS062U3hfkcRjQt3CVsSqkvw8sbiz
DR4Lz8yICxi/rgg/K5tEgPnXgRMhOBrt8b0HzqkHtq3VPiv7Pmyy583DypFpXdTdA/5k3wc/m2MTaaorUzFw+40NAf1RS7flyoBH
PjjWkzb7WxhjQ2mOHOkISXm+R1YtK1aHWwdVYjauuf99/doq6RyeUG89dO3uvvEZFYvN63s3B+TNo10mry8gxjy4JaCf/uSiog3w
jAzrYDyLdR6c/4H1ZfrpA91G+83B874+zlnK6GCau7l4hgrrwH6EOXMH0uI9V2mrVWrzHDKN/FSWTXuxyXPHBtXlFT69tsJrNEnI
3X/6SYf6/mUBTbs9D3vpiCSM/U1gzVlrMJjkqz3dAcT/OxHbnznSq6qRH65GHuL9Li+eGFT0L/LKWzfXURxMgogN5HdOvPPfWwaM
tjL7wK5fX6//dvSS4l0bt29dpf/ndC/8yy1t3QOKGGeJ164jNqfkgt/19g2Y5zbUBrTPrqQM/ID7UN0Tc6Y+z/zPs8TUKeSdKJW2
xR6+1pgy/aWNgQL5xXvNijUv1nTJbx6+6TKdRB7gmd2/NneqyExU8hGD+pHvH922Qvfh2R7wStalfvt5h0FGPOvNnqTlsKW24TBi
ukMSwA+3wJ/extiyvC7LMLgdaL+mdlVjRb7mWWIEHJUPt64ry9O/+kbD7vtvaNIL0Zi8crxfVXodZq1HWeMHoqJund+7WPO9c125
fvlon1oDGzgVisujG0t0BL/3wj7+cSFk6sS1AOyuHJfsBfd/5DK/TgIjPHdsWNWAc0bwrEHg/ia/T3rCCVlf6pFNJS4ZxlydHI1K
y9CUemJLpab28l8vTMgVFR6slUV6J+fMnnNJSZH+08m+xZiO72JtaRl8vHUsavbb56ipuDaguTezPN9h9Cy/GJqV9cAevTEt/aGw
0bNhLb0A71zGWix89mLUamoyFfZFzvMZuMSZ4JzxuUKs3+oyj5QkZ+XFU8A/GNu2uiJ9fo59V1ZgC6suznFKIDONtbYihiMvWjPl
0tislCOOjODdU/Ys854jCWoS2GXfkbNq+7VrdQT+X1uAGAN7PNPRp8YnJlRjTSBN20rFovLOqR6Vxhjv+dpKc1a2AN9NPVGeOyGW
53niyukhdXY8IS1hxF+Pw+zLsofx1rVYq7Mhy9XVuVJnX9CvtYTkLnCcGDUqY3GjU+/2ZMnwUzftfru519SyyasbirNNLefMwLSE
MZbHttYYrvcf+y+pJ4AFuuBr754dVtTL4z0e96yv1CHgnEMXRhRrZv+6qUQfRu47Pp5Q/iKv9I7NLfZTXR7Qv4J//vDqZXrv0W5w
UYcMY51ubCiS9pEI8I/F1PHYB3E6uFjHvTAREyv84QpgCfaE2N1u7cjKkvdOdyvWIZg72BdFTSve5XBqLG70XXeu8Gv2KXdPzJpz
PGHYHcfEPY8g/KkWSZS9SzPIQdxbSmIulpb6pNaxINx7ou7hOOy6BnM9OxURG3ysf2JK7rq6UX/eNyVLS3IkI9MmfzjWrTKtNhNL
AuAd1chLQeSHKTAVnhG1g++zfjiWZtHaIZH5xXOIuWpeGvF79ujN4Pfcx6YdftQ2pB7dtkpzn43YOjQ2KTxnP5RkzdZmOB5r0HmI
C5NxagFrWe21St7EsPpgIKJCwA8Bn1PftKFKZ4N3PHPgknID+9Ae2E86h1yzc3WFZq/c3oOtwPdL9fSenT92YXzP7junqnlJDOJT
fWmuzlxIyZ+ae1TAa5Px6ZjEgUtvrC/RyBNSjBhB3aJnvxgAXqzTk+TdmKcZxFE/fs8+pk8uhtQ87OeBLdX6N8CV/jyXObtJvqqQ
w4rwXSWIlRP4W2o95GAV2DdwdiyunUZpO216tjMzM82+HfFFLuZgW1OZtmBt32kfMbmPvs41fwT29fTBbnXLyjL99rkho+fHfq+1
lfma2qLUrZsBL2RPF/vNHLAb7gXz+1mX4tnpmwos8vqZkPrm6nJ9EviZdwZMIg5XgWt4gbOWIFb97LNei5O4vzxfNeLZbReHtN+N
cWDMGYjN2tQn5s15MuookstT497gFIyZZ3iciAGnh8NqV02O/OF4l/oGclNNeZ6c7gxKcsHCO9akEGs9Eo7JqcGwuSvQhviUj2d9
cGZAsReKOq3sZ6YuZQJ4sRS+Fp+Lm5iWYP4G5plFrqPtkxvplBG9NloXfA9Ky1MrKL3nWz9+/WiXYl0ygRywgDkL4h0t8O/GbIt0
UCyb+8/ILcRQ919WrV8BD3BYF+9PrClwSyewE+n6FNaf+q471oMzwO4+bBuVlQV2CRTkyEuHL6k8xGyF57I3j9yAfJn13qC59y1t
alfZ3D9E/qlHzPYBF1ttNunD+7A2kLAu3sPDMzTECEG8f2Oxx+TdMWB0nm/keW7WPW5bV6n3fNattlbm6aQ1w+zJsS40hLzGGxVW
luXIFHLhOuSyF08OyUbg2c6RKbUVOORcgpISVilDLDrbO66IX1aDT7IPZ3ouqm5ZnifHw6Koy5eBkZeC07FfPo6/4T2KPJ/qMfq/
GjFFmfdmjeL0eNKchx/BeIjlYpFp9dh1dfLa510q4MsCjonrK6rztdOdBbuMSQ0w/ghi2CcXg+rm+gL9BvjuDcvL9cfAceyF4HwR
Y3Ctb91YrXlnjS2ZlCmM7+8nutSiroHNaBqzdk1NP+oC3QG/55zSxw7dv3m3MztL9l8ImrtBdiB21iMH7NnXrljrZy1yCDFoea5d
RrBO3DshdqNm7NLCbOlgHxQ+U4UkdhZY+76r6vQbx/vULHx/F+yAvYjEWcR6A8QUGRYTt1k7LGBPs1r8ORO4j1qSXuRQ6s3kI9ft
aizRr53oU/QF9rUX5XlMPs2F/fJ+PqM5bHonFjnHyPiM6W/tMrzQbu5PYS2ReNjjdYITZMjBS0H1nTUVegax0MVaL561r3/a3BFm
AzadnJgUQBsJFHqEewVWPKe5tVdtR2w4F1581jrEx/MpjL/Mi+9FbpiOmv0A9ibzvjLeHVCYjfmKpuUaYJiL8I8AuJsjEZc/nxpQ
duCqHSv9ugJ+MTSbkkOjswKoYO4jpO5oLuaS+r3kvkV4jkelZArfR923ap9TZhIxs1fDPf8irN2vP72g6st8cm11nn4LXJD9fgvg
etF4yuxHE4dTM8HchYjY+oPNAU1dtY87Q+rd+zbvbgN+unFlpf6kbVDduSmg5/F/fzzeo7Y3FOuP2kZUJuaBtIO1GO4H2mHjU8iP
926o0M8f6Vbf3VSlw4ijHyEmN5W6hWfwekbDMm/JQMxNyrfXBTT3c3gXDM9Y1IC7Bcdnxcmztk6buR9kFrikLs8uh3unpRr/XwMc
VgZ+/Epzv9ERLHdnGr2OIcTR764u1a+eGFLsQV+Ov/FjrU70h40GIftDyjGXrZMJ2VZboIkBfIjP3LOkP4aQP9dW5IlPFteJvQH/
72vkKC/AF1l33LmiRLPeSN2eTuSLTeDlPpAuK+Z8MDRj7ibKpB6uy4V1SsKOM2RZdbGc6xg0GlxsAp8FDrwcvHc4Sp4al9HIPOYv
0/TRct+MeyXsBaNmDntEWKOi/kDH6IxUezJgh2lzd0dFic/cN8m+whTGQe2qs11BOTk4qb63qUan0vPCM9lViDVp+OJ/f9qJdazW
sQXEZ8TaJ/e3q0LksHCcervZcn25S49MzSm7yyl7djTu5tlS9raSq/uwHozF7POamksg17ukBnm5pW9c7lhXoR2I3+xH6Rudlnzw
ozz41ejUnLz0Ra96HNz96X0dyufINLn+26vK9evIFT9cVaZfODeCd63UL3zRox4EBiRvKIUtd2KszBvMxx7YFXsW0rDttlBUlrss
0jkHPg6bI1ZtnUyaXhByGPZ4JTHv9VU+5JMsGY9EgaEW5MvBsKJOI2vsrFP/4PIazRi5v31EPG4XbMpuehjIa5aU5Qt1s+x435OX
QsCSnHNkEMwntZnWlrqkE75h+muoE4/cxr3QW1ZXamo9Hu0ah+15pdKp5Hz/hDQhF54ajcixiYQ0FLmB3yJy89oa/fyxLvXYVbWa
9zG8CkylU0lV7LCYMW2tyNH7u6clhfjGezGSeGfev1cJbFSIuec6nAmn1G2bquVVYLbtDSUGj5dnZugTwZnFnIn3bw3OUY5ARkNT
ooGZHrhqqX7mvRYVAL/gfQJpnk3KBjfNsksMtkgswd6Ivd9asZv7rey7vQ/+/MtDnQqmYLBWCWIPMf4cNUcR93+0dYm2IgeeowYM
Yu3R7jH1T+DorBcwXnG/c/6rOwpbhoGbuccJTDyD757WVuPXzPtdwPUVuS7ecSZInTKPuEs8Esd7luDzY7DT3xzuUOzRZ6/AzlV+
7QGeXciwycdn+qUzFDFnTNjHxf7LNchN/Md9AQfw9Cx88yxi6h0barUF8e+FA62Kml7+XGBwxOcMu13qwD0DeJ/9ZwcNT1wHntTS
PSb1xXng41oc6aR8cGlMReNJk2O5b+PAd/IcOc937oJNOzBOfobnTKiVxj2K0UhMHt5cqSOYYwd4ITUFDnaPGz101p5Z437imlrw
ubDw8gM/bOaPJ3uVA3yO9RHqy9+9PqA7wZveaR1RfC7v5COmKM7NlrwctyxVSX0a/LJ1Yk49dF2dfvtEvyoApmQd/N6NFfrJjy8o
P9aX+qE8j56NsY9FkiY39k5G5cHLKvRrx/qVDbHsZzcs223JyDBcl30P5q50zNm9wHnMrS98BnsAfnjk2nrNsha1Sp8/eMHcEXrH
5iWaeIr3DrGOT+xG3juBOfBQPwXzxTOX5j5W3hmzsLjvwL/Nx7iITbKotYffT84u6grxu+oKXWYuwsl5cxab2MmNZ/N93jnTr/Jh
l/qr53I/gfWAKfw9z8bEzZ6nxXwH6yXsi7odnIDxiFqwrMmy3vLTj9oVNb/I71mzmkY84p28nKMofPBHVy7RYzMxY/u8J4V9dZwb
9qSzjsf7NViLMWeyEJP4fJ4d4LlC1r+4H8X/ywMm/bB9VFUhrrE+zVzGz3J/hvisHFyK/U7ECOwKKHZmGM0VamzyvC9rIYmvdKpo
7/Q1nlshFvBifEnYJ32P94yxrkF9JWJlxmQGBPZFMS/SDwix+U58PnuryAn/Dy5TIpM=
"""


if __name__ == "__main__":
    main()
