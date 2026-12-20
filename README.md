# PythonShatterPaneTerminal

**Web version:** https://shatterpane-three.sudarshantechlabs.com

**Project page:** https://shatterpane-py.sudarshantechlabs.com

![License: MIT](https://img.shields.io/badge/license-MIT-green) ![Python 3](https://img.shields.io/badge/python-3-blue) ![Terminal](https://img.shields.io/badge/platform-terminal-lightgrey)

> A 3 x 2 m glass pane in a steel frame, standing in the page's photographed abandoned tiled room, drawn in the terminal with 24-bit colour upper half blocks (two square pixels per cell, the same renderer as [PythonStormSeaTerminal](https://github.com/SUDARSHANCHAUDHARI/PythonStormSeaTerminal)).

PythonShatterPaneTerminal is the terminal version of the ThreeJS ShatterPane. A glass pane in a steel frame stands in an abandoned tiled room. Click the glass or press Enter and it breaks. The fracture is the page's own `fracture()`: jittered spokes, broken jittered rings and jagged cracks, with each cell clipped to the pane by Sutherland-Hodgman. The crack lines run out from the hit over 0.3 s and fade between 0.55 and 0.85 s. The shards fall with the page's own rigid-body physics against the floor (`contact`, `stepShards`, three substeps per frame). It is a single Python file with no dependencies, for anyone who wants a breaking glass simulation in a terminal window.

## Overview

`shatterpane.py` runs the same scene logic as the three.js page, ported line for line from its twin, [ThreeJSShatterPane](https://github.com/SUDARSHANCHAUDHARI/ThreeJSShatterPane): the `polyArea`, `clipRect` and `fracture` (lines 168-259), the `breakAt`'s shard set-up (lines 471-526), and the `contact` and `stepShards` (lines 552-625). The three.js r170 math they use, with the same operation order: `Vector3.applyQuaternion`, `crossVectors`, `divideScalar`, `Quaternion.setFromAxisAngle`, `multiplyQuaternions`/`premultiply`, `setFromUnitVectors`, `normalize` and `slerp`. The page's frame state: clock, broke, crack reveal and opacity, the view glide (at/from/to/t, smoothstep). The seeded rand is the one in the page's `checks/fracture-check.mjs` (s = s x 16807 mod 2^31 - 1). Pinned math. Both sides call fdlibm's sin, cos, exp and atan2 (`js_sin`, `js_cos`, `js_exp`, `js_atan2` in Python; the twin installs the same functions into `Math`). The reason: V8 and CPython's libm round differently in the last bit, and the contact physics is chaotic.

Each terminal cell is an upper half block `▀` with its own top and bottom colour, so every cell holds two square pixels and the frame reads as a small picture rather than letters. The room is the page's own HDR, decoded in pure Python, tone mapped with r170's full ACES at exposure 2.4, and baked into the file. The camera's view region (azimuth +/-50 degrees around -z, elevation -58..+14 degrees) is stored at 0.75 x the HDR's resolution: 213 x 154, about 2.1 pixels per degree. The whole HDR is also stored, box-filtered to 128 x 64 (RGBE), for reflections, lighting and anything outside the crop.

## Features

- A 3 x 2 m glass pane, 12 mm thick: `PANE_W, PANE_H, PANE_D` line 262. Steel frame bar 0.05 m (line 263). The pane centre is at BAR + H/2 = 1.05 m (line 264). The six stand boxes are at lines 412-417 (posts 0.05 x 2.1 x 0.06, rails 3.1 x 0.05 x 0.06, feet 0.08 x 0.03 x 0.5).
- Gravity 9.8 m/s^2 (line 265). Friction 0.45 (line 543). REST_SPEED 0.25 m/s, under which a contact does not bounce (line 548). Thin-plate inverse inertia 6 / max(size^2, 1e-4) (line 511).
- Pieces: Fewer 12 spokes x 8 rings, More 20 x 13 (line 458). Defaults: More, force 1, bounce 0.15 (line 457). Sliders: force 0.2..2 and bounce 0..0.6, both in steps of 0.05 (lines 124-125).
- Punch: force x max(0, 1 - dist / 0.45) x 1.6 (line 506). Fall start: 0.5 s + 0.07 s per metre from the hit + up to 0.08 s random (line 512).
- Cracks: revealed out to 1.6 x maxDist over 0.3 s, opacity 0.85 fading over 0.55..0.85 s (lines 716-717), alpha = opacity x brightness x (0.45 + 0.55 e^(-1.5 d)), colour (0.93, 0.97, 0.96) (lines 446-447).
- Frame step: dt capped at 1/30 s (line 708), three substeps (line 718). The camera tilts after 0.55 s (line 719) over 1.6 s (line 721).
- Camera: 40 degree vertical field of view (line 309), eye height 1.6 m (line 297), x = 0.3, backed off so the frame fits with a 12% margin (lines 640-644). It looks at (0, 1.05, 0), then at (0, 0.1, -0.3) (line 631). After the break it steps to 0.85 x the distance (line 644).
- Tone mapping: ACES filmic at exposure 2.4 (lines 153-156).
- Sun: direction (0.8415, 0.1264, 0.5252) normalised, 7.3 degrees up (line 313); colour 0xffefcb, intensity 1.5 (line 314). Shadow floor: 12 x 12 m, opacity 0.3 (line 339).
- Materials: glass 0xf0f6f2, IOR 1.52, attenuation 0x9fd8c8 over 0.6 m, clearcoat 1 (lines 377-382). Edge glass 0xc4e8d8, transmission 0.35, 0.05 thick, attenuation 0x7cc4a6 over 0.3 m (lines 395-398). Steel 0x2c2d30, metalness 0.85, roughness 0.4 (line 403).
- Room: the 1k HDR (1024 x 512) `textures/abandoned_tiled_room_1k.hdr.b64.txt`, Poly Haven "Abandoned Tiled Room", CC0 (lines 270-291). Grounded skybox radius 40 at eye height (line 300).
- Status lines: intact or cracking or broken, shard count and how many are at rest, pieces, force, bounce, time, fps, paused.
- Follows the terminal size and rebuilds its tables on resize, down to a 40 × 16 minimum. The frame loop is capped at 30 fps.
- A snapshot mode (`--at`) that prints one plain-text frame and exits, with the size settable through `COLUMNS` and `LINES`.

## Usage

```sh
git clone https://github.com/SUDARSHANCHAUDHARI/PythonShatterPaneTerminal.git
cd PythonShatterPaneTerminal
python3 shatterpane.py
```

The picture fills the terminal and follows it when you resize the window. Quit with `Q`, `Esc` or `Ctrl-C`; the terminal is restored on the way out. Tip: shrink the terminal font (`Cmd -`) for more detail.

## Keys

- click on the glass: break from that point (ignored once broken)
- `Enter`: break at a random point in the middle 40% of the pane
- `R`: new pane (only when broken)
- `P`: Pieces: Fewer (12 x 8) / More (20 x 13), used at the next break
- `Up` / `Down`: Force +/- 0.05, kept in 0.2..2
- `Right` / `Left`: Bounce +/- 0.05, kept in 0..0.6
- `Space`: pause / resume
- `Q` or `Esc`: quit

## Options

- `--pieces few|many` (default many), `--force F` (0.2..2, default 1), `--bounce B` (0..0.6, default 0.15): the panel.
- `--seed N`: seeds the hit point and the shards with the Lehmer rand below, for a repeatable run. Without it the live program uses `random.random` (the page uses `Math.random`).
- `--at T` hits the pane at t = 0 (the Enter path, seed 1 unless `--seed`), steps at 1/60 s to T and prints one plain-text frame: 2 status lines plus the picture as an ASCII ramp, no escape codes. Repeatable.
  ```sh
  python3 shatterpane.py --at 2.5
  ```
- The frame size follows the terminal. Set `COLUMNS` and `LINES` to pick a size, for example `COLUMNS=120 LINES=40 python3 shatterpane.py --at 2.5`. The smallest size is 40 × 16.
- `--selftest`, `--selftest-control`, `--dump-fracture`, `--dump-physics` (JSON lines for the twin).
- Hidden: `--bench N`, and `--bake-room HDR_B64` (regenerates the embedded room data from the page's texture).

## Requirements

- Python 3, standard library only. Nothing to install.
- A terminal with truecolor (24-bit) support, such as iTerm2, Kitty, WezTerm, Ghostty or Windows Terminal.
- The keys and mouse need a POSIX terminal (macOS or Linux). Elsewhere the scene runs without them.

## How It Works

- **Scene logic.** The page's `polyArea`, `clipRect`, `fracture`, `breakAt`, `contact` and `stepShards` are ported line for line, with every `Math.random` call in the page's order. `checks/js-twin.mjs` runs the page's own functions next to them and compares the results: they match to the last bit.
- **Pinned maths.** The floor contacts are chaotic: a last-bit difference in `sin` or `exp` grows about 10x every 0.1 s once shards touch the floor. So both sides use the same fdlibm `sin`, `cos`, `exp` and `atan2`, and the twin installs them into the page's `Math`. The page itself is unchanged.
- **Glass.** The light behind the glass (the room or the steel) × the glass colour × its attenuation × (1 − Fresnel), plus the room reflected in the base and clearcoat layers, then ACES. Like three.js r170, the view through the glass is tone mapped twice, which is why it looks brighter and hazier than the room around it, as on the page.
- **Shards.** Each shard is drawn as its face toward the camera, depth-tested. The 12 mm cut sides are under a pixel, so they are drawn as a pale-green outline. The page's dust and smudge texture is not reproduced.
- **Steel and shadows.** Flat-shaded box faces lit by the room and the sun. Only the stand casts shadows, as in the page's code.
- **Speed.** At 120 × 40 on an M4 Pro, uncapped: about 387 fps with the pane intact, 34 fps while it cracks and falls, and 96 fps once 138 shards have settled. The live program is capped at 30 fps.

## Checks

```sh
python3 -B shatterpane.py --selftest            # exit 0, about 5 s
python3 -B shatterpane.py --selftest-control    # exit 1
node checks/js-twin.mjs                   # exit 0, about 3 s
node checks/js-twin.mjs --control         # exit 1
```

`checks/js-twin.mjs` needs the twin checked out at `../../ThreeJS/ThreeJSShatterPane` and Node 18 or newer.

## Tech Stack

- **Language**: Python 3, standard library only — no `pip install`, no `requirements.txt`
- **Rendering**: 24-bit ANSI escape codes, one upper half block `▀` per cell with separate top and bottom colours
- **Input**: `termios` and `tty` for cbreak-mode keys and SGR mouse reports, both optional — without them (Windows) the scene runs without keys
- **Maths**: spoke-and-ring fracture with Sutherland-Hodgman clipping, rigid-body contacts with friction and restitution, quaternions, fdlibm `sin`/`cos`/`exp`/`atan2`, ACES tone mapping, ported or matched to the three.js twin
- **Build**: none

## License

MIT © 2026 Sudarshan Kishor Chaudhari (SudarshanTechLabs) — see [LICENSE](LICENSE).

---

## About

I'm Sudarshan Kishor Chaudhari, a Senior Quality Engineer, Test Automation specialist, and AI systems builder based in Bangkok, Thailand.

I have 13+ years of experience in software quality engineering, working across SaaS, fintech, gaming, web, mobile, cloud, and digital signage platforms. My background combines hands-on test automation with QA leadership, test strategy, CI/CD, release quality, production investigation, and cross-platform validation.

Alongside my professional QA career, I run [SudarshanTechLabs](https://sudarshantechlabs.com/), my independent engineering and product lab where I design, build, test, and ship software across Android, web, AI, cybersecurity, developer tooling, and cross-platform applications.

### What I work on

- ⚙️ **Quality Engineering & Test Automation** — Playwright, Selenium, Cypress, Appium, API testing, automation frameworks, end-to-end testing, CI/CD, release gates, GitHub Actions, risk-based testing, and production validation
- 🤖 **AI Systems & Automation** — AI agents, multi-agent orchestration, MCP servers, AI-assisted QA, prompt tooling, developer workflows, automation systems, and Claude Code plugins
- 📱 **Mobile & Cross-Platform Applications** — Android applications built with Kotlin and Jetpack Compose, Google Play releases, automated build and publishing pipelines, and cross-platform development spanning iOS, web, Windows, and macOS
- 🌐 **Web Applications & Platforms** — Full-stack applications using Next.js, TypeScript, Firebase, Cloudflare, REST APIs, and modern web infrastructure
- 🛠️ **Developer Tooling & CLI Engineering** — Rust, Python, TypeScript, CLI utilities, multi-repository tooling, build automation, release tooling, and engineering productivity systems
- 🛡️ **Cybersecurity & Observability** — Threat detection, log analysis, security auditing, vulnerability assessment, monitoring, and security-focused developer tools
- 📺 **Digital Signage & Device Platforms** — Content validation, playback testing, device compatibility, production investigation, monitoring, and QA across diverse hardware and operating-system environments

My work sits at the intersection of quality engineering, automation, AI, and software development. I approach products with a QA mindset from the beginning: understanding failure modes, designing for testability, automating repetitive work, and building release confidence into the engineering process.

Through SudarshanTechLabs, I also build products and tools from idea to production, covering architecture, development, testing, CI/CD, automation, monitoring, and ongoing maintenance.

🌐 [sudarshantechlabs.com](https://sudarshantechlabs.com/) · 💼 [LinkedIn](https://linkedin.com/in/sudarshan-chaudhari) · 🐙 [GitHub](https://github.com/SUDARSHANCHAUDHARI) · ✉️ [sunny.sudarshan@gmail.com](mailto:sunny.sudarshan@gmail.com)
