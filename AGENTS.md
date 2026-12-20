# PythonShatterPaneTerminal Repository Instructions

## Scope

PythonShatterPaneTerminal is a single Python 3 script, `shatterpane.py`, that draws a 3 x 2 m glass pane in a steel frame in a photographed abandoned tiled room. It uses 24-bit colour upper half blocks in the terminal. It uses the standard library only and has no build step. `checks/js-twin.mjs` is a Node script that compares it with its three.js twin. Do not add third-party packages (numpy included), a `requirements.txt`, a framework, a curses dependency, a backend or analytics unless the project owner explicitly asks.

## Behavior contracts

- Standard library only. `termios` and `tty` are optional: without them (non-POSIX) the scene plays without keyboard or mouse controls.
- The scene logic (the `PAGE` section, down to `END PAGE`) is a line-for-line port of the page's pure functions in `ThreeJSShatterPane/index.html`: `polyArea`, `clipRect`, `fracture`, `breakAt`, `contact` and `stepShards`, plus the three.js r170 vector and quaternion methods they call. Same constants, same function order and names in snake_case, same order of rng calls and the same floating-point operation order, so the same seed gives the same numbers in both. Keep the two in step, and never change the page to make the port pass.
- Do not use `sum()` on floats inside the port: since Python 3.12 it uses compensated summation and stops matching the page's plain `+=` loops.
- The `PAGE` code calls `js_sin`, `js_cos`, `js_exp`, `js_atan2` and `js_hypot` (the `JS MATH` section), never `math.*`. They are fdlibm ports, and the twin installs the same functions into the page's `Math`. The floor contacts are chaotic, so a last-bit difference grows until shards are metres apart: never swap them for `math.sin` and friends.
- Each terminal cell is an upper half block `▀`: foreground = top pixel, background = bottom pixel. The camera has a 40 degree vertical field of view and no roll. The glass is rendered with transmission, reflection, and clearcoat layers. The steel is flat-shaded. The room is the page's own HDR, decoded in pure Python and tone mapped with r170's full ACES at exposure 2.4.
- The pane is a 3.0 x 2.0 m glass pane in a steel frame. It breaks when clicked (SGR mouse) or when Enter is pressed. The fracture is the page's own `fracture()`: jittered spokes, broken jittered rings and jagged cracks, with each cell clipped to the pane by Sutherland-Hodgman. The crack lines run out from the hit over 0.3 s and fade between 0.55 and 0.85 s. The shards fall with the page's own rigid-body physics against the floor (`contact`, `stepShards`, three substeps per frame).
- After 0.55 s the camera glides down to look at the floor (1.6 s smoothstep), as the page does. R puts the pane back and the camera glides back up.
- Status lines: intact or cracking or broken, shard count and how many are at rest, pieces, force, bounce, time, fps, paused.
- Everything that depends only on the terminal size is built once in `View`. The live loop is capped at 30 fps; the breaking phase (about 34 fps uncapped at 120 × 40) is the slowest, so keep it above 30.
- Two status lines sit at the top: `shatter pane · broken · 145 shards, 121 at rest · pieces more (20x13) · force 1.00 · bounce 0.15`, then the time, frame rate and keys.
- `--at T` runs the scene from 0 to T seconds in 1/60 s steps and prints one plain-text frame (no escape codes, one letter per cell from ` .,:-~=+*vxo%#&W@`) with the two status lines on top, sized to the terminal (`COLUMNS` and `LINES` win), and exits 0. It never touches terminal modes.
- The live view needs at least 40 × 16; below that it shows "Make the terminal at least 40x16." instead of drawing. A resize rebuilds the size tables and keeps the scene running.
- On every exit (`Q`, `Esc`, Ctrl+C or an error) the terminal is restored: input mode, mouse reporting off, cursor shown, alternate screen left.
- Change the look only when the project owner asks, one part at a time.

## Verification

Byte-compile the script, run the self-checks and the twin check, and print snapshots before committing:

```sh
PYTHONPYCACHEPREFIX="$TMPDIR/pycache" python3 -m py_compile shatterpane.py         # no __pycache__ in the repo
python3 -B shatterpane.py --selftest                                              # exit 0, 10 PASS lines
python3 -B shatterpane.py --selftest-control                                      # exit 1: clipping off and the contact impulse reversed
node checks/js-twin.mjs                                                        # exit 0: --dump-fracture and --dump-physics match the page to 1e-9
node checks/js-twin.mjs --control                                              # exit 1: the page side is hit 1e-6 m further right
COLUMNS=120 LINES=40 python3 -B shatterpane.py --at 2.5                       # exit 0: 2 status lines, then 38 rows of 120 characters
COLUMNS=30 LINES=10 python3 -B shatterpane.py --at 1                              # exit 0: "Make the terminal at least 40x16."
COLUMNS=120 LINES=40 python3 -B shatterpane.py --bench 90                         # frame rate: intact, breaking, settled
```

`checks/js-twin.mjs` cuts the page's functions out of `../../ThreeJS/ThreeJSShatterPane/index.html` (relative to this repository) by name and stops with exit 2 if the page or a function is missing. If one of those functions changes, port the change here and run the twin check again.

The live view, colours, keys and mouse only show in a real terminal, so ask the owner to run `python3 shatterpane.py` and confirm. Do not use screenshots or recordings unless the project owner explicitly authorizes that exact action in the current request.

## Repository safety

- Use `SUDARSHANCHAUDHARI <sunny.sudarshan@gmail.com>` for Git operations.
- Stage files explicitly; do not use `git add .`.
- Never commit `.env*`, credentials, private keys, host-local state, or generated caches.
- Visibility is not decided yet. Treat everything committed here as if it will be world-readable.
- Do not add GitHub Actions workflows.
