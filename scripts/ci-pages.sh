#!/usr/bin/env bash

set -euo pipefail

# The fast exponentiation steps, their JSON and the storyboard agree (no Lean needed).
python3 scripts/test_fastexp_steps.py
# The same for the dining philosophers.
python3 scripts/test_dining_steps.py

# Check Ampheck, its replays and its command line, including the no-automation
# requirement of the FastExp and rational certificates, with one Lean worker.
LEAN_NUM_THREADS=1 lake build Ampheck AmpheckReplay ampheck
LEAN_NUM_THREADS=1 .lake/build/bin/ampheck --selftest

# Passing web examples must replay through the same serve API as the picker.
npm ci --prefix ampheck-web
npm run build --prefix ampheck-web
LEAN_NUM_THREADS=1 node ampheck-web/scripts/audit-calcs.mjs

# The calculations of the exercises and of the dining philosophers, each step proved in
# Lean. The site does not import them, so nothing else builds them.
time LEAN_NUM_THREADS=1 lake build Aptop.Exercises.Calc Aptop.Examples.Dining.Calc

# Always fetch Mathlib (and other) oleans from cache — never compile Mathlib from scratch.
lake exe cache get

# The site generator does not import the Chapter 10 inventory. Check it directly.
LEAN_NUM_THREADS=1 lake build Aptop.Exercises

lake exe vbp build

# The interpreter's command line and its self-test. The site does not import it. Lean
# evaluates it here, because linking `interp` would compile all the Mathlib it imports.
lake build InterpMain
lake env lean --run InterpMain.lean --selftest

# Post-build UX: stable statement permalinks + drill-down TOC.
python3 scripts/enhance-site-ux.py

test -f _out/site/html-multi/index.html
test -f _out/site/html-multi/-verso-data/blueprint-manifest.json
test -f _out/site/html-multi/-verso-data/blueprint-html-cache.json
test -f _out/site/html-multi/site-ux.css
test -f _out/site/html-multi/site-ux.js
