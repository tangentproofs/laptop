#!/usr/bin/env bash

set -euo pipefail

# The fast exponentiation steps, their JSON and the storyboard agree (no Lean needed).
python3 scripts/test_fastexp_steps.py
# The same for the dining philosophers.
python3 scripts/test_dining_steps.py

# Check Ampheck's rational arithmetic and FastExp certificates, including the
# no-automation requirement, with a single Lean worker by default.
LEAN_NUM_THREADS="${LEAN_80_THREADS:-1}" lake build Ampheck Ampheck.Replay.Power Ampheck.Replay.Rational

# Always fetch Mathlib (and other) oleans from cache — never compile Mathlib from scratch.
lake exe cache get

lake exe vbp build

# Post-build UX: stable statement permalinks + drill-down TOC.
python3 scripts/enhance-site-ux.py

test -f _out/site/html-multi/index.html
test -f _out/site/html-multi/-verso-data/blueprint-manifest.json
test -f _out/site/html-multi/-verso-data/blueprint-html-cache.json
test -f _out/site/html-multi/site-ux.css
test -f _out/site/html-multi/site-ux.js
