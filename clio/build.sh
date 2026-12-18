#!/bin/sh
# Build the Clio development in dependency order (Lean 4.10.0, core only).
# Store.lean needs about 9 GB of memory; ClioBase about a minute.
set -e
cd "$(dirname "$0")"
for f in ClioBase Store NI CCA Prog Sim SimProof SimStep Headline Example \
         Typing EUF Forgery ForgeryThm ForgeryEx CpaVsCca; do
  echo "== $f"; LEAN_PATH=. lean -o $f.olean $f.lean
done
LEAN_PATH=. lean Theorems.lean
