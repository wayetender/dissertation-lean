#!/bin/sh
# Build the Clio development in dependency order (Lean 4.10.0, core only).
# Store.lean needs about 9 GB of memory; ClioBase about a minute.
set -e
cd "$(dirname "$0")"
lean Clio.lean
for f in ClioBase LR MLR Store NI CCA Prog Sim SimProof SimStep Headline Example \
         Typing TypingHigh EUF Forgery ForgeryThm ForgeryEx Leak; do
  echo "== $f"; LEAN_PATH=. lean -o $f.olean $f.lean
done
LEAN_PATH=. lean Theorems.lean
