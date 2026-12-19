#!/bin/sh
# Build the Clio development in dependency order (Lean 4.10.0, core only).
# Store.lean needs about 9 GB of memory (KStoreTests about 6 GB); ClioBase about a minute.
set -e
cd "$(dirname "$0")"
for f in ClioBase NI Store NIBridge CCA Prog Sim SimProof SimStep Headline Example \
         Typing EUF Forgery ForgeryThm ForgeryEx \
         GP KStore KSym KStoreTests KIdeal KHop KGames KForge KWrap \
         KSim KSimProof KSimStep KHeadline KExample \
         KForgery KForgeryP KForgeryWrap KForgeryInv KForgeryCat KForgeryThm KForgeryEx; do
  echo "== $f"; LEAN_PATH=. lean -o $f.olean $f.lean
done
LEAN_PATH=. lean Theorems.lean
LEAN_PATH=. lean KTheorems.lean
