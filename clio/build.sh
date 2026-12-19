#!/bin/sh
# Build the Clio development in dependency order (Lean 4.10.0, core only).
# StoreTests needs about 6 GB of memory; ClioBase about a minute.
set -e
cd "$(dirname "$0")"
for f in ClioBase NI CCA Prog EUF GP \
         Store Sym StoreTests Ideal Hop Games Forge Wrap \
         Good Typing CpaVsCca SimLayers Sim SimProof SimStep Headline Example \
         Forgery ForgeryP ForgeryWrap ForgeryInv ForgeryCat ForgeryThm ForgeryEx \
         ForgeryKeys ForgeryAsym KeyRegAttack Cost CostThm; do
  echo "== $f"; LEAN_PATH=. lean -o $f.olean $f.lean
done
LEAN_PATH=. lean Theorems.lean
