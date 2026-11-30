# Composable Enhancements for Gradual Assurances

A Lean 4 formalisation of Lucas Waye's PhD dissertation
(Harvard, June 2017), advised by Stephen Chong.

> Waye, *Composable Enhancements for Gradual Assurances*,
> Harvard PhD dissertation, June 2017. https://lucaswaye.com/

## Chapters

| Chapter | Status | Directory |
|---|---|---|
| Whip: Higher-Order Contracts for Modern Services | Formalised — Correct Blame, lift/lower preservation, Thm A.5 | [`whip/`](whip/) |
| Restricted privileges for DC-labels | Formalised (pilot) — DC-label lattice, Thms 1–2 (robust declassification/endorsement checks), Cors. 1–2 | [`restricted-privileges/`](restricted-privileges/) |
| Clio: a cryptographic store | Not yet formalised | — |

Each chapter is a self-contained Lean project in its own subdirectory
(see the chapter's own README for how to check it).

Sources: the dissertation and the Whip paper are at
https://lucaswaye.com/ (not included in this repo).
