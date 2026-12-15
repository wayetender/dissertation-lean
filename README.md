# Composable Enhancements for Gradual Assurances

A Lean 4 formalisation of Lucas Waye's PhD dissertation
(Harvard, June 2017), advised by Stephen Chong.

> Waye, *Composable Enhancements for Gradual Assurances*,
> Harvard PhD dissertation, June 2017. https://lucaswaye.com/

## Chapters

| Chapter | Status | Directory |
|---|---|---|
| Whip: Higher-Order Contracts for Modern Services | Formalised — Correct Blame, lift/lower preservation, Thm A.5 | [`whip/`](whip/) |
| Restricted privileges for DC-labels | Formalised — DC-label lattice, Thms 1–2 (robust declassification/endorsement checks), Cors. 1–2 | [`restricted-privileges/`](restricted-privileges/) |
| Clio: Cryptographically Secure Information Flow Control on Key-Value Stores | Headline Theorems 5.3 (CTA Security) and 5.4 (Leveraged Forgery) hoisted in [`clio/HeadlineTheorems.lean`](clio/HeadlineTheorems.lean): original statements, corrected conditional ppt forms proved, 7 outstanding counted hypotheses. Deterministic core, games, LIO semantics and reduction in `clio/CTAGame.lean` (1,035,130 lines, merged through §1304); full section record in [`clio/SECTIONS.md`](clio/SECTIONS.md) | [`clio/`](clio/) |

Each chapter is a self-contained Lean project in its own subdirectory
(see the chapter's own README for how to check it).

Sources: the dissertation and the Whip paper are at
https://lucaswaye.com/ (not included in this repo).
