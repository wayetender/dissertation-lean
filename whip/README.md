# Whip in Lean 4

A formalisation in Lean 4 of the Whip chapter of Lucas Waye's PhD
dissertation, *Composable Enhancements for Gradual Assurances*
(Harvard, June 2017), based on:

> Waye, Chong & Dimoulas, "Whip: Higher-Order Contracts for Modern
> Services", *Proc. ACM Program. Lang.* 1, ICFP, Article 36 (Sept 2017).

## What is formalised

In `Whip.lean` (Lean 4.10, core Lean only — no Mathlib, no `Set`):

| Paper statement | Lean theorem |
|---|---|
| Correct Blame (§5, p. 36:21) | `correctBlame`, `correctBlame_lift`, `correctBlame_proc_sendEnhanced` |
| Lift preserves well-formedness (App. A.2) | `lift_preserves_wellFormed`, `wf_lift_adapter` |
| Lower preserves well-formedness (App. A.3) | `lower_preserves_wellFormed`, `wf_lower_adapter` |
| Spec / domain preserved (App. A.4) | `lift_pre`, `lift_post`, `lower_spec`, `lift_dom`, `lower_dom` |
| Preservation over process steps (App. A.5) | `process_preserves_wellFormed` |
| Supporting transport lemmas | `blameConsistentAux_transport_pointwise`, `procBC_transport`, `procBC_subset` |

The main theorem, side by side with the paper statement, is in the
one-page summary `Whip-formalisation-one-pager.pdf`, built by
`make_one_pager.py` (the PDF itself is not checked in — it is a
generated binary; run the script to rebuild it).

## Checking it

Install Lean 4.10.0 (e.g. via [elan](https://lean-lang.org/)), then
from this directory:

```sh
lean Whip.lean        # exits 0, no errors
```

There is no `sorry` anywhere. Every theorem depends only on the
axiom `[propext]` — check with `#print axioms <theorem>`, e.g.
`process_preserves_wellFormed`.

## What is *not* formalised (yet)

- The confirmation map `C` (Fig. 8) is omitted from the adapter state,
  so `enhance` carries `idConf = false`.
- Full structural congruence (App. A.2, Thm A.1) — steps are proved in
  normal form.
- The rest of the dissertation: restricted privileges for DC-labels, and Clio.

## Layout

- `Whip.lean` — the whole formalisation, in three parts:
  Part I (core model + Correct Blame), Part II (executable
  `lift`/`lower` + Lemmas A.2–A.4), Part III (process model + Thm A.5).
- `Whip-formalisation-one-pager.pdf` — one-page summary of the
  formalised statements and how they connect to the paper.
- `make_one_pager.py` — builds the one-pager (ReportLab).

Sources: the dissertation and the Whip paper are at
https://lucaswaye.com/ (not included in this repo).
