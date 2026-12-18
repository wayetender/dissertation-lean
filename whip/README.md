# Whip in Lean 4

A formalisation of Chapter 2 (Whip) and Appendix A of Lucas Waye's PhD
dissertation, *Composable Enhancements for Gradual Assurances* (Harvard,
2017). The same material appears in Waye, Chong & Dimoulas, "Whip:
Higher-Order Contracts for Modern Services", ICFP 2017, where Correct
Blame is stated in §5.

Everything is in `Whip.lean`: core Lean 4.10, no Mathlib, about 1,000 lines.

## What is formalised

| Dissertation | Lean |
|---|---|
| Figs. 2.6–2.8: syntax, adapter state `(S, B, C, errors, V)` | `Msg`, `ServiceEntry`, `RequestEntry`, `State`, `Proc` |
| Figs. 2.10–2.11: `lift`, `lower`, `update-lift`, `update-lower` | `lift`, `enhance`, `lower`, `updateLift` |
| App. A.1: `contract_for` | `ContractFor` |
| Fig. 2.6, Fig. 2.9: Core WM rules, the six adapter rules, contexts | `Step`, `Steps` |
| App. A.1.1: congruence; Lemma 1 (p. 105) | `Cong`, `Cong.same` |
| §2.5 (p. 31): blame consistent with provenance, three rules | `BC` |
| App. A.2 (p. 105): well-formedness | `WF` (`Local`, `Blame`, `MsgWF`, `Disj`, `Bases`) |
| Lemma 2 (p. 105): `lift` preserves well-formedness | `lift_blame_wf`, `lift_local`, `enhance_wf` |
| Lemma 3 (p. 107): `lower` preserves well-formedness | `lower_blame_wf`, `lower_local` |
| Lemma 4 (p. 107): spec, domains and confirmation preserved | `lift_local`, `lower_local` |
| Theorem 14 (p. 108): Preservation | `preservation`, `preservation_steps` |
| Theorem 15 (p. 111, stated on p. 32): Correct Blame | `correctBlame`, `correctBlame_exec` |

`correctBlame` covers every step of a well-formed process. If the
adapter with label `l` logs a new entry `le` in that step, then:

1. if `le = Pre(se, l_e)`, the adapter intercepted the message, and
   `l_e = l` when the message was on its way out (case 1a: enhanced or
   unenhanced send), `l_e = †` when on its way in (case 1b: unenhanced
   receive);
2. if `le = Post(se, H)`, every `l ∈ H` is blame-consistent with
   provenance in the new process.

`correctBlame_exec` applies this to every step of every execution from a
well-formed process. Reduction goes through evaluation contexts and
structural congruence, so messages reach their receivers anywhere in the
process (an example in the file runs a request across a composition).
An example also shows that well-formedness is satisfiable with adapters
present.

## How the model differs from the printed text

- **Adapter label.** `mon^l(σ, P^a)` is `mon σ p`, with `l = σ.label`
  and `a = σ.host`.
- **Congruence.** App. A.1.1 lists reflexivity, commutativity and
  congruence. The Lean adds associativity, without which `(a ∥ P) ∥ m to a`
  cannot deliver the message, and congruence inside an adapter's base
  process. Contexts `𝒫 ::= [·] | 𝒫 ∥ P` also reach into base processes,
  so the wrapped black box can send and receive.
- **Core WM.** Request identifiers are not tracked, so Send-Request and
  Send-Reply are one rule (`send`, with `a ≠ b`). The adapter send rules
  require `from(m) = a`, and Unenhanced-Receive requires `from(m) ≠ a`.
- **`contract_for`.** App. A.1 defines it through endpoints (`ep`,
  `b.y`) that are not defined elsewhere. Here `contract_for_σ(to(m), m)`
  reads the confirmation map: for a request, the entries for service
  host `to(m)`; for a reply, the request entry it answers. Where no `k`
  and `c` fit, the bypass rules apply. Enhanced messages carry the
  contract name their sender checked, which is the `k` of the
  enhanced-message rule in App. A.2.
- **Well-formedness.** All clauses of App. A.2 are present. Two are read
  as follows. The clause `∀ a ↦ n ∈ 𝒞. a satisfies k⟨v⟩ ↦ ✓ ∈ conf_σ` is
  read with `a` the adapter's own host: its own service entries are
  confirmed. This is what makes `contract_for_σ(a, m)` in the receive
  rules defined. `conf_σ ≼ 𝒞` is also required of confirmed request
  entries (for the service they name), which the enhanced-message clause
  `k = 𝒞(b)` needs for replies.
- **Blame consistency.** `P[mon^l(σ, P^a)] ⊩ blame l for se` is read as
  "some adapter `mon^l(σ, P^a)` of `P` justifies it", so the premise of
  the `se intro` rule may be justified by another adapter. Lemma 3's
  proof relies on this: a label received in a message is justified at
  the sender.
- **Registries.** Blame sets are lists; `errors_σ₂ = {le} ∪ errors_σ₁` is
  `le :: errors`. The paired optional assignments `blame[x] ←? …` and
  `prov[x] ←? …` of `update-lift` fire together, keyed on provenance;
  this matches the paper whenever `dom(blame) = dom(prov)`, which
  well-formedness guarantees.

## Checking it

Install Lean 4.10.0 (for example with [elan](https://lean-lang.org/)),
then from this directory:

```sh
lean Whip.lean        # exits 0, no output
```

There is no `sorry` and no `axiom`. `#print axioms correctBlame_exec`
lists only `propext` and `Quot.sound`.

## Not formalised

- The payload is opaque apart from `index(m)` and `identified(m)`.
- Restricted privileges (Chapter 4) and Clio (Chapter 5) are in the
  sibling folders.

Sources: the dissertation and the Whip paper are at https://lucaswaye.com/.
