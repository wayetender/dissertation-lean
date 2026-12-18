import Example
import TypingHigh
import ForgeryEx
import Leak

/-! # Clio headline theorems (entry point)

Theorem 5.3 (CTA security) and Theorem 5.4 (leveraged forgery) in
reduction form over the corrected store model (`Store.lean`, dissertation
App. C.1.7).  See `README.md` for the statements in words and
`DESIGN.md` for the layers, the model findings and the build order. -/

/-! ## Theorem 5.3: CTA advantage ≤ K·q · IND-CCA2 advantage of an explicit adversary -/
#check @Sim.cta_le_cca                   -- semantic program condition `ChoiceOK`
#check @Sim.cta_negligible
#check @TypingHigh.cta_le_cca_typedHigh  -- decidable type checker instead of `Good`
#check @TypingHigh.Demo.high_le_cca      -- instance: computes on a secret in a toLabeled block
#check @Sim.Example.hyps_satisfiable     -- all hypotheses hold together

/-! ## Theorem 5.4: forgery probability ≤ EUF-CMA advantage of an explicit forger -/
#check @Forgery.lf_le_euf
#check @Forgery.leveraged_forgery
#check @Forgery.Ex.literal_win           -- the literal statement is false (relabelling)
#check @Forgery.Ex.leveraged_forgery_satisfiable

/-! ## A store that does not bind labels to entries leaks (advantage 1) -/
#check @leak_b0
#check @leak_b1

#print axioms Sim.cta_le_cca
#print axioms TypingHigh.cta_le_cca_typedHigh
#print axioms Forgery.lf_le_euf
#print axioms Forgery.leveraged_forgery
