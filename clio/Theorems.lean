import Example
import Typing
import ForgeryEx

/-! # Clio headline theorems (entry point)

Theorem 5.3 (CTA security) and Theorem 5.4 (leveraged forgery) in
reduction form over the corrected store model (`Store.lean`, dissertation
App. C.1.7).  See `README.md` for the statements in words and
`DESIGN.md` for the layers, the model findings and the build order. -/

/-! ## Theorem 5.3: CTA advantage ≤ K·q · IND-CCA2 advantage of an explicit adversary -/
#check @CCA.ccaExperiment                -- IND-CCA2 game, challenge needs |m0| = |m1| (Def. 10)
#check @Sim.cta_le_cca                   -- semantic conditions `ChoiceOK`, `ChoiceLen` (equal lengths)
#check @Sim.cta_negligible
#check @Typing.cta_le_cca_typed          -- type checker instead of `Good`; `PayLenReg` instead of `ChoiceLen`
#check @Typing.Demo.high_le_cca         -- instance: computes on a secret in a toLabeled block
#check @Sim.Example.hyps_satisfiable     -- all hypotheses hold together
#check @Sim.Example.hyps_satisfiable_len -- … also with a non-constant length function

/-! ## Theorem 5.4: forgery probability ≤ EUF-CMA advantages of explicit forgers -/
#check @Forgery.lf_le_euf                -- one target category
#check @Forgery.lfP_le_euf               -- any integrity clause ⊆ {p}: categories {p} and {}
#check @Forgery.leveraged_forgery
#check @Forgery.Ex.literal_win           -- the literal statement is false (relabelling)
#check @Forgery.Ex.forger0_euf           -- the empty-clause term is needed
#check @Forgery.Ex.leveraged_forgery_satisfiable

#print axioms Sim.cta_le_cca
#print axioms Typing.cta_le_cca_typed
#print axioms Forgery.lfP_le_euf
#print axioms Forgery.leveraged_forgery
