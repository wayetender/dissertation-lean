import ForgeryEx
import StoreTests
import CpaVsCca

/-! # Clio: the headline theorems (entry point)

Theorem 5.3 (CTA security) and Theorem 5.4 (leveraged forgery) of the
dissertation, in reduction form, for the Clio store of App. C.1.7
(`Store.lean`): category keys are entries of the untrusted store,
wrapped to the members' principal keys and signed by a member.

Each bound names explicit adversaries against the underlying schemes:
the store scheme is a pair of an encryption scheme `ce` (IND-CCA2,
`CCA.lean`) and a signature scheme `sg` (EUF-CMA, `EUF.lean`).  No
hypothesis quantifies over adversaries or mentions security. -/

/-! ## The model -/
#check @Store.fetchWith                -- fetch_ck: latest entry, unwrap, verify
#check @Store.createCK                 -- create_ck: generate, wrap for the members, sign
#check @Store.initCK                   -- initialize_ck
#check @Store.hReal                    -- the real key module
#check @Store.ctaExp                   -- the CTA experiment
#check @Store.ctaAdv                   -- the CTA advantage
#check @Store.typeOf                   -- structural type check of fetch
#check @CCA.ccaExperiment              -- IND-CCA2 game; the challenge needs |m0| = |m1| (Def. 10)
#check @EUF.eufAdv                     -- EUF-CMA game

/-! ## Regressions (kernel evaluation) -/
#check @Store.Regress.leak_defeated    -- the relabelling attack has the same output in both worlds
#check @Store.Regress.leak_adv_zero
#check @Store.Regress.leak_run_reaches -- ... on a run that reaches the final store
#check @Store.Regress.honest_roundtrip -- an honest store/fetch round trip works

/-! ## Theorem 5.3 (CTA security) -/
#check @Store.cta_le_ideal             -- real ≤ ideal + forged entries (up-to-bad)
#check @Store.forged_le_euf            -- forged entries ≤ Σ EUF-CMA advantages (explicit forgers)
#check @Store.wrap_le_cca              -- wrapped category keys: (|ps|+1)(q+1) · IND-CCA2
#check @Store.cta_le_fake              -- the three together
#check @Store.simK                     -- the two-sided simulator over the ideal key module
#check @Store.simK_KB                  -- at most j·B challenge keys
#check @Store.simK_QB                  -- at most j·qLow fuel B oracle queries
#check @Store.ideal_le_cca             -- ideal experiment ≤ K·q · IND-CCA2 (explicit adversary)
#check @Store.ctaBound                 -- the bound: simulator + forgers + wrap adversaries
#check @Store.ChoiceOK                 -- the hypothesis on the adversary's choices (`Sim.Good`, …)
#check @Store.cta_le_cca               -- Theorem 5.3, reduction form
#check @Store.cta_negligible           -- asymptotic form
#check @Typing.good_of_typed           -- the type checker implies `Sim.Good`
#check @Store.cta_le_cca_typed         -- Theorem 5.3 with the type checker and a length-regular codec
#check @Store.Demo.high_le_cca         -- instance: a program computing on the secret in a toLabeled block

/-! ### The hypotheses are satisfiable -/
#check @Store.Example.hyps_satisfiable     -- all hypotheses of `cta_le_fake` hold together
#check @Store.Example.typed_satisfiable    -- all hypotheses of `cta_le_cca_typed` hold together
#check @Store.Example.prog_satisfiable     -- ... for the regression program

/-! ### IND-CCA2 is needed: IND-CPA does not suffice -/
#check @CpaVsCca.attack_wins           -- a scheme that leaks on a decryption query: CTA advantage 1
#check @CpaVsCca.attack_fails          -- decryption fixed: advantage 0
#check @CpaVsCca.attack_fails_reaches  -- ... on a run that reaches the final store
#check @CpaVsCca.leaky_not_cca         -- the leaky scheme loses the IND-CCA2 game
#check @CpaVsCca.fixed_cca_zero

/-! ## Theorem 5.4 (leveraged forgery) -/
#check @Forgery.lfRun                  -- the two-phase experiment
#check @Forgery.lfWinP                 -- a valid entry of `p`-integrity whose payload phase 1 never signed
#check @Forgery.lfK_le_euf_cca         -- ≤ K category keys: Σ EUF (category keys) + EUF (p's key) + CCA (wrap)
#check @Forgery.lfP_le_euf_cca         -- ... plus Pr[more than K keys]
#check @Forgery.empty_clause_invalid   -- entries with an empty integrity clause never open
#check @Forgery.Ex.forger_wins         -- non-vacuity: a win against a trivial signature scheme
#check @Forgery.Ex.forger_bound        -- ... which the bound accounts for
#check @Forgery.Ex.literal_win         -- the literal statement (a new labeled bitstring) is false
#check @Forgery.Ex.literal_no_forgery  -- ... although no payload is forged
#check @Forgery.Ex.hyps_satisfiable    -- all hypotheses of `lfK_le_euf_cca` hold together

/-! ## Axioms -/
#print axioms Store.cta_le_cca
#print axioms Store.cta_negligible
#print axioms Store.cta_le_cca_typed
#print axioms Store.Demo.high_le_cca
#print axioms Store.Example.hyps_satisfiable
#print axioms Store.Example.typed_satisfiable
#print axioms Store.Example.prog_satisfiable
#print axioms Store.Regress.leak_adv_zero
#print axioms CpaVsCca.attack_wins
#print axioms CpaVsCca.attack_fails
#print axioms Forgery.lfK_le_euf_cca
#print axioms Forgery.lfP_le_euf_cca
#print axioms Forgery.empty_clause_invalid
#print axioms Forgery.Ex.forger_bound
#print axioms Forgery.Ex.literal_win
#print axioms Forgery.Ex.hyps_satisfiable
