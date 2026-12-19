import KForgeryEx
import KExample
import KStoreTests

/-! # Category keys in the store (App. C.1.7): entry point

The store model with category-key entries in the untrusted store
(`KStore.lean`), and Theorem 5.3 over it, in reduction form: the CTA
advantage is at most the IND-CCA2 advantage of an explicit simulator
(stored data), plus the EUF-CMA advantages of explicit forgers
(adversary-written category-key entries), plus the IND-CCA2 advantages
of explicit wrap adversaries (wrapped category private keys).  See the
headers of the `K*.lean` files. -/

/-! ## The model -/
#check @KStore.fetchWith               -- fetch_ck: latest entry, unwrap, verify
#check @KStore.createCK                -- create_ck: generate, wrap for the members, sign
#check @KStore.initCK                  -- initialize_ck
#check @KStore.hReal                   -- the real key module
#check @KStore.ctaExp                  -- the CTA experiment
#check @KStore.typeOf                  -- structural type check of fetch

/-! ## Regressions (kernel evaluation) -/
#check @KStore.Regress.leak_defeated
#check @KStore.Regress.leak_adv_zero
#check @KStore.Regress.leak_run_reaches
#check @KStore.Regress.honest_roundtrip

/-! ## Theorem 5.3, the category-key part -/
#check @KStore.cta_le_ideal            -- real ≤ ideal + forged entries (up-to-bad)
#check @KStore.forged_le_euf           -- forged entries ≤ Σ EUF-CMA advantages (explicit forgers)
#check @KStore.wrap_le_cca             -- wrapped category keys: (|ps|+1)(q+1) · IND-CCA2 (explicit adversary)
#check @KStore.cta_le_fake             -- all three together
#check @KStore.Example.hyps_satisfiable


/-! ## Theorem 5.3, the last hop and the headline -/
#check @KStore.simK                    -- the two-sided simulator over the ideal key module
#check @KStore.simK_KB                 -- at most j·B challenge keys
#check @KStore.simK_QB                 -- at most j·qLow fuel B oracle queries
#check @KStore.kLow_rel                -- one low step: simulator ~ ideal experiment, B·|P'| fake wrappings
#check @KStore.ideal_le_cca            -- ideal experiment ≤ K·q · IND-CCA2 (explicit adversary)
#check @KStore.ctaBound                -- the bound: simulator + forgers + wrap adversaries
#check @KStore.cta_le_cca              -- Theorem 5.3, reduction form
#check @KStore.cta_negligible          -- asymptotic form
#check @KStore.ChoiceOK                -- the hypothesis on the adversary's choices
#check @KStore.GoodD                   -- ... including flat fetch defaults
#check @KStore.cta_le_cca_typed        -- with the type checker and a length-regular codec
#check @KStore.Example.typed_satisfiable   -- joint satisfiability of the final hypotheses
#check @KStore.Example.prog_satisfiable

#print axioms KStore.cta_le_fake
#print axioms KStore.ideal_le_cca
#print axioms KStore.cta_le_cca
#print axioms KStore.cta_negligible
#print axioms KStore.cta_le_cca_typed
#print axioms KStore.Example.hyps_satisfiable
#print axioms KStore.Example.typed_satisfiable
#print axioms KStore.Example.prog_satisfiable

/-! ## Theorem 5.4 (leveraged forgery) -/
#check @KForgery.lfK_le_euf_cca        -- forgery with ≤ K category keys ≤ Σ EUF (category keys) + EUF (p's key) + CCA (wrap)
#check @KForgery.lfP_le_euf_cca        -- … plus Pr[more than K keys]
#check @KForgery.empty_clause_invalid  -- entries with an empty integrity clause never open
#check @KForgery.Ex.forger_bound       -- non-vacuity
#check @KForgery.Ex.literal_win        -- the literal statement is false
#check @KForgery.Ex.hyps_satisfiable
#print axioms KForgery.lfK_le_euf_cca
