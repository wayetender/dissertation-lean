import KExample
import KStoreTests

/-! # Category keys in the store (App. C.1.7): entry point

The store model with category-key entries in the untrusted store
(`KStore.lean`), and the category-key part of Theorem 5.3 over it, in
reduction form.  See the headers of the `K*.lean` files. -/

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

#print axioms KStore.cta_le_fake
#print axioms KStore.Example.hyps_satisfiable
