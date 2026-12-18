import Store
import NI

/-! # Bridge from the NI core to `Store.realStep` / `Store.runUntilLow` -/

namespace NI

/-! ## Bridge to `Store.realStep` / `Store.runUntilLow` -/

section Bridge
variable {Msg Sig PK SK : Type}
open Store

/-- A store redex passing its guard emits exactly one `putBits c l k`
    (after the `putCK`s of `serialize`), with the redex's label and key
    and version `versions k + 1`, where `c` serializes `(v, k, version)`. -/
theorem realStep_store (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (n : Nat) (ell : Label) (rc : Cfg Msg PK SK) {E : ECtx} {k v : Val} {l : Label}
    (hf : findRedex rc.cfg.term = some (E, .store (.val k) (.val (.labeled v l))))
    (hg : (labelLeDec rc.cfg.lcur ell && labelLeDec rc.cfg.lcur l) = true) :
    realStep cs codec n ell rc =
      Dist.bind (serialize cs codec n rc.ck l (v, k, rc.versions k + 1)) fun (c, ck', is) =>
        Dist.pure
          { cfg := ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val .unit))⟩,
            hist := rc.hist ++ is ++ [.putBits c l k],
            versions := fun k' => if k' = k then rc.versions k + 1 else rc.versions k',
            ck := ck' } := by
  simp only [realStep, hf, hg]; rfl

/-- The `LIOCfg` component of every outcome `rc'` of `Store.realStep`
    is `step` with the oracle `Store.fetchVal` of the store of `rc'`
    (which is the store of `rc` unless the step is a store, and then
    the oracle is not consulted); and a step in a non-low
    configuration changes nothing else. -/
theorem realStep_cfg (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (n : Nat) (ell : Label) (rc rc' : Cfg Msg PK SK)
    (h : rc' ∈ List.map Prod.fst (realStep cs codec n ell rc)) :
    rc'.cfg = step ell (fetchVal cs codec rc') rc.cfg ∧
      (labelLeDec rc.cfg.lcur ell = false →
        rc'.hist = rc.hist ∧ rc'.versions = rc.versions ∧ rc'.ck = rc.ck) := by
  have hFv : ∀ x : LIOCfg, fetchVal cs codec { rc with cfg := x } = fetchVal cs codec rc :=
    fun _ => rfl
  unfold realStep at h
  unfold step
  split at h
  · rename_i hf
    simp [Dist.pure] at h; subst h; simp [hf]
  · rename_i E r hf
    simp only [hf]
    split at h
    · split at h
      · rename_i hg
        rw [mem_bind_fst] at h
        obtain ⟨a, -, h⟩ := h
        simp [Dist.pure] at h; subst h
        simp at hg
        simp [redexStep, hg]
      · rename_i hg
        simp [Dist.pure] at h; subst h; simp [redexStep, hg]
    · split at h
      · rename_i hg
        simp [Dist.pure] at h; subst h; simp [redexStep, hg, hFv]
      · rename_i hg
        simp [Dist.pure] at h; subst h; simp [redexStep, hg]
    · rename_i h1 h2
      have e : ∀ F, redexStep ell F rc.cfg r = (pureStep ell rc.cfg r).map (·.1) := by
        intro F; unfold redexStep; split <;> simp_all
      simp only [e]
      cases hp : pureStep ell rc.cfg r with
      | none => simp [hp, Dist.pure] at h; subst h; simp
      | some p =>
          obtain ⟨c', α⟩ := p
          have := pureStep_skip hp; subst this
          simp [hp, Dist.pure] at h; subst h; simp

/-- The `LIOCfg` component of every outcome of `Store.runUntilLow` is
    `run` with the (fixed) oracle of the store, which the excursion
    leaves untouched. -/
theorem runUntilLow_cfg (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (n : Nat) (ell : Label) : ∀ (fuel : Nat) (rc rc' : Cfg Msg PK SK),
    rc' ∈ List.map Prod.fst (Store.runUntilLow cs codec n ell fuel rc) →
    rc'.cfg = run ell (fetchVal cs codec rc) fuel rc.cfg ∧
      rc'.hist = rc.hist ∧ rc'.versions = rc.versions ∧ rc'.ck = rc.ck := by
  intro fuel
  induction fuel with
  | zero => intro rc rc' h; simp [Store.runUntilLow, Dist.pure] at h; subst h; simp [run]
  | succ fuel ih =>
      intro rc rc' h
      unfold Store.runUntilLow at h
      split at h
      · rename_i hl
        simp [Dist.pure] at h; subst h; simp [run, hl]
      · rename_i hl
        simp at hl
        rw [mem_bind_fst] at h
        obtain ⟨mid, hm, h⟩ := h
        obtain ⟨hc, hrest⟩ := realStep_cfg cs codec n ell rc mid hm
        obtain ⟨h1, h2, h3⟩ := hrest hl
        obtain ⟨i1, i2, i3, i4⟩ := ih mid rc' h
        have hF : fetchVal cs codec mid = fetchVal cs codec rc := by
          funext k vd ld; simp [fetchVal, h1, h2, h3]
        rw [hc, hF] at i1
        exact ⟨by simp [run, hl, i1], i2.trans h1, i3.trans h2, i4.trans h3⟩

/-- **Layer-4 interface.**  One `Store.lowStep` after the strategy has
    moved: a `realStep` from `rc_i` to `mid_i`, then `runUntilLow` to
    `out_i`.  If the configurations are low-equivalent and well-formed,
    the two stores (after the first step) answer fetches alike, returns
    are typed, and both runs end low, then the final configurations are
    low-equivalent and well-formed, and the excursions left the stores
    untouched. -/
theorem lowStep_cfg_equiv (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (n : Nat) (ell : Label) {f0 f1 : Nat} {rc0 rc1 mid0 mid1 out0 out1 : Cfg Msg PK SK}
    (hm0 : mid0 ∈ List.map Prod.fst (realStep cs codec n ell rc0))
    (hm1 : mid1 ∈ List.map Prod.fst (realStep cs codec n ell rc1))
    (ho0 : out0 ∈ List.map Prod.fst (Store.runUntilLow cs codec n ell f0 mid0))
    (ho1 : out1 ∈ List.map Prod.fst (Store.runUntilLow cs codec n ell f1 mid1))
    (h : CfgEq ell rc0.cfg rc1.cfg) (s0 : spineOK ell rc0.cfg.term)
    (s1 : spineOK ell rc1.cfg.term)
    (hF : OracleEq ell (fetchVal cs codec mid0) (fetchVal cs codec mid1))
    (hT : RetTyped ell (fetchVal cs codec mid0) (fetchVal cs codec mid1) rc0.cfg rc1.cfg)
    (hl0 : labelLeDec out0.cfg.lcur ell = true) (hl1 : labelLeDec out1.cfg.lcur ell = true) :
    CfgEq ell out0.cfg out1.cfg ∧ spineOK ell out0.cfg.term ∧ spineOK ell out1.cfg.term ∧
      (out0.hist = mid0.hist ∧ out0.versions = mid0.versions ∧ out0.ck = mid0.ck) ∧
      (out1.hist = mid1.hist ∧ out1.versions = mid1.versions ∧ out1.ck = mid1.ck) := by
  obtain ⟨a0, b0⟩ := runUntilLow_cfg cs codec n ell f0 mid0 out0 ho0
  obtain ⟨a1, b1⟩ := runUntilLow_cfg cs codec n ell f1 mid1 out1 ho1
  rw [(realStep_cfg cs codec n ell rc0 mid0 hm0).1] at a0
  rw [(realStep_cfg cs codec n ell rc1 mid1 hm1).1] at a1
  rw [a0] at hl0 ⊢; rw [a1] at hl1 ⊢
  obtain ⟨e, t0, t1⟩ := lowStep_equiv hF hT h s0 s1 hl0 hl1
  exact ⟨e, t0, t1, b0, b1⟩

end Bridge

end NI
#print axioms NI.lowStep_cfg_equiv
