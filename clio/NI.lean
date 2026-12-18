import Store

/-! # Deterministic noninterference core (DESIGN.md, Layer 4 foundation)

The deterministic part of the dissertation's Lemma 8 (preservation of
low equivalence) for the LIO fragment of the rebuilt store model.

* **Low equivalence.**  Values and terms reuse `valLowEquivC` /
  `termLowEquivC` of `CTAGame` (structural; `⟨v : l⟩ ≈ℓ ⟨v' : l⟩` needs
  `v ≈ℓ v'` when `C(l) ⊑ C(ℓ)` and only `valType v = valType v'`
  otherwise).  Configurations: `CfgEq` (equal label and clearance, terms
  `≈ℓ` or `Pending`).
* **Steps.**  `step ℓ F` is the `LIOCfg` projection of `Store.realStep`
  for a fetch oracle `F` (`realStep_cfg`), `run` that of
  `Store.runUntilLow` (`runUntilLow_cfg`).
* **Lock-step** (`redexStep_lockstep`, `sync_step`): low-equivalent
  configurations are both stuck, or step to low-equivalent ones, or
  both `unlabel` a confidentiality-high value.
* **High excursions** (`side_step`, `run_low_equiv_of_inv`,
  `lowStep_equiv`, `lowStep_cfg_equiv`): after such an `unlabel` each
  run stays confidentiality-high until the innermost `comp` frame
  saving a confidentiality-low label returns; when both runs are back,
  they are low-equivalent again.
* **Store/fetch redexes** (`store_redex_agree`, `fetch_redex_agree`,
  `realStep_store`): same label, low-equivalent key and payload.

Simplifications and explicit assumptions:
* "High" inside an excursion is *confidentiality*-high (`CHigh`); a
  configuration that is not `⊑ ℓ` only by integrity/availability keeps
  stepping in lock-step.  No hypothesis `lcur ⊑ ℓ` is needed for
  lock-step.
* Store and fetch are given events: a store returns `()` (its put is
  described by `realStep_store`), a fetch returns the oracle's value;
  the two oracles are assumed to agree up to `≈ℓ` (`OracleEq`, to be
  proved from the store relation in the next layer).
* Termination is not proved: the theorems assume both runs reach a low
  configuration within their fuel.
* `RetTyped` (typing, not proved): returns from `comp` frames in
  low-equivalent contexts, in confidentiality-high state, yield ground
  values of the same `valType`.  Without it an untyped excursion can
  return differently-typed (or non-ground) results.
* Well-formedness `spineOK` (preserved, `step_spine`; holds for
  `comp`-free programs, `spineOK_of_noComp`): `comp` nodes saving a
  confidentiality-low label occur only on the evaluation spine, so an
  excursion cannot forge an early return.
* Keys and payloads are related by `≈ℓ`, which is equality only for
  `flat` values (no nested labeled value). -/

namespace NI

/-- `CHigh ℓ l`: the confidentiality of `l` does not flow to `ℓ`. -/
def CHigh (ell l : Label) : Prop := ¬ confLe l.C ell.C

theorem CHigh.join_left {ell a : Label} (b : Label) (h : CHigh ell a) :
    CHigh ell (labelJoin a b) := fun hj => h (imp_trans hj (imp_and_left _ _))

theorem CHigh.of_le {ell a b : Label} (h : CHigh ell a) (hab : labelLeDec a b = true) :
    CHigh ell b := fun hb => h (imp_trans hb ((labelLeDec_iff a b).mp hab).1)

theorem CHigh.not_low {ell l : Label} (h : CHigh ell l) : labelLeDec l ell = false := by
  cases hd : labelLeDec l ell with
  | false => rfl
  | true => exact absurd ((labelLeDec_iff l ell).mp hd).1 h

/-- Every `comp` node of the term saves a confidentiality-high label. -/
def hiComp (ell : Label) : Term → Prop
  | .var _ | .getLabel | .getClearance | .labLit _ | .val _ => True
  | .lam t | .fix t | .ret t | .done t | .labelOf t | .unlabel t | .lowerClearance t =>
      hiComp ell t
  | .app a b | .bind a b | .label a b | .toLabeled a b | .store a b | .fetch a b
  | .joinOp a b | .meetOp a b => hiComp ell a ∧ hiComp ell b
  | .if_ a b c => hiComp ell a ∧ hiComp ell b ∧ hiComp ell c
  | .comp l1 _ _ t => CHigh ell l1 ∧ hiComp ell t

theorem hiComp_shift {ell : Label} {t : Term} (h : hiComp ell t) (c : Nat) :
    hiComp ell (Term.shift c t) := by
  induction t generalizing c <;> simp_all [hiComp, Term.shift]
  split <;> trivial

theorem hiComp_subst {ell : Label} {t s : Term} (n : Nat) (h : hiComp ell t)
    (hs : hiComp ell s) : hiComp ell (Term.subst t n s) := by
  induction t generalizing n s <;> simp_all [hiComp, Term.subst, hiComp_shift]
  repeat (split <;> try trivial)

theorem pureStep_skip {ell : Label} {c c' : LIOCfg} {r : Term} {α : Event}
    (h : pureStep ell c r = some (c', α)) : α = .skip := by
  unfold pureStep at h
  split at h <;> (try split at h) <;> simp_all

theorem pureStep_hi {ell : Label} {c c' : LIOCfg} {r : Term} {α : Event}
    (hr : hiComp ell r) (hc : CHigh ell c.lcur) (h : pureStep ell c r = some (c', α)) :
    hiComp ell c'.term ∧ CHigh ell c'.lcur := by
  unfold pureStep at h
  split at h <;> (try split at h) <;> simp_all [hiComp] <;> obtain ⟨rfl, -⟩ := h <;>
    simp_all [hiComp, hiComp_subst, CHigh.join_left]

/-- Context well-formedness: every stored term is `hiComp`; with
    `strict`, every `compC` frame also saves a confidentiality-high label. -/
def ctxOK (ell : Label) (strict : Bool) : ECtx → Prop
  | .hole => True
  | .appL E t | .bindL E t | .labelL E t | .toLabeledL E t | .storeL E t | .fetchL E t
  | .joinL E t | .meetL E t => ctxOK ell strict E ∧ hiComp ell t
  | .appR t E | .labelR t E | .storeR t E | .fetchR t E | .joinR t E | .meetR t E =>
      hiComp ell t ∧ ctxOK ell strict E
  | .ifC E t2 t3 => ctxOK ell strict E ∧ hiComp ell t2 ∧ hiComp ell t3
  | .labelOfC E | .unlabelC E | .lowerClearanceC E => ctxOK ell strict E
  | .compC l1 _ _ E => (strict = true → CHigh ell l1) ∧ ctxOK ell strict E

theorem hiComp_plug {ell : Label} {E : ECtx} {x : Term} :
    hiComp ell (plug E x) ↔ ctxOK ell true E ∧ hiComp ell x := by
  induction E <;> simp_all [plug, hiComp, ctxOK, and_assoc] <;>
    intro _ <;> constructor <;> intro h <;> simp_all

/-- Spine well-formedness: `comp` nodes saving a confidentiality-low
    label occur only along the evaluation spine. -/
def spineOK (ell : Label) : Term → Prop
  | .app a b | .label a b | .store a b | .fetch a b | .joinOp a b | .meetOp a b =>
      if isValue a then hiComp ell a ∧ spineOK ell b else spineOK ell a ∧ hiComp ell b
  | .bind a b | .toLabeled a b => spineOK ell a ∧ hiComp ell b
  | .if_ a b c => spineOK ell a ∧ hiComp ell b ∧ hiComp ell c
  | .labelOf t | .unlabel t | .lowerClearance t | .comp _ _ _ t => spineOK ell t
  | t => hiComp ell t

theorem hiComp.spine {ell : Label} {t : Term} (h : hiComp ell t) : spineOK ell t := by
  induction t <;> simp_all [hiComp, spineOK] <;> split <;> simp_all

theorem spineOK.value {ell : Label} {t : Term} (hv : isValue t = true) (h : spineOK ell t) :
    hiComp ell t := by
  cases t <;> simp_all [isValue, spineOK]

theorem spineOK_plug {ell : Label} {E : ECtx} {r : Term} (hok : E.ok = true)
    (hr : isValue r = false) :
    spineOK ell (plug E r) ↔ ctxOK ell false E ∧ spineOK ell r := by
  induction E <;>
    simp_all [plug, spineOK, ctxOK, ECtx.ok, isValue_plug_of_not_value, and_assoc] <;>
    intro _ <;> constructor <;> intro h <;> simp_all

theorem spineOK_plug_intro {ell : Label} {E : ECtx} {r : Term} (hok : E.ok = true)
    (hE : ctxOK ell false E) (hr : spineOK ell r) : spineOK ell (plug E r) := by
  induction E <;> simp only [plug, spineOK, ctxOK, ECtx.ok, Bool.and_eq_true] at * <;>
    (try (rename_i ih; have ih' := ih (by simp_all) (by simp_all))) <;> (try split) <;>
    simp_all [spineOK.value, hiComp.spine]

/-! ## The deterministic step with a fetch oracle -/

/-- A fetch oracle: the value `fetch k ⟨vd : ld⟩` reads from the store
    (`Store.fetchVal` for the store of the current run). -/
abbrev Oracle := Val → Val → Label → Val

/-- The step of a redex `r` in configuration `c`: a store emits its put
    (handled by the next layer) and returns `()`, a fetch returns the
    oracle's value at `ld`, every other redex is a `pureStep`. -/
def redexStep (ell : Label) (F : Oracle) (c : LIOCfg) : Term → Option LIOCfg
  | .store (.val _) (.val (.labeled _ l)) =>
      if labelLeDec c.lcur ell && labelLeDec c.lcur l then
        some ⟨c.lcur, c.lclr, .ret (.val .unit)⟩ else none
  | .fetch (.val k) (.val (.labeled vd ld)) =>
      if impDec ell.A ld.A then
        some ⟨c.lcur, c.lclr, .ret (.val (.labeled (F k vd ld) ld))⟩ else none
  | r => (pureStep ell c r).map (·.1)

/-- One step of a configuration (the `LIOCfg` projection of
    `Store.realStep`); a stuck configuration idles. -/
def step (ell : Label) (F : Oracle) (c : LIOCfg) : LIOCfg :=
  match findRedex c.term with
  | none => c
  | some (E, r) =>
      match redexStep ell F c r with
      | none => c
      | some c' => ⟨c'.lcur, c'.lclr, plug E c'.term⟩

theorem redexStep_hi {ell : Label} {F : Oracle} {c c' : LIOCfg} {r : Term}
    (hr : hiComp ell r) (hc : CHigh ell c.lcur) (h : redexStep ell F c r = some c') :
    hiComp ell c'.term ∧ CHigh ell c'.lcur := by
  unfold redexStep at h
  split at h
  · split at h <;> simp_all [hiComp]; subst h; simp_all [hiComp]
  · split at h <;> simp_all [hiComp]; subst h; simp_all [hiComp]
  · cases hp : pureStep ell c r with
    | none => simp [hp] at h
    | some p => simp [hp] at h; subst h; exact pureStep_hi hr hc hp

@[simp] theorem isValue_lam (t : Term) : isValue (.lam t) = true := rfl
@[simp] theorem isValue_labLit (l : Label) : isValue (.labLit l) = true := rfl
@[simp] theorem isValue_done (t : Term) : isValue (.done t) = true := rfl
@[simp] theorem isValue_val (v : Val) : isValue (.val v) = true := rfl

theorem pureStep_spine {ell : Label} {c c' : LIOCfg} {r : Term} {α : Event}
    (hr : spineOK ell r) (h : pureStep ell c r = some (c', α)) : spineOK ell c'.term := by
  unfold pureStep at h
  split at h <;> (try split at h) <;> simp_all [spineOK, hiComp] <;>
    obtain ⟨rfl, -⟩ := h <;>
    simp_all [spineOK, hiComp, hiComp.spine, hiComp_subst, spineOK.value] <;>
    first
    | exact hiComp.spine (hiComp_subst 0 hr.1 (spineOK.value ‹_› hr.2))
    | (split <;> simp_all [hiComp.spine, spineOK.value])

theorem redexStep_spine {ell : Label} {F : Oracle} {c c' : LIOCfg} {r : Term}
    (hr : spineOK ell r) (h : redexStep ell F c r = some c') : spineOK ell c'.term := by
  unfold redexStep at h
  split at h
  · split at h <;> simp_all [hiComp]; subst h; simp_all [spineOK, hiComp]
  · split at h <;> simp_all [hiComp]; subst h; simp_all [spineOK, hiComp]
  · cases hp : pureStep ell c r with
    | none => simp [hp] at h
    | some p => simp [hp] at h; subst h; exact pureStep_spine hr hp

theorem redexStep_nonvalue {ell : Label} {F : Oracle} {c c' : LIOCfg} {r : Term}
    (h : redexStep ell F c r = some c') : isValue r = false := by
  cases r <;> simp_all [redexStep, pureStep, isValue]

/-- `step` preserves spine well-formedness. -/
theorem step_spine {ell : Label} {F : Oracle} {c : LIOCfg} (h : spineOK ell c.term) :
    spineOK ell (step ell F c).term := by
  unfold step
  split
  · exact h
  · rename_i E r hf
    split
    · exact h
    · rename_i c' hs
      have hok := findRedex_ok hf
      rw [← findRedex_plug hf, spineOK_plug hok (redexStep_nonvalue hs)] at h
      exact spineOK_plug_intro hok h.1 (redexStep_spine h.2 hs)

/-! ## Lock-step: low-equivalent redexes step alike -/

/-- Two oracles agree up to `≈ℓ` (the store relation of the next layer):
    low-equivalent keys and defaults read low-equivalent labeled values. -/
def OracleEq (ell : Label) (F0 F1 : Oracle) : Prop :=
  ∀ k k' vd vd' ld, valLowEquivC ell k k' →
    valLowEquivC ell (.labeled vd ld) (.labeled vd' ld) →
    valLowEquivC ell (.labeled (F0 k vd ld) ld) (.labeled (F1 k' vd' ld) ld)

/-- The joint outcome of stepping two low-equivalent redexes: both
    stuck; both step to equal labels and low-equivalent terms; or both
    `unlabel` a confidentiality-high value (`raise`). -/
inductive Out (ell : Label) (c0 c1 : LIOCfg) : Option LIOCfg → Option LIOCfg → Prop
  | stuck : Out ell c0 c1 none none
  | sync {d0 d1 : LIOCfg} (hl : d0.lcur = d1.lcur) (hc : d0.lclr = d1.lclr)
      (ht : termLowEquivC ell d0.term d1.term) : Out ell c0 c1 (some d0) (some d1)
  | raise {v v' : Val} {l : Label} (hl : CHigh ell l) :
      Out ell c0 c1 (some ⟨labelJoin c0.lcur l, c0.lclr, .ret (.val v)⟩)
        (some ⟨labelJoin c1.lcur l, c1.lclr, .ret (.val v')⟩)

local macro "stk" : tactic => `(tactic| (simp [redexStep, pureStep]; exact Out.stuck))

/-- **Lock-step for redexes.**  In configurations with equal labels,
    low-equivalent redexes are both stuck, or step to equal labels and
    low-equivalent terms, or both unlabel a confidentiality-high value
    (raising the current label by the same join). -/
theorem redexStep_lockstep {ell : Label} {F0 F1 : Oracle} (hF : OracleEq ell F0 F1)
    {c0 c1 : LIOCfg} (hl : c0.lcur = c1.lcur) (hc : c0.lclr = c1.lclr) {r r' : Term}
    (hr : termLowEquivC ell r r') :
    Out ell c0 c1 (redexStep ell F0 c0 r) (redexStep ell F1 c1 r') := by
  cases hr with
  | var => stk
  | lam _ => stk
  | done _ => stk
  | labLit => stk
  | val _ => stk
  | app h1 h2 =>
      cases h1 with
      | lam h =>
          rename_i t2 t2' _ _
          by_cases hv : isValue t2' = true <;>
            simp [redexStep, pureStep, termLowEquivC_isValue h2, hv]
          · exact .sync hl hc (termLowEquivC_subst ell 0 h h2)
          · exact .stuck
      | _ => stk
  | fix h =>
      cases h with
      | lam h =>
          simp [redexStep, pureStep]
          exact .sync hl hc (termLowEquivC_subst ell 0 h (.fix (.lam h)))
      | _ => stk
  | if_ h1 h2 h3 =>
      cases h1 with
      | val hv =>
          cases hv with
          | bool =>
              rename_i b
              cases b <;> simp [redexStep, pureStep]
              · exact .sync hl hc h3
              · exact .sync hl hc h2
          | _ => stk
      | _ => stk
  | ret h =>
      rename_i t t'
      by_cases hv : isValue t' = true <;>
        simp [redexStep, pureStep, termLowEquivC_isValue h, hv]
      · exact .sync hl hc (.done h)
      · exact .stuck
  | bind h1 h2 =>
      cases h1 with
      | done h => simp [redexStep, pureStep]; exact .sync hl hc (.app h2 h)
      | _ => stk
  | label h1 h2 =>
      cases h1 with
      | labLit =>
          cases h2 with
          | val hv =>
              rename_i l1 _ _
              by_cases hg : (labelLeDec c1.lcur l1 && labelLeDec l1 c1.lclr) = true <;>
                simp [redexStep, pureStep, hl, hc, hg]
              · exact .sync rfl rfl (.ret (.val (valLowEquivC_labeled hv)))
              · exact .stuck
          | _ => stk
      | _ => stk
  | labelOf h =>
      cases h with
      | val hv =>
          cases hv with
          | labeled _ _ => simp [redexStep, pureStep]; exact .sync hl hc (.ret .labLit)
          | _ => stk
      | _ => stk
  | unlabel h =>
      cases h with
      | val hv =>
          cases hv with
          | labeled hLow hTy =>
              rename_i v v' l
              by_cases hg : labelLeDec (labelJoin c1.lcur l) c1.lclr = true <;>
                simp [redexStep, pureStep, hl, hc, hg]
              · by_cases hC : confLe l.C ell.C
                · exact .sync rfl rfl (.ret (.val (hLow hC)))
                · have := @Out.raise ell c0 c1 v v' l hC
                  rwa [hl, hc] at this
              · exact .stuck
          | _ => stk
      | _ => stk
  | getLabel => simp [redexStep, pureStep]; exact .sync hl hc (by rw [hl]; exact .ret .labLit)
  | getClearance =>
      simp [redexStep, pureStep]; exact .sync hl hc (by rw [hc]; exact .ret .labLit)
  | lowerClearance h =>
      cases h with
      | labLit =>
          rename_i l1
          by_cases hg : (labelLeDec c1.lcur l1 && labelLeDec l1 c1.lclr) = true <;>
            simp [redexStep, pureStep, hl, hc, hg]
          · exact .sync rfl rfl (.ret (.val .unit))
          · exact .stuck
      | _ => stk
  | toLabeled h1 h2 =>
      cases h1 with
      | labLit =>
          rename_i l1
          by_cases hg : (labelLeDec c1.lcur l1 && labelLeDec l1 c1.lclr) = true <;>
            simp [redexStep, pureStep, hl, hc, hg]
          · exact .sync rfl rfl (.comp h2)
          · exact .stuck
      | _ => stk
  | comp h =>
      cases h with
      | done h =>
          rename_i l1 l3 l2 _ _
          by_cases hg : labelLeDec c1.lcur l2 = true <;> simp [redexStep, pureStep, hl, hg]
          · exact .sync rfl rfl (.label .labLit h)
          · exact .stuck
      | _ => stk
  | store h1 h2 =>
      cases h1 with
      | val hk =>
          cases h2 with
          | val hv =>
              cases hv with
              | labeled hLow hTy =>
                  rename_i l
                  by_cases hg : (labelLeDec c1.lcur ell && labelLeDec c1.lcur l) = true <;>
                    simp [redexStep, hl, hc, hg]
                  · exact .sync rfl rfl (.ret (.val .unit))
                  · exact .stuck
              | _ => stk
          | _ => stk
      | _ => stk
  | fetch h1 h2 =>
      cases h1 with
      | val hk =>
          cases h2 with
          | val hv =>
              cases hv with
              | labeled hLow hTy =>
                  rename_i ld
                  by_cases hg : impDec ell.A ld.A = true <;> simp [redexStep, hl, hc, hg]
                  · exact .sync rfl rfl (.ret (.val (hF _ _ _ _ _ hk (.labeled hLow hTy))))
                  · exact .stuck
              | _ => stk
          | _ => stk
      | _ => stk
  | joinOp h1 h2 =>
      cases h1 with
      | labLit =>
          cases h2 with
          | labLit => simp [redexStep, pureStep]; exact .sync hl hc .labLit
          | _ => stk
      | _ => stk
  | meetOp h1 h2 =>
      cases h1 with
      | labLit =>
          cases h2 with
          | labLit => simp [redexStep, pureStep]; exact .sync hl hc .labLit
          | _ => stk
      | _ => stk

/-! ## Low equivalence of configurations -/

/-- A returned confidentiality-high `toLabeled` block about to be
    labeled: the results may differ, but have the same type. -/
inductive Pending (ell : Label) : Term → Term → Prop
  | mk {E E' : ECtx} {l2 : Label} {v v' : Val} (hE : ctxLowEquivC ell E E')
      (hok : E.ok = true) (hok' : E'.ok = true) (hl : CHigh ell l2)
      (hty : valType v = valType v') :
      Pending ell (plug E (.label (.labLit l2) (.val v))) (plug E' (.label (.labLit l2) (.val v')))

/-- Low equivalence `≈ℓ` of terms: structural (`termLowEquivC`), or pending. -/
def TermEq (ell : Label) (t t' : Term) : Prop := termLowEquivC ell t t' ∨ Pending ell t t'

/-- Low equivalence `≈ℓ` of configurations: equal current label and
    clearance, low-equivalent terms. -/
structure CfgEq (ell : Label) (c0 c1 : LIOCfg) : Prop where
  lcur : c0.lcur = c1.lcur
  lclr : c0.lclr = c1.lclr
  term : TermEq ell c0.term c1.term

local macro "wrap" ih:ident f:term : tactic => `(tactic| (
  simp only [ECtx.ok, ctxOK, Bool.and_eq_true] at *
  rcases $ih (by simp_all) (by simp_all) (by simp_all) (by simp_all) with
    ⟨a, b⟩ | ⟨E1, E1', l1, l3, l2, E2, E2', e1, e2, hc, o, o', w, w', s, s'⟩
  · left; simp_all
  · right
    subst e1 e2
    refine ⟨_, _, l1, l3, l2, E2, E2', ?_, ?_, $f hc, ?_⟩
    · rfl
    · rfl
    · simp_all [ECtx.ok, ctxOK]))

set_option maxHeartbeats 2000000 in
/-- Split two low-equivalent contexts at their innermost `compC` frame
    saving a confidentiality-low label (if any). -/
theorem ctx_split {ell : Label} {E E' : ECtx} (h : ctxLowEquivC ell E E')
    (hok : E.ok = true) (hok' : E'.ok = true) (hw : ctxOK ell false E)
    (hw' : ctxOK ell false E') :
    (ctxOK ell true E ∧ ctxOK ell true E') ∨
    ∃ E1 E1' l1 l3 l2 E2 E2', E = ECtx.comp E1 (.compC l1 l3 l2 E2) ∧
      E' = ECtx.comp E1' (.compC l1 l3 l2 E2') ∧ ctxLowEquivC ell E1 E1' ∧
      E1.ok = true ∧ E1'.ok = true ∧ ctxOK ell false E1 ∧ ctxOK ell false E1' ∧
      ctxOK ell true E2 ∧ ctxOK ell true E2' := by
  induction h with
  | hole => exact .inl ⟨trivial, trivial⟩
  | appL _ ht ih => wrap ih (fun hc => .appL hc ht)
  | appR hv _ ih => wrap ih (fun hc => .appR hv hc)
  | ifC _ h2 h3 ih => wrap ih (fun hc => .ifC hc h2 h3)
  | bindL _ ht ih => wrap ih (fun hc => .bindL hc ht)
  | labelL _ ht ih => wrap ih (fun hc => .labelL hc ht)
  | labelR hv _ ih => wrap ih (fun hc => .labelR hv hc)
  | labelOfC _ ih => wrap ih (fun hc => .labelOfC hc)
  | unlabelC _ ih => wrap ih (fun hc => .unlabelC hc)
  | lowerClearanceC _ ih => wrap ih (fun hc => .lowerClearanceC hc)
  | toLabeledL _ ht ih => wrap ih (fun hc => .toLabeledL hc ht)
  | storeL _ ht ih => wrap ih (fun hc => .storeL hc ht)
  | storeR hv _ ih => wrap ih (fun hc => .storeR hv hc)
  | fetchL _ ht ih => wrap ih (fun hc => .fetchL hc ht)
  | fetchR hv _ ih => wrap ih (fun hc => .fetchR hv hc)
  | joinL _ ht ih => wrap ih (fun hc => .joinL hc ht)
  | joinR hv _ ih => wrap ih (fun hc => .joinR hv hc)
  | meetL _ ht ih => wrap ih (fun hc => .meetL hc ht)
  | meetR hv _ ih => wrap ih (fun hc => .meetR hv hc)
  | compC hE ih =>
      rename_i l1 l3 l2 E0 E0'
      simp only [ECtx.ok, ctxOK] at hok hok' hw hw'
      rcases ih hok hok' hw.2 hw'.2 with
        ⟨a, b⟩ | ⟨E1, E1', m1, m3, m2, E2, E2', rfl, rfl, hc, o, o', w, w', s, s'⟩
      · by_cases hh : CHigh ell l1
        · exact .inl ⟨⟨fun _ => hh, a⟩, ⟨fun _ => hh, b⟩⟩
        · exact .inr ⟨.hole, .hole, l1, l3, l2, _, _, rfl, rfl, .hole, rfl, rfl, trivial,
            trivial, a, b⟩
      · exact .inr ⟨.compC l1 l3 l2 E1, .compC l1 l3 l2 E1', m1, m3, m2, E2, E2', rfl, rfl,
          .compC hc, o, o', ⟨by simp, w⟩, ⟨by simp, w'⟩, s, s'⟩

/-! ## Runs, high excursions and the main theorem -/

/-- `n` steps. -/
def iter (ell : Label) (F : Oracle) : Nat → LIOCfg → LIOCfg
  | 0, c => c
  | n + 1, c => iter ell F n (step ell F c)

theorem iter_succ (ell : Label) (F : Oracle) (n : Nat) (c : LIOCfg) :
    iter ell F (n + 1) c = step ell F (iter ell F n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ _ ih => exact ih (step ell F c)

/-- Step until the current label flows to `ℓ` or the fuel runs out (the
    `LIOCfg` projection of `Store.runUntilLow`). -/
def run (ell : Label) (F : Oracle) : Nat → LIOCfg → LIOCfg
  | 0, c => c
  | n + 1, c => if labelLeDec c.lcur ell then c else run ell F n (step ell F c)

theorem run_low {ell : Label} {F : Oracle} {c : LIOCfg} (n : Nat)
    (h : labelLeDec c.lcur ell = true) : run ell F n c = c := by
  cases n <;> simp [run, h]

theorem run_not_low {ell : Label} {F : Oracle} {c : LIOCfg} {n : Nat}
    (h : ¬ labelLeDec c.lcur ell = true) (hr : labelLeDec (run ell F n c).lcur ell = true) :
    ∃ m, n = m + 1 ∧ run ell F n c = run ell F m (step ell F c) := by
  cases n with
  | zero => exact absurd hr h
  | succ m => exact ⟨m, rfl, by simp [run, h]⟩

/-- **Typed returns** (the explicit typing assumption): whenever the two
    runs return, in confidentiality-high state, from `comp` frames in
    low-equivalent contexts, both results are ground values of the same
    type. -/
def RetTyped (ell : Label) (F0 F1 : Oracle) (o0 o1 : LIOCfg) : Prop :=
  ∀ i j E E' l1 l3 l2 w0 w1, ctxLowEquivC ell E E' →
    CHigh ell (iter ell F0 i o0).lcur → CHigh ell (iter ell F1 j o1).lcur →
    (iter ell F0 i o0).term = plug E (.comp l1 l3 l2 (.done w0)) →
    (iter ell F1 j o1).term = plug E' (.comp l1 l3 l2 (.done w1)) →
    ∃ v0 v1, w0 = .val v0 ∧ w1 = .val v1 ∧ valType v0 = valType v1

/-- One run during a high excursion below the frame `E[comp l1 l3 l2 □]`:
    still inside it (confidentiality-high, arbitrary `hiComp` body), or
    just returned from it (label and clearance restored, result pending). -/
def Side (ell : Label) (F : Oracle) (o : LIOCfg) (E : ECtx) (l1 l3 l2 : Label)
    (c : LIOCfg) : Prop :=
  (CHigh ell c.lcur ∧ ∃ u, c.term = plug E (.comp l1 l3 l2 u) ∧ hiComp ell u) ∨
  (∃ w i, c = ⟨l1, l3, plug E (.label (.labLit l2) w)⟩ ∧ CHigh ell l2 ∧
    CHigh ell (iter ell F i o).lcur ∧ (iter ell F i o).term = plug E (.comp l1 l3 l2 (.done w)))

/-- **High excursion, one run.**  A step inside the frame stays inside
    (confidentiality-high throughout), or returns from it, restoring
    the saved label and clearance. -/
theorem side_step {ell : Label} {F : Oracle} {o c : LIOCfg} {E : ECtx} {l1 l3 l2 : Label}
    {u : Term} {k : Nat} (hok : E.ok = true) (hk : c = iter ell F k o)
    (hc : CHigh ell c.lcur) (hu : c.term = plug E (.comp l1 l3 l2 u)) (hh : hiComp ell u) :
    Side ell F o E l1 l3 l2 (step ell F c) := by
  by_cases hd : ∃ w, u = .done w
  · obtain ⟨w, rfl⟩ := hd
    have hf : findRedex c.term = some (E, .comp l1 l3 l2 (.done w)) := by
      rw [hu]; exact findRedex_plug_redex rfl hok
    by_cases hg : labelLeDec c.lcur l2 = true
    · have e : step ell F c = ⟨l1, l3, plug E (.label (.labLit l2) w)⟩ := by
        simp [step, hf, redexStep, pureStep, hg]
      rw [e]
      exact Or.inr ⟨w, k, rfl, hc.of_le hg, hk ▸ hc, hk ▸ hu⟩
    · have e : step ell F c = c := by simp [step, hf, redexStep, pureStep, hg]
      rw [e]; exact Or.inl ⟨hc, _, hu, hh⟩
  · have hnr : isRedex (.comp l1 l3 l2 u) = false :=
      isRedex_comp_not_done (fun v hv => hd ⟨v, hv⟩)
    have hf : findRedex c.term =
        (findRedex u).map fun p => (ECtx.comp E (.compC l1 l3 l2 p.1), p.2) := by
      rw [hu, findRedex_plug_nonvalue (r := .comp l1 l3 l2 u) rfl hok]
      have : findRedex (.comp l1 l3 l2 u) =
          (findRedex u).map fun p => (.compC l1 l3 l2 p.1, p.2) := by
        simp only [findRedex, hnr, findRedexInner]; rfl
      rw [this]; cases findRedex u <;> simp [ECtx.comp]
    cases hfu : findRedex u with
    | none =>
        have e : step ell F c = c := by simp [step, hf, hfu]
        rw [e]; exact Or.inl ⟨hc, _, hu, hh⟩
    | some p =>
        obtain ⟨Ei, r⟩ := p
        cases hs : redexStep ell F c r with
        | none =>
            have e : step ell F c = c := by simp [step, hf, hfu, hs]
            rw [e]; exact Or.inl ⟨hc, _, hu, hh⟩
        | some c' =>
            have e : step ell F c =
                ⟨c'.lcur, c'.lclr, plug E (.comp l1 l3 l2 (plug Ei c'.term))⟩ := by
              simp [step, hf, hfu, hs, plug_comp, plug]
            have hh' := hiComp_plug.mp (findRedex_plug hfu ▸ hh)
            obtain ⟨h1, h2⟩ := redexStep_hi hh'.2 hc hs
            rw [e]; exact Or.inl ⟨h2, _, rfl, hiComp_plug.mpr ⟨hh'.1, h1⟩⟩

/-- A confidentiality-high configuration all of whose `comp` frames save
    high labels stays so forever: it never returns to low. -/
theorem dead_step {ell : Label} {F : Oracle} {c : LIOCfg} (hh : hiComp ell c.term)
    (hc : CHigh ell c.lcur) :
    hiComp ell (step ell F c).term ∧ CHigh ell (step ell F c).lcur := by
  unfold step
  split
  · exact ⟨hh, hc⟩
  · rename_i E r hf
    split
    · exact ⟨hh, hc⟩
    · rename_i c' hs
      have hh' := hiComp_plug.mp (findRedex_plug hf ▸ hh)
      obtain ⟨h1, h2⟩ := redexStep_hi hh'.2 hc hs
      exact ⟨hiComp_plug.mpr ⟨hh'.1, h1⟩, h2⟩

/-- The relation maintained between the two runs: `sync` (low
    equivalent, stepping in lock-step), `async` (both in, or back from,
    a high excursion below low-equivalent frames) or `dead` (the first
    run can never return to low). -/
inductive Inv (ell : Label) (F0 F1 : Oracle) (o0 o1 : LIOCfg) : LIOCfg → LIOCfg → Prop
  | sync {c0 c1 : LIOCfg} (h : CfgEq ell c0 c1) (s0 : spineOK ell c0.term)
      (s1 : spineOK ell c1.term) : Inv ell F0 F1 o0 o1 c0 c1
  | async {c0 c1 : LIOCfg} {E E' : ECtx} {l1 l3 l2 : Label} (hE : ctxLowEquivC ell E E')
      (ok : E.ok = true) (ok' : E'.ok = true) (w : ctxOK ell false E)
      (w' : ctxOK ell false E') (h0 : Side ell F0 o0 E l1 l3 l2 c0)
      (h1 : Side ell F1 o1 E' l1 l3 l2 c1) : Inv ell F0 F1 o0 o1 c0 c1
  | dead {c0 c1 : LIOCfg} (hh : hiComp ell c0.term) (hc : CHigh ell c0.lcur) :
      Inv ell F0 F1 o0 o1 c0 c1

/-- A pending pair labels its results in lock-step. -/
theorem pending_step {ell : Label} {F0 F1 : Oracle} {c0 c1 : LIOCfg} (h : CfgEq ell c0 c1)
    (hp : Pending ell c0.term c1.term) : CfgEq ell (step ell F0 c0) (step ell F1 c1) := by
  obtain ⟨a0, b0, t0⟩ := c0
  obtain ⟨a1, b1, t1⟩ := c1
  obtain ⟨hl, hc, -⟩ := h
  simp only at hl hc hp
  subst hl hc
  cases hp with
  | mk hE hok hok' hl hty =>
      rename_i E E' l2 v v'
      by_cases hg : (labelLeDec a0 l2 && labelLeDec l2 b0) = true
      · have e0 : step ell F0 ⟨a0, b0, plug E (.label (.labLit l2) (.val v))⟩ =
            ⟨a0, b0, plug E (.ret (.val (.labeled v l2)))⟩ := by
          simp [step, findRedex_plug_redex (r := .label (.labLit l2) (.val v)) rfl hok,
            redexStep, pureStep, hg]
        have e1 : step ell F1 ⟨a0, b0, plug E' (.label (.labLit l2) (.val v'))⟩ =
            ⟨a0, b0, plug E' (.ret (.val (.labeled v' l2)))⟩ := by
          simp [step, findRedex_plug_redex (r := .label (.labLit l2) (.val v')) rfl hok',
            redexStep, pureStep, hg]
        rw [e0, e1]
        exact ⟨rfl, rfl, .inl (plug_congr _ _ hE
          (.ret (.val (.labeled (fun h => absurd h hl) hty))))⟩
      · have e0 : step ell F0 ⟨a0, b0, plug E (.label (.labLit l2) (.val v))⟩ =
            ⟨a0, b0, plug E (.label (.labLit l2) (.val v))⟩ := by
          simp [step, findRedex_plug_redex (r := .label (.labLit l2) (.val v)) rfl hok,
            redexStep, pureStep, hg]
        have e1 : step ell F1 ⟨a0, b0, plug E' (.label (.labLit l2) (.val v'))⟩ =
            ⟨a0, b0, plug E' (.label (.labLit l2) (.val v'))⟩ := by
          simp [step, findRedex_plug_redex (r := .label (.labLit l2) (.val v')) rfl hok',
            redexStep, pureStep, hg]
        rw [e0, e1]
        exact ⟨rfl, rfl, .inr (.mk hE hok hok' hl hty)⟩

/-- **Preservation of low equivalence by one step (Lemma 8,
    deterministic part).**  Low-equivalent well-formed configurations
    step, in lock-step, to low-equivalent configurations (`sync`, which
    includes both being stuck), unless both `unlabel` a
    confidentiality-high value and enter a high excursion (`async`, or
    `dead` when no frame can ever restore a low label). -/
theorem sync_step {ell : Label} {F0 F1 : Oracle} (hF : OracleEq ell F0 F1) (o0 o1 : LIOCfg)
    {c0 c1 : LIOCfg} (h : CfgEq ell c0 c1) (s0 : spineOK ell c0.term)
    (s1 : spineOK ell c1.term) : Inv ell F0 F1 o0 o1 (step ell F0 c0) (step ell F1 c1) := by
  rcases h.term with ht | hp
  · have ha := findRedex_agree ht
    generalize hf0 : findRedex c0.term = f0 at ha
    generalize hf1 : findRedex c1.term = f1 at ha
    cases ha with
    | none =>
        have e0 : step ell F0 c0 = c0 := by simp [step, hf0]
        have e1 : step ell F1 c1 = c1 := by simp [step, hf1]
        rw [e0, e1]; exact .sync h s0 s1
    | some hE hr =>
        rename_i E E' r r'
        have ho := redexStep_lockstep hF h.lcur h.lclr hr
        generalize hs0 : redexStep ell F0 c0 r = a0 at ho
        generalize hs1 : redexStep ell F1 c1 r' = a1 at ho
        cases ho with
        | stuck =>
            have e0 : step ell F0 c0 = c0 := by simp [step, hf0, hs0]
            have e1 : step ell F1 c1 = c1 := by simp [step, hf1, hs1]
            rw [e0, e1]; exact .sync h s0 s1
        | sync hl hc ht' =>
            rename_i d0 d1
            have e0 : step ell F0 c0 = ⟨d0.lcur, d0.lclr, plug E d0.term⟩ := by
              simp [step, hf0, hs0]
            have e1 : step ell F1 c1 = ⟨d1.lcur, d1.lclr, plug E' d1.term⟩ := by
              simp [step, hf1, hs1]
            refine .sync ?_ (step_spine s0) (step_spine s1)
            rw [e0, e1]; exact ⟨hl, hc, .inl (plug_congr _ _ hE ht')⟩
        | raise hl =>
            rename_i v v' l
            have e0 : step ell F0 c0 =
                ⟨labelJoin c0.lcur l, c0.lclr, plug E (.ret (.val v))⟩ := by
              simp [step, hf0, hs0]
            have e1 : step ell F1 c1 =
                ⟨labelJoin c1.lcur l, c1.lclr, plug E' (.ret (.val v'))⟩ := by
              simp [step, hf1, hs1]
            have ok0 := findRedex_ok hf0
            have ok1 := findRedex_ok hf1
            rw [← findRedex_plug hf0, spineOK_plug ok0 (redexStep_nonvalue hs0)] at s0
            rw [← findRedex_plug hf1, spineOK_plug ok1 (redexStep_nonvalue hs1)] at s1
            rw [e0, e1]
            rcases ctx_split hE ok0 ok1 s0.1 s1.1 with
              ⟨a, _⟩ | ⟨E1, E1', l1, l3, l2, E2, E2', rfl, rfl, hc, o, o', w, w', s, s'⟩
            · exact .dead (hiComp_plug.mpr ⟨a, by simp [hiComp]⟩) (not_confLe_join hl)
            · exact .async (l1 := l1) (l3 := l3) (l2 := l2) hc o o' w w'
                (.inl ⟨not_confLe_join hl, plug E2 (.ret (.val v)), by simp [plug_comp, plug],
                  hiComp_plug.mpr ⟨s, by simp [hiComp]⟩⟩)
                (.inl ⟨not_confLe_join hl, plug E2' (.ret (.val v')), by simp [plug_comp, plug],
                  hiComp_plug.mpr ⟨s', by simp [hiComp]⟩⟩)
  · exact .sync (pending_step h hp) (step_spine s0) (step_spine s1)

/-- Both runs are back from the excursion: by `RetTyped` they are low
    equivalent (pending) and well-formed again. -/
theorem exited_sync {ell : Label} {F0 F1 : Oracle} {o0 o1 c0 c1 : LIOCfg} {E E' : ECtx}
    {l1 l3 l2 : Label} (hT : RetTyped ell F0 F1 o0 o1) (hE : ctxLowEquivC ell E E')
    (ok : E.ok = true) (ok' : E'.ok = true) (w : ctxOK ell false E) (w' : ctxOK ell false E')
    (h0 : ∃ w i, c0 = ⟨l1, l3, plug E (.label (.labLit l2) w)⟩ ∧ CHigh ell l2 ∧
      CHigh ell (iter ell F0 i o0).lcur ∧
      (iter ell F0 i o0).term = plug E (.comp l1 l3 l2 (.done w)))
    (h1 : ∃ w i, c1 = ⟨l1, l3, plug E' (.label (.labLit l2) w)⟩ ∧ CHigh ell l2 ∧
      CHigh ell (iter ell F1 i o1).lcur ∧
      (iter ell F1 i o1).term = plug E' (.comp l1 l3 l2 (.done w))) :
    CfgEq ell c0 c1 ∧ spineOK ell c0.term ∧ spineOK ell c1.term := by
  obtain ⟨w0, i, rfl, hl, hc0, ht0⟩ := h0
  obtain ⟨w1, j, rfl, -, hc1, ht1⟩ := h1
  obtain ⟨v0, v1, rfl, rfl, hty⟩ := hT i j E E' l1 l3 l2 w0 w1 hE hc0 hc1 ht0 ht1
  exact ⟨⟨rfl, rfl, .inr (.mk hE ok ok' hl hty)⟩,
    spineOK_plug_intro ok w (by simp [spineOK, hiComp]),
    spineOK_plug_intro ok' w' (by simp [spineOK, hiComp])⟩

/-- **High excursions return to low-equivalent configurations**
    (general form).  From any pair on the two runs related by `Inv`
    (in particular after a step that raised the current label above
    `ℓ`), if both runs reach a low configuration within their fuel,
    the two low configurations are low-equivalent and well-formed. -/
theorem run_low_equiv_of_inv {ell : Label} {F0 F1 : Oracle} (hF : OracleEq ell F0 F1)
    {o0 o1 : LIOCfg} (hT : RetTyped ell F0 F1 o0 o1) :
    ∀ N n0 n1 c0 c1, n0 + n1 < N → (∃ k, c0 = iter ell F0 k o0) →
      (∃ k, c1 = iter ell F1 k o1) → Inv ell F0 F1 o0 o1 c0 c1 →
      labelLeDec (run ell F0 n0 c0).lcur ell = true →
      labelLeDec (run ell F1 n1 c1).lcur ell = true →
      CfgEq ell (run ell F0 n0 c0) (run ell F1 n1 c1) ∧
        spineOK ell (run ell F0 n0 c0).term ∧ spineOK ell (run ell F1 n1 c1).term := by
  intro N
  induction N with
  | zero => intro _ _ _ _ h; omega
  | succ N ih =>
    intro n0 n1 c0 c1 hN r0 r1 hI h0 h1
    have next0 : ∀ {c : LIOCfg}, (∃ k, c = iter ell F0 k o0) →
        ∃ k, step ell F0 c = iter ell F0 k o0 :=
      fun ⟨k, hk⟩ => ⟨k + 1, by rw [iter_succ, ← hk]⟩
    have next1 : ∀ {c : LIOCfg}, (∃ k, c = iter ell F1 k o1) →
        ∃ k, step ell F1 c = iter ell F1 k o1 :=
      fun ⟨k, hk⟩ => ⟨k + 1, by rw [iter_succ, ← hk]⟩
    have key : ∀ c0 c1, (∃ k, c0 = iter ell F0 k o0) → (∃ k, c1 = iter ell F1 k o1) →
        CfgEq ell c0 c1 → spineOK ell c0.term → spineOK ell c1.term →
        labelLeDec (run ell F0 n0 c0).lcur ell = true →
        labelLeDec (run ell F1 n1 c1).lcur ell = true →
        CfgEq ell (run ell F0 n0 c0) (run ell F1 n1 c1) ∧
          spineOK ell (run ell F0 n0 c0).term ∧ spineOK ell (run ell F1 n1 c1).term := by
      intro c0 c1 r0 r1 h s0 s1 h0 h1
      by_cases hl : labelLeDec c0.lcur ell = true
      · have hl1 : labelLeDec c1.lcur ell = true := h.lcur ▸ hl
        rw [run_low n0 hl, run_low n1 hl1]; exact ⟨h, s0, s1⟩
      · have hl1 : ¬ labelLeDec c1.lcur ell = true := h.lcur ▸ hl
        obtain ⟨m0, rfl, e0⟩ := run_not_low hl h0
        obtain ⟨m1, rfl, e1⟩ := run_not_low hl1 h1
        rw [e0] at h0 ⊢; rw [e1] at h1 ⊢
        exact ih m0 m1 _ _ (by omega) (next0 r0) (next1 r1) (sync_step hF o0 o1 h s0 s1) h0 h1
    cases hI with
    | sync h s0 s1 => exact key c0 c1 r0 r1 h s0 s1 h0 h1
    | dead hh hc =>
        obtain ⟨m0, rfl, e0⟩ := run_not_low (by simp [hc.not_low]) h0
        rw [e0] at h0 ⊢
        have hd := dead_step (F := F0) hh hc
        exact ih m0 n1 _ _ (by omega) (next0 r0) r1 (.dead hd.1 hd.2) h0 h1
    | async hE ok ok' w w' s0 s1 =>
        rcases s0 with ⟨hc, u, hu, hh⟩ | x0
        · obtain ⟨m0, rfl, e0⟩ := run_not_low (by simp [hc.not_low]) h0
          obtain ⟨k, hk⟩ := r0
          rw [e0] at h0 ⊢
          exact ih m0 n1 _ _ (by omega) (next0 ⟨k, hk⟩) r1
            (.async hE ok ok' w w' (side_step ok hk hc hu hh) s1) h0 h1
        · rcases s1 with ⟨hc, u, hu, hh⟩ | x1
          · obtain ⟨m1, rfl, e1⟩ := run_not_low (by simp [hc.not_low]) h1
            obtain ⟨k, hk⟩ := r1
            rw [e1] at h1 ⊢
            exact ih n0 m1 _ _ (by omega) r0 (next1 ⟨k, hk⟩)
              (.async hE ok ok' w w' (.inr x0) (side_step ok' hk hc hu hh)) h0 h1
          · obtain ⟨h, s0, s1⟩ := exited_sync hT hE ok ok' w w' x0 x1
            exact key c0 c1 r0 r1 h s0 s1 h0 h1

/-- **Noninterference of one low step (deterministic core of Lemma 8).**
    From low-equivalent, well-formed configurations, take one step (the
    low step proper: a pure step, a store or a fetch) and then run until
    the current label is low again.  If both runs do return to low
    within their fuel, the resulting configurations are low-equivalent
    and well-formed. -/
theorem lowStep_equiv {ell : Label} {F0 F1 : Oracle} (hF : OracleEq ell F0 F1)
    {c0 c1 : LIOCfg} (hT : RetTyped ell F0 F1 c0 c1) (h : CfgEq ell c0 c1)
    (s0 : spineOK ell c0.term) (s1 : spineOK ell c1.term) {n0 n1 : Nat}
    (h0 : labelLeDec (run ell F0 n0 (step ell F0 c0)).lcur ell = true)
    (h1 : labelLeDec (run ell F1 n1 (step ell F1 c1)).lcur ell = true) :
    CfgEq ell (run ell F0 n0 (step ell F0 c0)) (run ell F1 n1 (step ell F1 c1)) ∧
      spineOK ell (run ell F0 n0 (step ell F0 c0)).term ∧
      spineOK ell (run ell F1 n1 (step ell F1 c1)).term :=
  run_low_equiv_of_inv hF hT (n0 + n1 + 1) n0 n1 _ _ (Nat.lt_succ_self _) ⟨1, rfl⟩ ⟨1, rfl⟩
    (sync_step hF c0 c1 h s0 s1) h0 h1

/-! ## Initial configurations, store and fetch redexes -/

/-- A term without `comp` nodes (every source program) is well-formed. -/
theorem spineOK_of_noComp {ell : Label} {t : Term} (h : compTriples t = []) :
    spineOK ell t := by
  apply hiComp.spine
  induction t <;> simp_all [compTriples, hiComp]

/-- The two initial configurations of the CTA game (`Store.ctaExp`) for
    inputs with `v0 =Cℓ v1` are low-equivalent. -/
theorem init_cfgEq {ell lcur lclr : Label} {t : Term} {x y : Val × Label}
    (h : lowEquivC ell x y) :
    CfgEq ell ⟨lcur, lclr, .app t (.val (.labeled x.1 x.2))⟩
      ⟨lcur, lclr, .app t (.val (.labeled y.1 y.2))⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨rfl, rfl, .inl (.app (termLowEquivC_refl ell t) (.val ?_))⟩
  rw [← h1]
  exact .labeled (fun hc => by rw [← h3 hc]; exact valLowEquivC_refl ell _) h2

/-- Flat values: no nested labeled value. -/
def flat : Val → Bool
  | .pair a b => flat a && flat b
  | .labeled _ _ => false
  | _ => true

/-- Low-equivalent flat values are equal. -/
theorem valLowEquivC_flat {ell : Label} {v v' : Val} (h : valLowEquivC ell v v')
    (hf : flat v = true) : v = v' := by
  induction h <;> simp_all [flat]

/-- **Store redexes agree.**  If one of two low-equivalent
    configurations is at a store redex, so is the other, in a
    low-equivalent context, with the same label, low-equivalent keys
    (equal when flat), payloads of the same type that are
    low-equivalent when the label's confidentiality flows to `ℓ` (equal
    when moreover flat) — and both pass or both fail the store guard. -/
theorem store_redex_agree {ell : Label} {c0 c1 : LIOCfg} (h : CfgEq ell c0 c1) {E : ECtx}
    {k v : Val} {l : Label}
    (hf : findRedex c0.term = some (E, .store (.val k) (.val (.labeled v l)))) :
    ∃ E' k' v', findRedex c1.term = some (E', .store (.val k') (.val (.labeled v' l))) ∧
      ctxLowEquivC ell E E' ∧ valLowEquivC ell k k' ∧ (flat k = true → k = k') ∧
      valType v = valType v' ∧ (confLe l.C ell.C → valLowEquivC ell v v') ∧
      (confLe l.C ell.C → flat v = true → v = v') ∧
      (labelLeDec c0.lcur ell && labelLeDec c0.lcur l) =
        (labelLeDec c1.lcur ell && labelLeDec c1.lcur l) := by
  rcases h.term with ht | hp
  · have ha := findRedex_agree ht
    rw [hf] at ha
    generalize findRedex c1.term = f1 at ha
    cases ha with
    | some hE hr =>
        obtain ⟨k', v', rfl, hk, hv⟩ := termLowEquivC_store_inv hr
        cases hv with
        | labeled hLow hTy =>
            exact ⟨_, k', v', rfl, hE, hk, valLowEquivC_flat hk, hTy, hLow,
              fun hc => valLowEquivC_flat (hLow hc), by rw [h.lcur]⟩
  · generalize c0.term = t0 at hf hp
    generalize c1.term = t1 at hp
    cases hp with
    | mk hE0 hok hok0 hl0 hty0 =>
        rename_i E0 E0' l2 v0 v0'
        rw [findRedex_plug_redex (r := .label (.labLit l2) (.val v0)) rfl hok] at hf
        simp at hf

/-- **Fetch redexes agree**: same label `ld`, low-equivalent keys and
    defaults; with `OracleEq` the fetched values are low-equivalent
    (this is the `fetch` case of `redexStep_lockstep`). -/
theorem fetch_redex_agree {ell : Label} {c0 c1 : LIOCfg} (h : CfgEq ell c0 c1) {E : ECtx}
    {k vd : Val} {ld : Label}
    (hf : findRedex c0.term = some (E, .fetch (.val k) (.val (.labeled vd ld)))) :
    ∃ E' k' vd', findRedex c1.term = some (E', .fetch (.val k') (.val (.labeled vd' ld))) ∧
      ctxLowEquivC ell E E' ∧ valLowEquivC ell k k' ∧ (flat k = true → k = k') ∧
      valLowEquivC ell (.labeled vd ld) (.labeled vd' ld) := by
  rcases h.term with ht | hp
  · have ha := findRedex_agree ht
    rw [hf] at ha
    generalize findRedex c1.term = f1 at ha
    cases ha with
    | some hE hr =>
        obtain ⟨k', v', rfl, hk, hv⟩ := termLowEquivC_fetch_inv hr
        exact ⟨_, k', v', rfl, hE, hk, valLowEquivC_flat hk, hv⟩
  · generalize c0.term = t0 at hf hp
    generalize c1.term = t1 at hp
    cases hp with
    | mk hE0 hok hok0 hl0 hty0 =>
        rename_i E0 E0' l2 v0 v0'
        rw [findRedex_plug_redex (r := .label (.labLit l2) (.val v0)) rfl hok] at hf
        simp at hf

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

#print axioms NI.redexStep_lockstep
#print axioms NI.sync_step
#print axioms NI.run_low_equiv_of_inv
#print axioms NI.lowStep_equiv
#print axioms NI.store_redex_agree
#print axioms NI.lowStep_cfg_equiv
