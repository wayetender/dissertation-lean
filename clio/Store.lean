import GP

/-! # The Clio crypto store (App. C.1.7)

The real Clio store of dissertation App. C.1.7 with the category-key
metafunctions `create_ck` / `fetch_ck` / `initialize_ck` modelled as
written there: a category key is an *entry of the untrusted store*.

* **Category-key entries.**  `putCK cl pk ws sig`: the category's public
  key, the category private key wrapped (encrypted) to each member whose
  public key is in the keystore `P`, and a signature by a member whose
  private key `P` holds, over `(cl, pk, ws)`.
* **`fetch_ck`** (`fetchWith`): take the *latest* entry for the category
  in the history; unwrap the private key with the first member key that
  `P` holds; accept if some member's public key verifies the signature.
  Nothing but the history is consulted.
* **`initialize_ck`** (`initCK`): `fetch_ck`, or else `create_ck`
  (`createCK`), whose entry is appended to the history (overwriting).
* **The adversary** may append arbitrary interactions, category-key
  entries included.  It is given the private keys of its own principals
  (`advSKs P0`) and learns a category private key only by unwrapping.
* **Data entries.**  `putBits b l vk`: the label is stored in the
  clear; the payload `(v, vk, n)` is signed under each integrity
  category key of `l`, then encrypted under each confidentiality
  category key.  `fetch vk ⟨vd : ld⟩` checks FetchValid's `l ⊑ ld`, the
  embedded key and the version, and returns the default otherwise.
* **Strategies** are kernels from the sampled history to the
  interactions appended before the next low step; high excursions are
  cut off by an explicit `fuel`.
* The type check of `fetch` (`typeOf v = τ`) is structural (`VTy`,
  `typeOf`): a fetched value has exactly the type of the default.

## Presentation

The semantics is an interaction tree (`GP`) over the queries `KQ` of a
*key module* that owns the private keys: it generates category keys
(`cgen`, answered by a handle), wraps a generated key for a member
(`wrap`), signs with a principal key (`psign`) or with a generated key
(`csign`) and decrypts with generated keys (`cdec`).  A category key in
use is a *token* `(pk, sk)` or `(pk, handle)`: the real `fetch_ck`
yields the unwrapped `sk`; a key the runtime has just created is used
through its handle.  `hReal` is the real key module, and the CTA
experiment `ctaExp` runs the tree against it.  The reductions of
Theorems 5.3 and 5.4 run the *same tree* against other key modules.

The tree is parametrised by a category-key policy `KS` (`fetch`, `ok`):
`ksReal` is the semantics above (`ok` always holds).  The proofs use a
second policy, `ksIdeal`, in which the keys of *protected* categories
are resolved through the log of created keys and the key module is
asked (`chk`) whether the store contains a forged entry, which freezes
the run.  `Cfg.log` and `Cfg.frozen` are ghost state: `ksReal` reads
neither, and never asks `chk`.

## Deviations from the pseudo-code of C.1.7 (all needed for security)

* The signature covers the category as well: `(cl, pk, ws)`.  Signing
  only `(pk, ws)` would let an entry be replayed for another category.
* "`i` chosen such that `sk_i ≠ ⊥`": the member is the first one *in
  keystore order* (`P = P0;P'`).  If the runtime preferred an honest
  member's key for a category that also has an adversary member, that
  member could re-register the wrapped private key of a protected
  category as the key of the shared category and read data through the
  program's fetches.
* A category none of whose members has a private key in `P` gets a
  fresh, unusable key at every `initialize_ck` (its entry is unsigned
  and never fetched).

Categories are compared with `catEq` (set equality of clauses). -/

namespace Store

variable {Msg Sig PK SK : Type}

/-- Category equality: clauses with the same set of members. -/
def catEq (c d : Clause) : Bool := c.all (d.contains ·) && d.all (c.contains ·)

/-- A category is protected iff none of its members is an adversary principal. -/
def protectedCat (adv : List Principal) (cl : Clause) : Bool := cl.all (!adv.contains ·)

/-- Encodings needed for category-key entries: category private keys
    as messages (to be wrapped), and the signed part `(cl, pk, ws)` of an
    entry as a message (injectively). -/
structure KCodec (Msg PK SK : Type) where
  encSK : SK → Msg
  decSK : Msg → Option SK
  decSK_encSK : ∀ sk, decSK (encSK sk) = some sk
  encCK : Clause × PK × List (Principal × Msg) → Msg
  encCK_inj : ∀ a b, encCK a = encCK b → a = b

/-- Real interactions (C.1.7): `skip`, a category-key entry, or a put of
    a bitstring with its label in the clear. -/
inductive Interaction (Msg Sig PK : Type) where
  | skip : Interaction Msg Sig PK
  | putCK (cl : Clause) (pk : PK) (ws : List (Principal × Msg)) (sig : Option Sig) :
      Interaction Msg Sig PK
  | putBits (b : Msg) (l : Label) (vk : Val) : Interaction Msg Sig PK

/-- An interaction history: the store. -/
abbrev Hist (Msg Sig PK : Type) := List (Interaction Msg Sig PK)

/-- A store strategy: a kernel from the sampled history to the
    interactions the adversary appends before the next low step. -/
abbrev Strategy (Msg Sig PK : Type) := Hist Msg Sig PK → Dist (Hist Msg Sig PK)

/-- A category key in use: the public key and either the private key
    (unwrapped from the store) or the handle of a key created by the
    key module. -/
abbrev Tok (PK SK : Type) := PK × (SK ⊕ Nat)

/-- The log of created category keys: signed entry content ↦ handle. -/
abbrev Log (Msg : Type) := List (Msg × Nat)

/-- A configuration: LIO configuration, the (single, sampled) history
    and the version map; `log` and `frozen` are ghost state (see the
    file header). -/
structure Cfg (Msg Sig PK : Type) where
  cfg : LIOCfg
  hist : Hist Msg Sig PK
  versions : Val → Nat
  log : Log Msg
  frozen : Bool

/-- The store `vk ↦ ⟨b : l⟩` denoted by a history: the last put wins. -/
def storeOf (h : Hist Msg Sig PK) (vk : Val) : Option (Msg × Label) :=
  h.foldl (fun acc i => match i with
    | .putBits b l k => if k = vk then some (b, l) else acc
    | _ => acc) none

/-- The latest category-key entry for the category `cl`. -/
def lastCK (h : Hist Msg Sig PK) (cl : Clause) :
    Option (Clause × PK × List (Principal × Msg) × Option Sig) :=
  h.foldl (fun acc i => match i with
    | .putCK c pk ws s => if catEq cl c then some (c, pk, ws, s) else acc
    | _ => acc) none

/-! ## The key module -/

/-- Queries to the key module. -/
inductive KQ (Msg Sig PK : Type) where
  /-- generate a key pair for a category; answer: public key and handle -/
  | cgen (cl : Clause) : KQ Msg Sig PK
  /-- wrap the private key behind a handle for a principal -/
  | wrap (i : Nat) (p : Principal) : KQ Msg Sig PK
  /-- sign with a principal's private key -/
  | psign (p : Principal) (m : Msg) : KQ Msg Sig PK
  /-- sign with the private key behind a handle -/
  | csign (i : Nat) (m : Msg) : KQ Msg Sig PK
  /-- decryption with the private keys behind the handles -/
  | cdec : KQ Msg Sig PK
  /-- is the history acceptable?  (Never asked by the real policy;
      the ideal key module of the proofs rejects forged entries.) -/
  | chk (h : Hist Msg Sig PK) : KQ Msg Sig PK

/-- Answer types of the key-module queries. -/
def KR (Msg Sig PK : Type) : KQ Msg Sig PK → Type
  | .cgen _ => PK × Nat
  | .wrap _ _ => Option Msg
  | .psign _ _ => Option Sig
  | .csign _ _ => Sig
  | .cdec => Nat → Msg → Msg
  | .chk _ => Bool

/-- Programs over the key module. -/
abbrev KM (Msg Sig PK : Type) := GP (KQ Msg Sig PK) (KR Msg Sig PK)

/-- The key table of a key module: the generated category keys, by handle. -/
abbrev Tbl (PK SK : Type) := List (Clause × (PK × SK))

/-- Decryption with the keys of a table. -/
def tblDec (cs : Cryptosystem Msg Msg Sig PK SK) (T : Tbl PK SK) (i : Nat) (c : Msg) : Msg :=
  match T[i]? with
  | some e => cs.dec e.2.2 c
  | none => c

/-- **The real key module** for the keystore `P`: keys from `cs.gen`,
    wrapping is encryption of the encoded private key under the
    principal's public key, signatures are real. -/
def hReal (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (n : Nat)
    (P : Keystore PK SK) : GP.Handler (KQ Msg Sig PK) (KR Msg Sig PK) (Tbl PK SK)
  | .cgen cl, T => Dist.bind (cs.gen n) fun k => Dist.pure ((k.1, T.length), T ++ [(cl, k)])
  | .wrap i p, T =>
      match T[i]?, P.lookup p with
      | some e, some pe => Dist.bind (cs.enc pe.1 (kc.encSK e.2.2)) fun c => Dist.pure (some c, T)
      | _, _ => Dist.pure (none, T)
  | .psign p m, T =>
      match P.lookup p with
      | some (_, some sk) => Dist.bind (cs.sign sk m) fun s => Dist.pure (some s, T)
      | _ => Dist.pure (none, T)
  | .csign i m, T =>
      match T[i]? with
      | some e => Dist.bind (cs.sign e.2.2 m) fun s => Dist.pure (s, T)
      | none => []
  | .cdec, T => Dist.pure (tblDec cs T, T)
  | .chk _, T => Dist.pure (true, T)

/-! ## Category keys in the store -/

/-- The public view of a keystore: public key and "private key known". -/
abbrev PubView (PK : Type) := List (Principal × (PK × Bool))

def pubView (P : Keystore PK SK) : PubView PK := P.map fun e => (e.1, (e.2.1, e.2.2.isSome))

/-- The members of a category with a public key in the keystore, in
    keystore order. -/
def members (pv : PubView PK) (cl : Clause) : List Principal :=
  (pv.filter fun e => cl.contains e.1).map (·.1)

/-- The member that unwraps and signs: the first member, in keystore
    order, whose private key the keystore holds. -/
def signer (pv : PubView PK) (cl : Clause) : Option Principal :=
  (pv.find? fun e => e.2.2 && cl.contains e.1).map (·.1)

/-- Does the signature verify under the public key of some member? -/
def verifies (cs : Cryptosystem Msg Msg Sig PK SK) (pv : PubView PK) (cl : Clause) (m : Msg)
    (s : Sig) : Bool :=
  pv.any fun e => cl.contains e.1 && cs.verify e.2.1 m s

/-- **`fetch_ck`** with the decryption keys of `D` (the real runtime:
    `D = P`): the latest entry for the category; the first member key
    in `D` unwraps the private key; some member's public key verifies
    the signature on `(cl, pk, ws)`. -/
def fetchWith (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (D : Keystore PK SK)
    (pv : PubView PK) (h : Hist Msg Sig PK) (cl : Clause) : Option (Tok PK SK) :=
  match lastCK h cl with
  | some (c, pk, ws, some s) =>
      match D.find? (fun e => e.2.2.isSome && cl.contains e.1) with
      | some (p, (_, some skp)) =>
          match ws.lookup p with
          | some w =>
              match kc.decSK (cs.dec skp w) with
              | some sk =>
                  if verifies cs pv cl (kc.encCK (c, pk, ws)) s then some (pk, .inl sk) else none
              | none => none
          | none => none
      | _ => none
  | _ => none

/-- Wrap the key behind handle `i` for each of the given principals. -/
def wrapAll (i : Nat) : List Principal → KM Msg Sig PK (List (Principal × Msg))
  | [] => .ret []
  | p :: rest => .ask (.wrap i p) fun w => (wrapAll i rest).bind fun ws =>
      .ret (match w with | some c => (p, c) :: ws | none => ws)

/-- **`create_ck`**: generate a key pair, wrap the private key for every
    member, sign `(cl, pk, ws)` with the signer's key.  Returns the
    public key, the handle, the wrapped keys and the signature. -/
def createCK (kc : KCodec Msg PK SK) (pv : PubView PK) (cl : Clause) :
    KM Msg Sig PK (PK × Nat × List (Principal × Msg) × Option Sig) :=
  .ask (.cgen cl) fun r => (wrapAll r.2 (members pv cl)).bind fun ws =>
    match signer pv cl with
    | some p => .ask (.psign p (kc.encCK (cl, r.1, ws))) fun s => .ret (r.1, r.2, ws, s)
    | none => .ret (r.1, r.2, ws, none)

/-- A category-key policy: how a category key is fetched (from the log
    and the history), and whether the history is checked. -/
structure KS (Msg Sig PK SK : Type) where
  fetch : Log Msg → Hist Msg Sig PK → Clause → Option (Tok PK SK)
  ok : Hist Msg Sig PK → KM Msg Sig PK Bool

/-- **The real policy**: `fetch_ck` with the keystore `P`; the log is
    not consulted and the history is never checked. -/
def ksReal (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (P : Keystore PK SK) :
    KS Msg Sig PK SK where
  fetch := fun _ h cl => fetchWith cs kc P (pubView P) h cl
  ok := fun _ => .ret true

/-- The types of ground values (`typeOf` of App. C.1.7), structurally:
    the type of `⟨v : l⟩` records the type of `v` and the label `l`. -/
inductive VTy where
  | unit | bool | str
  | pair : VTy → VTy → VTy
  | labeled : VTy → Label → VTy
  deriving DecidableEq, Repr

/-- The type of a ground value. -/
def typeOf : Val → VTy
  | .unit => .unit
  | .bool _ => .bool
  | .str _ => .str
  | .pair a b => .pair (typeOf a) (typeOf b)
  | .labeled v l => .labeled (typeOf v) l

section Stack
variable (ks : KS Msg Sig PK SK) (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (pv : PubView PK)

/-- **`initialize_ck`**: fetch the category key, or create it and
    append its entry.  Returns the key, the log and the appended
    interactions. -/
def initCK (log : Log Msg) (h : Hist Msg Sig PK) (cl : Clause) :
    KM Msg Sig PK (Tok PK SK × Log Msg × Hist Msg Sig PK) :=
  match ks.fetch log h cl with
  | some t => .ret (t, log, [])
  | none => (createCK kc pv cl).bind fun r =>
      .ret ((r.1, .inr r.2.1), log ++ [(kc.encCK (cl, r.1, r.2.2.1), r.2.1)],
        [.putCK cl r.1 r.2.2.1 r.2.2.2])

/-- `initialize_ck` for each category of a formula, left to right. -/
def initCKs : Log Msg → Hist Msg Sig PK → List Clause →
    KM Msg Sig PK (List (Tok PK SK) × Log Msg × Hist Msg Sig PK)
  | log, _, [] => .ret ([], log, [])
  | log, h, cl :: rest => (initCK ks kc pv log h cl).bind fun r =>
      (initCKs r.2.1 (h ++ r.2.2) rest).bind fun r2 => .ret (r.1 :: r2.1, r2.2.1, r.2.2 ++ r2.2.2)

/-- `fetch_ck` for each category of a formula; `none` if one is missing. -/
def fetchCKs (log : Log Msg) (h : Hist Msg Sig PK) : List Clause → Option (List (Tok PK SK))
  | [] => some []
  | cl :: rest =>
      match ks.fetch log h cl, fetchCKs log h rest with
      | some k, some ks' => some (k :: ks')
      | _, _ => none

/-- One signature per key. -/
def signT : List (Tok PK SK) → Msg → KM Msg Sig PK (List Sig)
  | [], _ => .ret []
  | t :: rest, m =>
      (match t.2 with
        | .inl sk => (.samp (cs.sign sk m) .ret : KM Msg Sig PK Sig)
        | .inr i => .ask (.csign i m) .ret).bind fun s =>
        (signT rest m).bind fun ss => .ret (s :: ss)

/-- Layered encryption: the first key is the innermost layer. -/
def encT : List (Tok PK SK) → Msg → KM Msg Sig PK Msg
  | [], m => .ret m
  | t :: rest, m => .samp (cs.enc t.1 m) (encT rest)

/-- Layered decryption (`D` decrypts with the keys behind handles). -/
def decT (D : Nat → Msg → Msg) : List (Tok PK SK) → Msg → Msg
  | [], m => m
  | t :: rest, m =>
      match t.2 with
      | .inl sk => cs.dec sk (decT D rest m)
      | .inr i => D i (decT D rest m)

/-- Verify one signature per key. -/
def verT : List (Tok PK SK) → Msg → List Sig → Bool
  | [], _, _ => true
  | t :: rest, m, s :: sigs => cs.verify t.1 m s && verT rest m sigs
  | _ :: _, _, [] => false

/-- `serialize` (C.1.7): sign the payload `(v, vk, n)` under each
    integrity category key of `l`, bundle payload and signatures, then
    layer-encrypt under each confidentiality category key.  Returns the
    bitstring, the log and the appended category-key entries. -/
def serialize (log : Log Msg) (h : Hist Msg Sig PK) (l : Label) (x : Val × Val × Nat) :
    KM Msg Sig PK (Msg × Log Msg × Hist Msg Sig PK) :=
  (initCKs ks kc pv log h l.I).bind fun r1 =>
    (signT cs r1.1 (codec.encode x)).bind fun sigs =>
      (initCKs ks kc pv r1.2.1 (h ++ r1.2.2) l.C).bind fun r2 =>
        (encT cs r2.1 (codec.bundle (codec.encode x) sigs)).bind fun c =>
          .ret (c, r2.2.1, r1.2.2 ++ r2.2.2)

/-- `deserialize` (C.1.7) of a stored `⟨c : l⟩` at type `ty`: decrypt
    with `l`'s confidentiality keys, unbundle, verify with `l`'s
    integrity keys, decode, check the type (`typeOf v = τ`,
    structurally).  Returns the payload with the *stored* label `l`. -/
def deserialize (D : Nat → Msg → Msg) (log : Log Msg) (h : Hist Msg Sig PK) (c : Msg) (l : Label)
    (ty : VTy) : Option ((Val × Val × Nat) × Label) :=
  match fetchCKs ks log h l.C, fetchCKs ks log h l.I with
  | some cks, some iks =>
      match codec.unbundle (decT cs D cks c) with
      | some (m, sigs) =>
          match codec.decode m with
          | some x => if verT cs iks m sigs && typeOf x.1 == ty then some (x, l) else none
          | none => none
      | none => none
  | _, _ => none

/-- The result of `fetch vk ⟨vd : ld⟩` against a history: FetchValid
    needs a deserialisable entry `⟨(v, vk', n) : l⟩` with `vk' = vk`,
    `n ≥ version(vk)` and `l ⊑ ld`, and yields `v`; every other case
    (missing, invalid, replay, label too high) yields the default `vd`. -/
def fetchVal (D : Nat → Msg → Msg) (rc : Cfg Msg Sig PK) (vk vd : Val) (ld : Label) : Val :=
  match storeOf rc.hist vk with
  | some (c, l) =>
      match deserialize ks cs codec D rc.log rc.hist c l (typeOf vd) with
      | some ((v, vk', n), l') =>
          if vk' = vk ∧ rc.versions vk ≤ n ∧ labelLeDec l' ld = true then v else vd
      | none => vd
  | none => vd

/-- The next action of a configuration: a store, a fetch, or a new
    LIO configuration (a pure step, or idling when stuck). -/
inductive Action where
  | cfg (c : LIOCfg) : Action
  | store (E : ECtx) (k v : Val) (l : Label) : Action
  | fetch (E : ECtx) (k vd : Val) (ld : Label) : Action

/-- The next action.  Store needs `lcur ⊑ ℓ` and `lcur ⊑ l`; fetch
    needs `A(ℓ) ⊑ A(ld)`; otherwise a pure LIO step.  Stuck
    configurations idle. -/
def nextAction (ell : Label) (c : LIOCfg) : Action :=
  match findRedex c.term with
  | none => .cfg c
  | some (E, r) =>
      match r with
      | .store (.val k) (.val (.labeled v l)) =>
          if labelLeDec c.lcur ell && labelLeDec c.lcur l then .store E k v l else .cfg c
      | .fetch (.val k) (.val (.labeled vd ld)) =>
          if impDec ell.A ld.A then .fetch E k vd ld else .cfg c
      | _ =>
          match pureStep ell c r with
          | some (c', .skip) => .cfg ⟨c'.lcur, c'.lclr, plug E c'.term⟩
          | _ => .cfg c

/-- One real step.  Store: bump the version, serialize `(v, vk, n)`
    and append the category-key entries and the `putBits`.  Fetch:
    `fetchVal`, returning `⟨· : ld⟩`. -/
def realStep (ell : Label) (rc : Cfg Msg Sig PK) : KM Msg Sig PK (Cfg Msg Sig PK) :=
  match nextAction ell rc.cfg with
  | .cfg c => .ret { rc with cfg := c }
  | .store E k v l =>
      (serialize ks cs kc codec pv rc.log rc.hist l (v, k, rc.versions k + 1)).bind fun r =>
        .ret
          { cfg := ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val .unit))⟩,
            hist := rc.hist ++ r.2.2 ++ [.putBits r.1 l k],
            versions := fun k' => if k' = k then rc.versions k + 1 else rc.versions k',
            log := r.2.1, frozen := rc.frozen }
  | .fetch E k vd ld =>
      .ask .cdec fun D => .ret { rc with cfg := ⟨rc.cfg.lcur, rc.cfg.lclr,
        plug E (.ret (.val (.labeled (fetchVal ks cs codec D rc k vd ld) ld)))⟩ }

/-- Run real steps until the current label is low (`⊑ ℓ`) again, or
    the fuel runs out. -/
def runUntilLow (ell : Label) : Nat → Cfg Msg Sig PK → KM Msg Sig PK (Cfg Msg Sig PK)
  | 0, rc => .ret rc
  | fuel + 1, rc =>
      if labelLeDec rc.cfg.lcur ell then .ret rc
      else (realStep ks cs kc codec pv ell rc).bind (runUntilLow ell fuel)

/-- One low step: the strategy appends its interactions to the history,
    then one real step, then run until low.  (Under a policy with a
    check, an unacceptable history freezes the run.) -/
def lowStep (ell : Label) (S : Strategy Msg Sig PK) (fuel : Nat) (rc : Cfg Msg Sig PK) :
    KM Msg Sig PK (Cfg Msg Sig PK) :=
  if rc.frozen then .ret rc
  else .samp (S rc.hist) fun ext => (ks.ok (rc.hist ++ ext)).bind fun ok =>
    if ok then
      (realStep ks cs kc codec pv ell { rc with hist := rc.hist ++ ext }).bind
        (runUntilLow ks cs kc codec pv ell fuel)
    else .ret { rc with hist := rc.hist ++ ext, frozen := true }

/-- `j` low steps. -/
def stepJ (ell : Label) (S : Strategy Msg Sig PK) (fuel : Nat) :
    Nat → Cfg Msg Sig PK → KM Msg Sig PK (Cfg Msg Sig PK)
  | 0, rc => .ret rc
  | j + 1, rc => (lowStep ks cs kc codec pv ell S fuel rc).bind (stepJ ell S fuel j)

end Stack

/-! ## The CTA experiment -/

/-- The private keys of the adversary's principals. -/
def advSKs (P0 : Keystore PK SK) : List (Principal × SK) :=
  P0.filterMap fun e => e.2.2.map fun sk => (e.1, sk)

/-- A CTA adversary choice: program, two inputs, a strategy and a
    guesser.  Strategy and guesser receive the private keys of the
    adversary's principals (`advSKs P0`); the guesser the final history. -/
abbrev Choice (Msg Sig PK SK : Type) :=
  Term × (Val × Label) × (Val × Label) × (List (Principal × SK) → Strategy Msg Sig PK) ×
    (List (Principal × SK) → Hist Msg Sig PK → Dist Bool)

/-- A CTA adversary: from the public keys `pub(P)` to a choice. -/
abbrev Adversary (Msg Sig PK SK : Type) := List PK → Dist (Choice Msg Sig PK SK)

/-- The initial configuration of a run of `t` on `⟨v : l⟩`. -/
def initCfg (P : Keystore PK SK) (t : Term) (v : Val × Label) : Cfg Msg Sig PK :=
  { cfg := ⟨startLabel P, clearanceLabel P, .app t (.val (.labeled v.1 v.2))⟩,
    hist := [], versions := fun _ => 0, log := [], frozen := false }

/-- The CTA experiment `IND_b(P0, A, p̃, j, n)`: fresh principal keys
    for `ps`; the adversary sees `pub(P)` and chooses; `(t v_b)` runs
    for `j` low steps from `Start(P)` under `ℓ = authorityOf(P0)`
    against the real key module; the guesser sees the final history.
    `fuel` bounds each high excursion. -/
def ctaExp (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (codec : Codec Msg Sig)
    (P0 : Keystore PK SK) (A : Adversary Msg Sig PK SK) (ps : List Principal)
    (j fuel n : Nat) (b : Bool) : Dist Bool :=
  Dist.bind (genKeystoreOf cs ps n) fun P' =>
    Dist.bind (A ((P0 ++ P').map fun e => e.2.1)) fun ch =>
      Dist.bind (GP.run (hReal cs kc n (P0 ++ P'))
          (stepJ (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) (authorityLabel P0)
            (ch.2.2.2.1 (advSKs P0)) fuel j
            (initCfg (P0 ++ P') ch.1 (if b then ch.2.2.1 else ch.2.1))) [])
        fun r => ch.2.2.2.2 (advSKs P0) r.1.hist

/-- The CTA advantage `|Pr[IND_0 = 1] − Pr[IND_1 = 1]|`. -/
def ctaAdv (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (codec : Codec Msg Sig)
    (P0 : Keystore PK SK) (A : Adversary Msg Sig PK SK) (ps : List Principal) (j fuel n : Nat) :
    Frac :=
  Frac.absDiff (Dist.prob (ctaExp cs kc codec P0 A ps j fuel n false) id)
    (Dist.prob (ctaExp cs kc codec P0 A ps j fuel n true) id)

/-- The side condition of Def. 5.2: every choice has `v0 =Cℓ v1`. -/
def Adversary.valid (P0 : Keystore PK SK) (A : Adversary Msg Sig PK SK) : Prop :=
  ∀ pubs c, c ∈ (A pubs).map Prod.fst → lowEquivC (authorityLabel P0) c.2.1 c.2.2.1

/-! ## The regression program (see `StoreTests.lean`) -/

namespace Regress

/-- Secret: readable by `p` only. -/
def lh : Label := ⟨[["p"]], [["a"], ["p"]], [["a"], ["p"]]⟩
/-- `p ∨ a`: low. -/
def ld : Label := ⟨[["p", "a"]], [["a"]], [["a"]]⟩
/-- `a ∨ p`: a category whose key the adversary can unwrap. -/
def ld2 : Label := ⟨[["a", "p"]], [["a", "p"]], [["a", "p"]]⟩
def kk : Val := .str "k"
def k2 : Val := .str "k2"

/-- The regression program: store the input at `k`; fetch `k` with
    default `⟨false : lf⟩`; unlabel; relabel at `ld2`; store at `k2`. -/
def prog (lf : Label) : Term :=
  .lam (.bind (.store (.val kk) (.var 0))
    (.lam (.bind (.fetch (.val kk) (.val (.labeled (.bool false) lf)))
      (.lam (.bind (.unlabel (.var 0))
        (.lam (.bind (.label (.labLit ld2) (.var 0))
          (.lam (.store (.val k2) (.var 0))))))))))

end Regress

end Store
