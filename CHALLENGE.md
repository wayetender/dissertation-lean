# Challenges

Theorems 5.3 and 5.4 are proved in reduction form (see
[`clio/README.md`](clio/README.md) and
[`clio/Theorems.lean`](clio/Theorems.lean)); their hypotheses are
shown jointly satisfiable. The earlier development's carried
assumptions and its vacuous CPA hypothesis are gone, together with
`CTAGame.lean` and `HeadlineTheorems.lean` (see git history up to
PR #3). What would make the formalisation stronger:

1. **Empty integrity clause in Theorem 5.4.** `leveraged_forgery`
   covers labels with an integrity clause equal to `{p}`. The clause
   "False" (empty) uses a second category key and needs a union bound
   over two target categories (`lf_le_euf` already covers each).
2. **`Values`-style freshness.** Theorem 5.4's win is stated against
   the payloads signed in phase 1. Relating that to "payload of no
   valid entry in phase 1" needs scheme correctness.
3. **Richer typing.** `TypingHigh` restricts `toLabeled` blocks to
   first-order code without `store`, `fetch`, `label`,
   `lowerClearance`, nested blocks or `fix`, and `ret` takes an atom.
   Lifting these needs a termination argument for richer blocks.
4. **Polynomial time.** The reductions are explicit, so their cost is
   visible, but there is no formal cost model; security is stated
   against a class parameter (`EUFSecureFor`) or as a concrete bound.
5. **Single key pair.** The store scheme is a pair of an encryption
   and a signature scheme. A statement for one shared key pair needs a
   joint security notion.
6. **Smaller base.** `ClioBase.lean` (about 16k lines) is a syntactic
   dependency closure and still contains declarations the rebuild
   does not use.
7. **Model simplifications.** Listed at the top of `clio/Store.lean`:
   category keys live in the configuration rather than the store, the
   adversary is handed its category keys directly, and high
   excursions are cut off by fuel.
