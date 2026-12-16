# Clio in Lean 4

A formalisation in Lean 4 of Chapter 4 of Lucas Waye's PhD
dissertation, *Composable Enhancements for Gradual Assurances*
(Harvard, June 2017), based on:

> Waye, Buiras, Arden, Russo & Chong, "Cryptographically Secure
> Information Flow Control on Key-Value Stores", Proc. ACM CCS
> 2017, pp. 1893–1907. DOI 10.1145/3133956.3134036,
> arXiv:1708.08895. https://lucaswaye.com/papers/clio-ccs17.pdf

Clio is an information-flow control system extending LIO with a
key-value store. Programs run with a current label and a
clearance; `store` puts a labeled value in an untrusted store and
`fetch` reads one back. Clio maps security labels to
cryptographic keys: data is encrypted per confidentiality
category and signed per integrity category, serialized with its
key and a version number to prevent replay, and
decrypted/verified on fetch.

**Start with [`HeadlineTheorems.lean`](HeadlineTheorems.lean)** —
the two headline theorems hoisted into one short file, with the
original statements, the corrected forms that are proved, and the
5 outstanding counted hypotheses spelled out with exact Lean
names. The full section-by-section record is in
[`SECTIONS.md`](SECTIONS.md).

## Status

- `CTAGame.lean` 1,336,873 lines, merged through §1475, §1460,
  §1465, §1468, §1469, §1470, §1473, §1476, §1477, §1478, §1479,
  §1482, §1491, §1454, §1461, §1489, §1493, §1494, §1498, §1287, §1294, §1295, §1299, §1300, §1303, §1306, §1307, §1311, §1314, §1320, §1326, §1328, §1333, §1335, §1338, §1340, §1346, §1350, §1353, §1356, §1359, §1362, §1363, §1367, §1370, §1378, §1380, §1388, §1391, §1393, §1397, §1399, §1403, §1411, §1413, §1414, §1406, §1415, §1417, §1418, §1419, §1421, §1423, §1424, §1425, §1427, §1428, §1430, §1431, §1432, §1433, §1434, §1435, §1436, §1437, §1438, §1439, §1441, §1442, §1443, §1444, §1445, §1447, §1449, §1450, §1451, §1452, §1453, §1456, §1457, §1459, §1462, §1463, §1464, §1466, §1467, §1474, §1480, §1483, §1485, §1487, §1488, §1490, §1496, §1499, §1500, §1501, §1503, §1505, §1506, §1508, §1509, §1510, §1511, §1513, §1514, §1515, §1516, §1517, §1495, §1519, §1520, §1521, §1522, §1523, §1524, §1525, §1528, §1529, §1530, §1531, §1532, §1535, §1504, §1527, §1536, §1538, §1534, §1539, §1542, §1541, §1540, §1546, §1544, §1547, §1543, §1548, §1550, §1551, §1533, §1554, §1553, §1545, §1556, §1555, §1552, §1558, §1559, §1557, §1564, §1561, §1560, §1563, §1566, §1568, §1569, §1567, §1565, §1549, §1571, §1562, §1570, §1575, §1577, §1572, §1576, §1574, §1579, §1581, §1582, §1583, §1585, §1586, §1573, §1584, §1587, §1580, §1589, §1590, §1592, §1595, §1591, §1597, §1600, §1601, §1602, §1594, §1599, §1605, §1610, §1609, §1614, §1612, §1613, §1608, §1617, §1611, §1616, §1619, §1603, §1615, §1623, §1607, §1621, §1622, §1606, §1604, §1624, §1625, §1629, §1630, §1628, §1632, §1633, §1635, §1626, §1631, §1634, §1636 , §1627 , §1618, §1640, §1642, §1643, §1637, §1644 , §1641, §1620 §1639, §1646, §1648, §1651, §1654 , §1649, §1647 , §1650 , §1652, §1655, §1658 , §1659 , §1657, §1663, §1661 , §1662, §1638, §1660, §1665, §1667, §1668 , §1670 , §1666, §1671 , §1669, §1664, §1675, §1672, §1674, §1676, §1677 , §1673, §1678 , §1680, §1682, §1685, §1683 , §1686 , §1679, §1681, §1687 , §1688 , §1689, §1690, §1694, §1693, §1695, §1696, §1697, §1692, §1699, §1698, §1702, §1691, §1701, §1703, §1705, §1707, §1710, §1709 , §1706, §1704, §1713, §1711, §1708, §1720, §1718, §1715 , §1712, §1719 , §1717, §1723 , §1714, §1725, §1726 and §1727, §1732, §1733 and §1724 and §1735, §1740, §1738 and §1722, §1742 and §1730 and §1741, §1721 and §1734 and §1728 and §1746 and §1736 and §1752 and §1700 and §1744 and §1748 and §1745 and §1739 and §1747 and §1757 and §1684 and §1759 and §1750 and §1753 and §1656 and §1761 and §1758 and §1760 and §1766 and §1762 and §1767 and §1769 in delivery order (dependency-safe reorder; section
  numbers are this project's work order, not dissertation
  sections). Merge queue: remaining branch chains in
  dependency order (see `SECTIONS.md`).
- Outstanding counted hypotheses: **5** (headline theorems only;
  Lucas, 2026-12-15: scheme weight discipline carried,
  `SchemeTot1491` encryption/signing/generation total weight
  ≤ 1, retiring item 8 (LF mixed), count 7 → 6; Lucas,
  2026-12-16: former item 3, arising read runs align
  (`ReadRunsArisingBound1052`), carried in the headline, count
  6 → 5 by carry, not discharge).
- No `sorry` anywhere. Lean 4.10.0, core Lean only — no Mathlib,
  no Lake, no module split.

## The two headline theorems

**Theorem 5.3 (CTA Security).** If the cryptosystem Π is
CPA-secure, then Clio using Π is CTA-secure: an adversary that
chooses a term and two low-equivalent values cannot guess from
the observable trace which value ran, except with negligible
advantage.

**Theorem 5.4 (Leveraged Forgery).** If Π is EUF-CMA-secure,
then after a high-integrity first phase, a low-integrity second
phase that sees the first phase's trace produces a fresh
high-integrity value only with negligible probability.

Neither theorem is proved here in its original unrestricted
form. The original statements are retained as definitions
(`ctaSecurityTheorem`, `leveragedForgeryTheorem`); as formalised
in the original game sketch the model was too thin to support
them — a finding about the sketch, not about the paper. What is
proved:

- Theorem 5.3 in corrected conditional polynomial-time form:
  `cta_secure_of_pptM_corrected` (§102; bundle
  `CTAPptHypothesesM2`, §103) over the concrete model
  `lioModel cs codec`, assuming the ppt hypothesis bundle, the
  layer-hybrid bridge `LayerHybridBridgeM`, and generation total
  weight one. Restated as `headline53_corrected` /
  `headline53_bundleM2` in `HeadlineTheorems.lean`.
- Theorem 5.4 in conditional forms taking the former LF mixed
  form `LFMixed1135` as a hypothesis: with freshness
  `P0.lookup p = none` (`lfHeadline1420`), or with freshness
  deleted at the price of a negligible-slack simulation route
  (`consumer1458`). Restated as `headline54_mixed_fresh` /
  `headline54_mixed_slackRoute`. Per Lucas's decision of
  2026-12-15 the LF headline is being restated to carry
  correctness plus nonempty signing support in place of
  freshness (count 9 → 8); at this snapshot that restatement is
  delivered but not yet merged. Per Lucas's decision of
  2026-12-15 the LF headline also carries the scheme weight
  discipline `SchemeTot1491` (encryption/signing/generation total
  weight ≤ 1), which supplies the headline and retires the LF
  mixed item (count 7 → 6); §1491 is merged.

  Why this assumption is mild: `SchemeTot1491` only says
  encryption, signing, and key generation are proper
  subdistributions — total weight at most 1. Real schemes have
  total weight exactly 1; allowing ≤ 1 even permits failure
  mass. The counterexamples that forced the issue needed
  encryption weight 2 per label clause, compounding to `2^k`
  over `k` clauses, which no actual randomized algorithm does:
  the model's explicit `Frac` weights otherwise allow
  amplification artifacts that a probability distribution
  cannot exhibit. The formal caveat is that the discipline was
  not in the headline before, so the statement is stronger than
  it was; but if the paper's model implicitly treats these
  operations as distributions, carrying it is faithful rather
  than a new cryptographic assumption.

The blocker was never "no probability" — it is "no computational
cryptography framework": no PPT adversary model, no
game/negligibility library in core Lean. That framework (sound
`Frac`, `Dist`, negligibility, a budget-plus-efficiency ppt
model) was built in `CTAGame.lean` itself.

## Divergence from the dissertation appendix simulation

The dissertation proof does not assume exact trace alignment.  Its
crucial simulation invariant (Appendix C.2.2, Lemma 8,
"Preservation of Low Equivalence") is configuration low
equivalence, equal version maps, and syntactically valid interaction
distributions (the valid-interactions relation, written ≍).  It is preserved across inner Clio steps and then across
low steps when the same polynomial-time strategy is applied to both
runs: if the strategy behaved distinguishably on valid interaction
distributions, it would contradict CPA indistinguishability.  The
invariant is probabilistic: readable fetches agree except with
negligible probability, unreadable fetches may take different rules,
and failure of low equivalence or version equality is negligible.
The adversary's term and two values are also well typed.

This Lean development diverged from that foundation.  It built the
game and hybrid accounting first, while the headline adversary still
chooses largely untyped data (the later `Typed`/`STyped` judgments
are not imposed on the headline choices) and the strategy is an
arbitrary transformer on whole interaction distributions rather than
a polynomial-time adversary constrained by indistinguishability.
Consequently the model permits strategies that inspect or rewrite
histories and branch on secret-dependent structure -- exactly the
leak/deviation cases the appendix invariant rules out.  The carried
read-run alignment hypothesis is also exact support alignment,
stronger than Lemma 8's negligible-failure simulation.

That divergence explains much of the present hypothesis list:
alignment, version, boundary, uniformity, and related conditions
have been priced as named hypotheses or counterexamples in a model
that permits leaks by construction, instead of being derived from
the simulation invariant.  The outstanding count remains **5**;
this note changes no theorem statement and discharges nothing.

The pivot is to wire the appendix invariant into the headline model:
impose typed adversary choices, give the strategy the appropriate
polynomial-time/indistinguishability discipline, and replace exact
alignment with the probabilistic simulation relation.  §1759 packages that foundation at statement level
(`TypedChoice1759`, `PptStrategy1759`, `ProbAligned1759`,
`SimFoundation1759`); deriving put-preservation from ppt-ness
plus CPA indistinguishability (the Lemma 7 step) remains open.
Much of the
machinery already exists (`cfgLowEquiv`, `AlignedRealCfg`, the
inductive `runAlignment_cond`, and §1745's fixed-strategy
preservation invariant); the work is connecting it to the
headline quantifiers and checking which of the five outstanding
hypotheses then become consequences rather than assumptions.

## The 5 outstanding counted hypotheses

Named conditions the frontier assembly still carries, not yet
supplied by the primitive guards (CPA/EUF security, correctness,
codec length, disciplines, arising genuineness). Exact
statements are in `HeadlineTheorems.lean` (`CountedFive`, which
also packages the carried former item 3).

1. Boundary-gap negligibility carry — first boundary gap
   (when there are at least two hybrids) plus last-gap residual,
   jointly negligible. Carried as one hypothesis per Lucas's
   decision of 2026-12-15, replacing former items 1+4
   (read-gap-last and ratio/missing-mass); union/relocation, not
   a clean discharge. Formal name `BoundaryCarry1485`, consumer
   `consumer1485`: delivered §1485, merge pending, so the
   headline file spells it out with merged definitions.
2. Read-wrapper version missing mass —
   `ReadVersionMissingMass1063`
3. Unified absolute size discipline (trace length + clause
   count polynomial; carried in the headline) —
   `AbsoluteTraceAndClauseSize1024`
4. Version missing mass — `VersionMissingMass1061`
5. Uniformity/ppt assembly —
   `SkeletonDeterministicBoundArising1056` /
   `UniformityArising1057`
Former item 3, read-run alignment (`ReadRunsArisingBound1052`:
arising read runs align), is retired by Lucas's decision of
2026-12-16 to carry it in the headline in that natural form.
This is a carry, not a discharge.

Why this assumption is mild: it says the read runs that actually
arise in the two executions being compared line up with each
other, so corresponding hybrid steps are talking about
corresponding reads.  That is a modeling assumption about the
adversary/program read structure, not something proved from CPA
security.  Without it, the hybrid steps need not correspond: one
execution can make reads in a structure the other does not match,
and the step-by-step comparison has nothing to align.  The
counterexamples that forced the issue are misaligned read
structures of that kind, not cryptographic breaks of the scheme.
The formal caveat is that the alignment was not in the headline
before, so the statement is stronger than it was; but if the
paper's model implicitly compares executions whose arising reads
correspond, carrying it is faithful rather than a new
cryptographic assumption.  Item 1 is
the probB6/read-gap boundary content. Only headline-theorem
hypotheses are counted; the paper's lemmas were proof
scaffolding. The count history and per-section pricing are in
`SECTIONS.md`.

## Checking it

Install Lean 4.10.0 (e.g. via [elan](https://lean-lang.org/);
`lean-toolchain` pins it). Core Lean only: no Mathlib, no Lake.

```sh
lean Clio.lean   # deterministic core; exits 0
```

`CTAGame.lean` is over a million lines: a single-file
`lean CTAGame.lean` run needs more than 6 GB of memory. On a
6 GB machine it is verified by split compilation instead: the
first ~40,000 lines are compiled to an `.olean`, then the rest
is elaborated against it in chained parts, with `#print axioms`
probes at the end of each part (no `sorryAx`; the main theorems
depend only on `propext`, `Classical.choice`, `Quot.sound`).
`HeadlineTheorems.lean` imports `CTAGame`, so checking it needs
a `CTAGame.olean` from such a split build (or a machine with
enough memory for the single-file build) on the search path.

## Layout

- `HeadlineTheorems.lean` — the two headline theorems, hoisted:
  original statements, corrected proved forms, counted 5.
- `CTAGame.lean` — the games, the LIO semantics as a step
  function, the ppt framework, and the reduction, in numbered
  work-order sections.
- `Clio.lean` — the deterministic core: label lattice, keystores,
  floor invariant (Lemma B.9, corrected reading), deterministic
  core of Theorem 5.4/B.11, abstract crypto round trip.
- `SECTIONS.md` — the full section table and history, moved
  verbatim from this README on 2026-12-15. Future merge
  coordinators: append section rows and update the header
  there, and update only the status lines above.
- `lean-toolchain` — pins Lean 4.10.0.

Not formalised: §6 implementation and case study (not theorems).
The dissertation PDF's text is garbled (custom font encoding),
so definitions and theorems were verified against the CCS 2017 /
arXiv paper; the Lean proofs are reconstructions of the paper's
argument, not a transcription. Sources are at
https://lucaswaye.com/ (not included in this repo).
