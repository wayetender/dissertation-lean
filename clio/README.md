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
original statements, the corrected forms that are proved, and
the 0 outstanding counted hypotheses — every former counted
item carried in natural form, spelled out with exact Lean
names. The full section-by-section record is in
[`SECTIONS.md`](SECTIONS.md).

## Status

- `CTAGame.lean` 1,905,299 lines, through §2310, §2309, §2308, §2307, §2306, §2305, §2304, §2303, §2302, §2301, §2300, §2299, §2298, §2297, §2296, §2295, §2294, §2293, §2292, §2291, §2290, §2289, §2288, §2287, §2286, §2284, §2285, §2283, §2282, §2281, §2280, §2279, §2278, §2277, §2276, §2274, §2275, §2273, §2272, §2271, §2270, §2269, §2268, §2267, §2266, §2265, §2262, §2264, §2263, §2260, §2261, §2257, §2258, §2259, §2254, §2256, §2255, §2253, §2252, §2251, §2250, §2249, §2248, §2247, §2245, §2246, §2244, §2243, §2242, §2241, §2239, §2240, §2235, §2238, §2236, §2237, §2234 and §2233, merged through §1475, §1460,
  §1465, §1468, §1469, §1470, §1473, §1476, §1477, §1478, §1479,
  §1482, §1491, §1454, §1461, §1489, §1493, §1494, §1498, §1287, §1294, §1295, §1299, §1300, §1303, §1306, §1307, §1311, §1314, §1320, §1326, §1328, §1333, §1335, §1338, §1340, §1346, §1350, §1353, §1356, §1359, §1362, §1363, §1367, §1370, §1378, §1380, §1388, §1391, §1393, §1397, §1399, §1403, §1411, §1413, §1414, §1406, §1415, §1417, §1418, §1419, §1421, §1423, §1424, §1425, §1427, §1428, §1430, §1431, §1432, §1433, §1434, §1435, §1436, §1437, §1438, §1439, §1441, §1442, §1443, §1444, §1445, §1447, §1449, §1450, §1451, §1452, §1453, §1456, §1457, §1459, §1462, §1463, §1464, §1466, §1467, §1474, §1480, §1483, §1485, §1487, §1488, §1490, §1496, §1499, §1500, §1501, §1503, §1505, §1506, §1508, §1509, §1510, §1511, §1513, §1514, §1515, §1516, §1517, §1495, §1519, §1520, §1521, §1522, §1523, §1524, §1525, §1528, §1529, §1530, §1531, §1532, §1535, §1504, §1527, §1536, §1538, §1534, §1539, §1542, §1541, §1540, §1546, §1544, §1547, §1543, §1548, §1550, §1551, §1533, §1554, §1553, §1545, §1556, §1555, §1552, §1558, §1559, §1557, §1564, §1561, §1560, §1563, §1566, §1568, §1569, §1567, §1565, §1549, §1571, §1562, §1570, §1575, §1577, §1572, §1576, §1574, §1579, §1581, §1582, §1583, §1585, §1586, §1573, §1584, §1587, §1580, §1589, §1590, §1592, §1595, §1591, §1597, §1600, §1601, §1602, §1594, §1599, §1605, §1610, §1609, §1614, §1612, §1613, §1608, §1617, §1611, §1616, §1619, §1603, §1615, §1623, §1607, §1621, §1622, §1606, §1604, §1624, §1625, §1629, §1630, §1628, §1632, §1633, §1635, §1626, §1631, §1634, §1636 , §1627 , §1618, §1640, §1642, §1643, §1637, §1644 , §1641, §1620 §1639, §1646, §1648, §1651, §1654 , §1649, §1647 , §1650 , §1652, §1655, §1658 , §1659 , §1657, §1663, §1661 , §1662, §1638, §1660, §1665, §1667, §1668 , §1670 , §1666, §1671 , §1669, §1664, §1675, §1672, §1674, §1676, §1677 , §1673, §1678 , §1680, §1682, §1685, §1683 , §1686 , §1679, §1681, §1687 , §1688 , §1689, §1690, §1694, §1693, §1695, §1696, §1697, §1692, §1699, §1698, §1702, §1691, §1701, §1703, §1705, §1707, §1710, §1709 , §1706, §1704, §1713, §1711, §1708, §1720, §1718, §1715 , §1712, §1719 , §1717, §1723 , §1714, §1725, §1726 and §1727, §1732, §1733 and §1724 and §1735, §1740, §1738 and §1722, §1742 and §1730 and §1741, §1721 and §1734 and §1728 and §1746 and §1736 and §1752 and §1700 and §1744 and §1748 and §1745 and §1739 and §1747 and §1757 and §1684 and §1759 and §1750 and §1753 and §1656 and §1761 and §1758 and §1760 and §1766 and §1762 and §1767 and §1769 and §1772 and §1764 and §1763 and §1776 and §1771 and §1770 and §1773 and §1768 and §1777 and §1779 and §1775 and §1778 and §1774 and §1780 and §1781 and §1785 and §1788 and §1765 and §1784 and §1791 and §1790 and §1787 and §1789 and §1792 and §1786 and §1783 and §1796 and §1797 and §1794 and §1782 and §1795 and §1799 and §1802 and §1793 and §1798 and §1804 and §1800 and §1803 and §1805 and §1808 and §1801 and §1810 and §1809 and §1807 and §1812 and §1806 and §1815 and §1811 and §1814 and §1816 and §1822 and §1818 and §1813 and §1823 and §1821 and §1824 and §1820 and §1827 and §1819 and §1817 and §1829 and §1830 and §1826 and §1831 and §1833 and §1834 and §1828 and §1832 and §1835 and §1837 and §1825 and §1836 and §1840 and §1838 and §1844 and §1846 and §1841 and §1839 and §1842 and §1848 and §1845 and §1849 and §1847 and §1851 and §1854 and §1843 and §1855 and §1853 and §1859 and §1860 and §1856 and §1852 and §1857 and §1861 and §1862 and §1863 and §1850 and §1865 and §1864 and §1867 and §1870 and §1868 and §1871 and §1869 and §1866 and §1873 and §1872 and §1858 and §1874 and §1876 and §1877 and §1875 and §1879 and §1882 and §1878 and §1883 and §1884 and §1885 and §1880 and §1881 and §1888 and §1887 and §1891 and §1886 and §1889 and §1890 and §1895 and §1892 and §1893 and §1896 and §1894 and §1898 and §1900 and §1902 and §1904 and §1905, §1901 and §1906 and §1897 and §1903 and §1907 and §1910 and §1909 and §1911 and §1913 and §1899 and §1914 and §1918 and §1908 and §1916 and §1912 and §1915 and §1917 and §1919 and §1922 and §1923 and §1924 and §1925 and §1920 and §1926 and §1921 and §1928 and §1929 and §1931 and §1933 and §1930 and §1932 and §1934 and §1935 and §1939 and §1941 and §1940 and §1938 and §1937 and §1927 and §1943 and §1936 and §1945 and §1944 and §1942 and §1949 and §1950 and §1952 and §1951 and §1953 and §1955 and §1954 and §1948 and §1947 and §1957 and §1956 and §1946 and §1961 and §1958 and §1960 and §1962 and §1963 and §1959 and §1964 and §1966 and §1965 and §1969 and §1971 and §1970 and §1974 and §1973 and §1972 and §1975 and §1968 and §1977 and §1976 and §1967 and §1982 and §1980 and §1979 and §1981 and §1978 and §1987 and §1986 and §1983 and §1985 and §1989 and §1984 and §1990 and §1992 and §1991 and §1995 and §1994 and §1997 and §1999 and §1996 and §1993 and §2000 and §2001 and §2002 and §1988 and §1998 and §2005 and §2003 and §2004 and §2009 and §2008 and §2007 and §2012 and §2011 and §2006 and §2013 and §2014 and §2010 and §2017 and §2016 and §2018 and §2015 and §2020 and §2022 and §2019 and §2024 and §2027 and §2028 and §2023 and §2025 and §2021 and §2026 and §2030 and §2035 and §2031 and §2029 and §2033 and §2032 and §2034 and §2036 and §2037 and §2038 and §2039 and §2042 and §2040 and §2043 and §2048 and §2045 and §2052 and §2044 and §2041 and §2046 and §2047 and §2049 and §2053 and §2050 and §2056 and §2055 and §2058 and §2051 and §2057 and §2060 and §2061 and §2062 and §2054 and §2065 and §2059 and §2068 and §2064 and §2067 and §2070 and §2066 and §2063 and §2072 and §2073 and §2069 and §2071 and §2074 and §2076 and §2075 and §2078 and §2077 and §2081 and §2082 and §2086 and §2080 and §2083 and §2084 and §2088 and §2091 and §2089 and §2092 and §2090 and §2093 and §2095 and §2079 and §2094 and §2098 and §2085 and §2097 and §2096 and §2087 and §2101 and §2104 and §2103 and §2102 and §2100 and §2106 and §2105 and §2107 and §2109 and §2112 and §2108 and §2113 and §2110 and §2117 and §2115 and §2116 and §2119 and §2114 and §2118 and §2111 and §2123 and §2122 and §2126 and §2121 and §2120 and §2128 and §2131 and §2130 and §2132 and §2127 and §2134 and §2124 and §2136 and §2099 and §2138 and §2135 and §2125 and §2133 and §2137 and §2140 and §2129 and §2141 and §2142 and §2144 and §2149 and §2145 and §2150 and §2152 and §2139 and §2153 and §2147 and §2155 and §2156 and §2143 and §2151 and §2158 and §2148 and §2159 and §2160 and §2161 and §2165 and §2162 and §2164 and §2166 and §2170 and §2163 and §2146 and §2167 and §2157 and §2168 and §2154 and §2173 and §2171 and §2178 and §2177 and §2174 and §2172 and §2175 and §2179 and §2184 and §2185 and §2182 and §2169 and §2183 and §2186 and §2188 and §2176 and §2190 and §2180 and §2181 and §2191 and §2187 and §2194 and §2195 and §2197 and §2193 and §2192 and §2202 and §2196 and §2199 and §2198 and §2200 and §2205 and §2201 and §2204 and §2189 and §2212 and §2211 and §2210 and §2209 and §2208 and §2213 and §2203 and §2206 and §2207 and §2219 and §2215 and §2214, §2216 and §2220 and §2217 and §2222 and §2224 and §2226 and §2223 and §2229, §2231 and §2232 and §2234 and §2236 in delivery order (dependency-safe reorder; section
  numbers are this project's work order, not dissertation
  sections). Merge queue: remaining branch chains in
  dependency order (see `SECTIONS.md`).
- Outstanding counted hypotheses: **0** (headline theorems only;
  Lucas, 2026-12-15: scheme weight discipline carried,
  `SchemeTot1491` encryption/signing/generation total weight
  ≤ 1, retiring item 8 (LF mixed), count 7 → 6; Lucas,
  2026-12-16: former item 3, arising read runs align
  (`ReadRunsArisingBound1052`), carried in the headline, count
  6 → 5 by carry, not discharge; Lucas, 2026-12-17: former
  items 2 and 6 carried in natural execution-level form
  (`NaturalRead2213`, `NaturalSampled2213`, §2213), count
  5 → 3 by carry, not discharge; Lucas, 2026-12-17: former
  item 5, unified size (`SizeNatural1735`: arising trace
  length and readable clause count polynomially bounded), and
  former item 7, uniformity (`UniformityNatural1735`: one
  arising guard, both faces), carried in natural form
  (§1735, exactness §2214), count 3 → 1 by carry, not
  discharge; the boundary item was then kept counted — strongest
  remaining ask, close to the conclusion; Lucas, 2026-12-17:
  natural clock carried
  (`CarriedClock2271` = `NaturalClock2263`, §2271: arising
  program family's high excursions return within a polynomial
  clock), alongside items 2/3/5/6/7, not counted outstanding,
  count then stayed 1; Lucas, 2026-12-17: natural valid-append and
  signature disciplines carried (`CarriedValidAppend2285` =
  `NaturalValidAppend2283`: strategy appends valid interactions
  sampled independently of the history; `CarriedSign2285` =
  `NaturalSign2283`: signatures of low-equivalent payloads
  common, §2285), alongside the clock and items 2/3/5/6/7, not
  counted outstanding, count then stayed 1; Lucas, 2026-12-17:
  natural skeleton carried (`CarriedSkeleton2293`, §2293,
  relation corrected to boundary form, no post-reset carry),
  count then stayed 1; Lucas, 2026-12-17: natural presentation
  carried (`CarriedPresentation2310` = `NaturalCarry2309`,
  §2310: coupling-level common-coin realization plus support
  public dependence), retiring the boundary item **by carry,
  not discharge, count 1 → 0**; discharge attempts for every
  carry continue later).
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
the simulation invariant.  The outstanding count is now **0**, by
carry not discharge (items 2/3/5/6/7 and the clock,
valid-append, signature, skeleton and presentation disciplines
carried in natural form, 2026-12-17; the presentation carry
retired the boundary item last); this note changes no theorem
statement and discharges nothing.

Per Lucas's decision of 2026-12-17, following the global audit
(§§2233/2234), the paper-shaped / restricted headline's strategy
slot adopts the repaired coverage plus kernel form at the strategy
slot only (§2237, `StrategySlot2237` / `PaperShapedAdopted2237`):
per-sampled-history kernel form, faithful ppt kernel charging
output support per sampled history (`PptKernel2230`), and
input-charged coverage (`CoveredInput2233`).  Old ppt implies the
slot for kernels, the identity strategy is admitted (covered under
no old cost model), and the deviating strategy stays excluded by
the kernel form.  The CPA, EUF and guesser slots are unchanged —
`SupportsCoveredM` never occurs in `CPA_secure_pptM` /
`EUF_secure_pptM` — and the slot's input-relative output bound
makes the carried item-5 size discipline load-bearing for
polynomial output.  Model-repair adoption at one slot, not a
discharge; count then stayed 1 (boundary).

Per Lucas's decision of 2026-12-17, following §2263's pricing,
the Lemma 8 package also carries the natural clock
(`CarriedClock2271` = `NaturalClock2263`, §2271): an arising
program family's high excursions return within a polynomial
clock charged per high real step on the reachable set.  Carried
alongside items 2/3/5/6/7, not counted outstanding and not
discharged; count then stayed 1 (boundary).  Why it is mild: the
dissertation's model already includes polynomial-time
termination, and no cost model here charges excursion steps —
typing, size, the adopted strategy slot and valid-append
discipline provably do not supply it (§§2253–2263), so carrying
the clock makes the paper's implicit ppt-termination assumption
explicit, a modeling assumption about what polynomial-time
means, not a cryptographic assumption.  Consumers derive ppt
return (negligible non-return mass at polynomial fuel) and
reachable-stuckness exclusion from the carried form; the clock
is exhibited on the first-order fragment, so the carry is
inhabited there.  It is parametrized by arising family and
strategy, so it sits beside `CountedOne`, which is unchanged.


Per Lucas's decision of 2026-12-17, following §2283's pricing,
the Lemma 8 package also carries both natural disciplines
(§2285): valid-append (`CarriedValidAppend2285` =
`NaturalValidAppend2283`, the strategy appends valid
interactions sampled independently of the history) and the
signature discipline (`CarriedSign2285` = `NaturalSign2283`,
signatures of low-equivalent payloads at a label are sampled
from one common distribution).  Carried alongside the natural
clock and items 2/3/5/6/7, not counted outstanding and not
discharged; count then stayed 1 (boundary).  Why they are mild:
valid-append is the paper adversary's interaction discipline
stated at the kernel — one history-independent appendage
distribution serves both runs, so the extended slots are
common context in distribution and need no CPA pricing; it is
inhabited (identity kernel) and not implied by kernel form
(§2281's branching kernel), a modeling assumption about the
adversary, not a cryptographic one.  The signature discipline
is strictly weaker than message-independence (signing may
depend on public payload components), free when no integrity
categories arise, and says exactly that signatures do not
leak the secret part of a low-equivalent payload — the
integrity analogue of the confidentiality CPA already prices;
§2228's leak scheme shows CPA alone does not supply it.  The
alternative, restricting to integrity-free labels and a
valid-append strategy slot, would narrow the headline inside
the dissertation's model; both carries are inhabited on the
restricted fragment.  Consumers derive genuine history
indistinguishability preservation and the common-signature
`serialize` factorization from the carried forms.  They sit
beside `CountedOne`, which is unchanged.

Per Lucas's decision of 2026-12-17, following §2292's pricing,
the Lemma 8 package also carries the natural skeleton discipline
(§2293, `CarriedSkeleton2293`): at boundary-related pairs,
low-step successors have equal skeleton readout distributions —
the adversary-visible readable history, secret puts erased,
preserved in distribution.  The two-keystore relation is
corrected to boundary form (`RelBoundary2293`): the boundary
invariant (aligned, or post-reset with context agreement, equal
value types and a high label) plus equal public keys, genuine
interactions and equal skeleton readout, replacing `Rel2289`'s
configuration low-equivalence clause, which post-reset
successors do not satisfy; no post-reset low-equivalence
hypothesis is carried.  The carried discipline is stated over
the corrected relation (successors can be post-reset, so a
clause quantified only over low-equivalent pairs could not be
spent at the next step) and implies the priced form
`NaturalSkeleton2292` (= `SkeletonPres2290`); readable
preservation over the corrected relation implies it, so the
carry is exactly the distribution-level clause, strictly weaker
than supportwise readable agreement plus weight shape.  Carried
alongside the natural clock, the valid-append and signature
disciplines and items 2/3/5/6/7, not counted outstanding and
not discharged; count then stayed 1 (boundary).  Why it is mild: it
is the readable clause of the appendix invariant — readable
encryptions agreeing, a distributional statement in the paper's
probabilistic Lemma 8 — demanding nothing supportwise about
individual arising histories, which no consumer spends;
derivation from put-history agreement is blocked at schedule
level, and restricting to deterministic readable puts would
narrow the headline inside the dissertation's model.  Consumers
derive preservation of the corrected relation from the carried
form.  It sits beside `CountedOne`, which is unchanged.

Per Lucas's decision of 2026-12-17, following §2309's pricing,
the Lemma 8 package also carries the natural presentation
discipline (§2310, `CarriedPresentation2310` =
`NaturalCarry2309`): some coin, schedules and clause list
present the arising runs at coupling level with support public
dependence — one common appendage coin bound once per sample,
arising histories coupled to the coin-appended arising-puts
template with negligible equality bad mass, and guesser, coin,
contexts and plaintext schedules depending on the arising
sample only through the category public keys, at uniform slot
count with pointwise equal plaintext lengths over
gen-distributed category keys.  The boundary item is retired
**by carry, not by discharge**: outstanding counted count
**1 → 0**, every former counted item now carried in natural
form (`CountedZero2310` packages items 2/3/5/6/7 with the
presentation; clock, valid-append, signature and skeleton sit
beside it).  Why it is mild: an execution-level presentation
discipline about the runs that actually arise, in the paper's
probabilistic form — negligible coupling failure rather than
exact list equality, equal lengths the paper's clause at
schedule level — saying the adversary-visible presentation
smuggles no secret-key or secret-choice dependence into
guesser or schedule.  Derivation is blocked at the priced
points (coin-flip guesser, schedule mismatch, coin witness);
restricting the adversary to factorized guessers would exclude
a paper-shaped polynomial-time adversary and narrow the
headline inside the dissertation's model, and restriction alone
buys neither coupling realization nor factorization nor
gen-distributed keys.  Consumers derive the boundary carry
from CPA plus the carried presentation
(`boundary_of_countedZero2310`).  Discharge attempts for every
carry continue later; no carry is a proof from the primitive
guards.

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
headline quantifiers and checking which of the outstanding
hypotheses then become consequences rather than assumptions.

## The 0 outstanding counted hypotheses (all carried)

No counted hypothesis remains outstanding: every former counted
item is carried in natural form by Lucas's decisions, none
discharged, discharge attempts continuing. Exact statements are
in `HeadlineTheorems.lean` (`CountedZero2310` packages the
carried former items 2, 3, 5, 6 and 7 with the carried natural
presentation; clock, valid-append, signature and skeleton sit
beside it).

1. Boundary-gap negligibility — first boundary gap (when there
   are at least two hybrids) plus last-gap residual, jointly
   negligible (`BoundaryCarry1485`, consumer `consumer1485`).
   Carried as one hypothesis per Lucas's decision of
   2026-12-15, replacing former items 1+4, and kept counted
   while it was the strongest remaining ask, close to the
   conclusion itself. Retired 2026-12-17 **by carry, not
   discharge**, when Lucas carried the natural presentation
   discipline (`CarriedPresentation2310` = `NaturalCarry2309`,
   §2310), from which CPA derives the boundary carry
   (`boundary_of_countedZero2310`): count 1 → 0. The
   presentation itself is not derived from the primitive
   guards; deriving it remains under attack.
Former item 5, unified absolute size discipline, is retired by
Lucas's decision of 2026-12-17 to carry it in natural form:
arising trace length and readable clause count are
polynomially bounded (`SizeNatural1735`, §1735, exactness
§2214); the counted form `AbsoluteTraceAndClauseSize1024` is
derived from it in the headline file. Former item 7,
uniformity/ppt assembly, is likewise carried in natural form:
at genuinely arising instances the read skeleton is
deterministic enough and the uniformity data assemble, one
guard with both faces (`UniformityNatural1735`); the counted
faces `SkeletonDeterministicBoundArising1056` /
`UniformityArising1057` are derived from it. Carries, not
discharges; discharge attempts continue later.

Why these assumptions are mild: a polynomial-time execution
produces a polynomial-length trace with polynomially many
readable clauses. No cost model here charges output trace
length, label size and value types together, so the size
discipline is stated directly — the same family as the carried
scheme weight discipline, a modeling assumption about what
polynomial-time means, not a cryptographic assumption; the
counterexamples need a cost-model channel that emits
super-polynomial output for free. Uniformity is only demanded
at instances that genuinely arise and is vacuous elsewhere:
one arising guard supplying both the skeleton bound and the
uniformity data. Per-index bounds provably do not assemble
into it and the ppt predicate as formalised is only bounded
output, so the assembled guard is genuinely assumed, not
derived from CPA security; the formal caveat is that neither
was in the headline before, so the statement is stronger than
it was.
Former item 3, read-run alignment (`ReadRunsArisingBound1052`:
arising read runs align), is retired by Lucas's decision of
2026-12-16 to carry it in the headline in that natural form.
Former items 2 and 6 are retired by Lucas's decision of
2026-12-17 to carry them in natural execution-level form:
version-mismatched reads contribute only negligible CPA
advantage, uniformly over the read index (`NaturalRead2213`),
and version-mismatched sampled puts contribute only negligible
sampled-wrapper advantage (`NaturalSampled2213`). The headline
carries the natural statements; the counted forms consumers
spend are derived from them (§2213: exactly the counted
strength). These are carries, not discharges; discharge
attempts continue later.

Why these assumptions are mild: uniformity over the arising
reads and sampled puts is a modeling assumption about version
discipline — a read or put whose version does not match the
current version map should not be usable to gain advantage, at
any arising index, not merely at each index separately. It is
not proved from CPA security: per-index negligibility, which
simulation/CPA reasoning delivers, does not imply the uniform
bound (§2213 spike witness), so the uniformity is genuinely
assumed. Honest caveat: inhabitation is so far exhibited only
at the degenerate empty-encryption scheme; proper-scheme
inhabitation remains open. The formal caveat is that these
were not in the headline before, so the statement is stronger
than it was; but if the paper's model implicitly treats
version-mismatched interactions as unusable uniformly, carrying
them is faithful rather than a new cryptographic assumption.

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
  original statements, corrected proved forms, counted 0
  (all carried).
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
