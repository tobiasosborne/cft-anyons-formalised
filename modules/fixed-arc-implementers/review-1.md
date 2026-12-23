# Review of fixed-arc-implementers
Module: fixed-arc-implementers. Commit of the reviewed text: 652e2548 (worktree fixed-arc).
Reviewer: Claude Opus 5.6 (high). Date: 2026-12-23.
Verdict: ACCEPT

## Findings
None.

## Checked
- Statement. The Lean type says the words. It holds for every subgroup G of homeomorphisms, and it uses only (D2), locality, covariance and strong continuity of the Möbius representation. Neither (D1), (D3), positive energy nor cyclicity enters, and no duality.
- <2>1. The matrix (0,-1;1,-r) has determinant 1 and sends r to infinity. The case r = infinity is treated. The complement of a proper arc has nonempty interior by definition, so r exists.
- <2>2, <2>3. The maps contract (a,b) to its centre, the closure is inside, and conjugation keeps both properties.
- <1>3. The complement of I is closed, so it contains the closure of the moved points, and it lies in the complement of the closure of m_nI, which is the interior of the complement. The inclusion required by (D2) is in the open complementary arc, and it holds. If g = 1 the set is empty and nothing changes.
- <1>5. The estimate is right: the first term is U_0(m_n)a(U_0(m_n^-1)ξ - ξ).
- The declared inputs cover every definition used.
