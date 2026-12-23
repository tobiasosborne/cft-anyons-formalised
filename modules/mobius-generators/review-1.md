# Review 1 of mobius-generators
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, output `conj_translate_le`: the words also say that the map is `x ↦ x/(1+ax)`, which the Lean type does not. The clause is true and proved in <1>12, <2>1, so nothing is wrong. Put it in
   parentheses as an explanation, so that nobody expects the formula from the Lean theorem.
2. **nit**, step <1>12: `a` is not introduced, and <2>2 uses `a ≥ 0`. Begin with "Let a ≥ 0".

For the Lean prover, not findings: <1>1 exists only as the private `eq_of_mobius_smul_eq` in `Defs/MobiusAction.lean`, but <1>9 and <1>11 follow from the matrices without it. <1>15 is the public
`ProperArc.eq_ofIoo_of_infty_mem_interior_compl`, and the preservation of complementary arcs is `mobius_smul_compl`. `SL2.transvection_induction`, which the remark names, is in the pinned Mathlib.

## Checked
- Statements against the Lean types and the bodies of the definitions in `Defs/MobiusAction.lean` and `Defs/ProperArc.lean`. Apart from finding 1 all seven agree. `≤` on arcs is inclusion, `•` is the direct
  image, products act with the right factor first, and `compl` is the interior of the complement. No hypothesis is missing: `transitive` includes the arcs through ∞, `dilate` and `dilate_half_turn` hold for all real s,
  and the sign conditions of `translate_le` and `conj_translate_le` are the needed ones (for a < 0 both inclusions fail). The types that reeh-schlieder and standard-net-duality declare as inputs are the same.
- Rotation. The database matrix at π is `[0,1;-1,0]`, at -π its negative, so one class. It acts by `x ↦ -1/x`, and the Cayley image changes sign, as a rotation by π must.
- Modulo ±1. Classes are only compared through a representative or its negative (<1>3, <1>11). In <1>1 the case `a = d = -1` is covered. In <1>13 the formula and the condition `c ≠ 0` do not depend on the sign of the representative.
- <1>5 and <1>6: the point a and ∞ are not interior, so the complementary arc is the open half-line without ∞. <1>7 and <1>8: both inclusions are shown.
- <1>9, <1>11, <2>2 and <2>4 of <1>13, and the formula of <1>16 by symbolic computation. In <2>2 the upper right entry is `(ad-1)/c = b`. For `c = 0` the determinant gives `d ≠ 0`, so `gL(1)` falls under the case
  already done, also for `b = 0` and for the unit.
- a = 0: `T(0)` is the unit, and `translate_le` and `conj_translate_le` are equalities. For a > 0, `L(a)P = (0, 1/a)`, which lies in P, and the pole `-1/a` is not in P.
- <1>12: `T(-a)P = (-a,∞)`, its complementary arc is `(-∞,-a)`, and applying the half turn twice uses only `R(-π) = R(π)` and the involution. The signs are right.
- <1>14 to <1>17: a proper arc has a nonempty complementary arc by definition. Moving one of its points to ∞ makes the arc bounded, also when I contains ∞ or has ∞ on its boundary, because the point is
  chosen in the interior of the complement. If ∞ itself is in the complementary arc, the unit may be chosen. In <1>15 openness and connectedness pass to ℝ, which is open in the circle with the induced topology.
- The recipe of <1>17 numerically on 506 arcs, among them arcs through ∞, arcs with ∞ as either end point and one arc that is almost the whole circle: at five sample points of P each, the image lay in the arc.
- No cycle: <1>13 uses only <1>2 and <1>11, and <1>17 only <1>14 to <1>16. Every cited definition is declared as an input, and there is no literature truth. The prose follows the same argument and has no further claim.
