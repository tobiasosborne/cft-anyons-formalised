# Review 1 of indicator-cylinder-net
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

No blocker and no major.

## Findings
1. **minor**, `db/truths/cylinder.toml`, `mathlib-change-of-variables-real-line`: the statement says "Let s ⊆ ℝ be Lebesgue
   measurable". The recorded signature has `MeasurableSet s` for the standard measurable structure of ℝ, which is the
   Borel σ-algebra. The Lebesgue version is true, but it is stronger than the cited theorem. Repair: write "Borel" for
   "Lebesgue measurable". Step <1>5<2>4 uses the theorem only for the complement of a finite set, so the proof does not change.
2. **minor**, step <1>5<2>4: two hypotheses are used without being named. The set ℝ∖Z_h is Borel because Z_h is closed (<2>1),
   and injectivity on it is part of the bijection in <2>3. The derivative of <2>3 is two-sided, so it is also the derivative within
   ℝ∖Z_h. The Lean prover has to supply all three.
3. **nit**, steps <1>2 and <1>11 to <1>12: N is an index set in <1>2 and the net from <1>3 on. S is an operator in <1>2<2>3 and S(I) a
   set of operators from <1>3 on.
4. **nit**, step <1>13<2>1: δ^k is used without \dref{cylinder-deck}; it is reached only through \dref{double-cone}.
5. **nit**, closing remark, item (5): `Set.image_centralizer` is not in Mathlib. It is in the library file
   `lean/CftAnyons/ForMathlib/CentralizerImage.lean`, which the Lean file must import.

## Checked
**Statement.**
- The Lean type of the output elaborates against the present definitions. In a scratch file its first four clauses were passed,
  unchanged, to `CylinderNet.generated_by_time_translates` as `hcov`, `hin`, `hsa` and `hV` (with V(s) coerced to an operator), and
  Lean accepted them. They are exactly the four hypotheses of that theorem.
- The last clause uses the same translation `(· + (s, s)) ''` as that theorem. Lean also confirmed that a net with all
  `algebras O` equal to one M violates the clause, so every constant net is excluded. The clause further forces V(s) not to normalise A(O)
  for the s and O it names, so V is not trivial.
- Prose statement and type agree. That O+(s,s) is a double cone is the binder O' in Lean. The statement claims no group law, no
  continuity of V, and no positive energy, and the notes say so.

**Directions and signs.**
- U_g = W_h with h = k⁻¹ gives W_h M_E W_h* = M_{τ_h⁻¹(E)}, and τ_h(x) ∈ E means g⁻¹·x ∈ E, so the indicator of E goes to that of gE. I
  re-derived this and tested it numerically for the rotation by 1 and E = (0,1). The reverse inclusion <1>7<2>3 is <2>2 for g⁻¹ with W_k = U_g*, as claimed.
- The identities of <1>5(b) and C(Rot_s·x) = e^{is}C(x), with the matrix of the database, were re-derived and tested on random
  matrices, points and angles (error below 10⁻¹³).
- Rot_π has rows (0,1), (−1,0) and acts by x ↦ −1/x. It sends (0,1) onto (−∞,−1).
- The time translation adds s to a_L, and the left arc is read off a_L. So the left arc moves by Rot_s, counterclockwise, which agrees with
  `DoubleCone.leftArc_image`. The first map φ_R plays no role.

**The point at infinity.**
- N(I) sees only I ∩ ℝ, which is open in ℝ. If ∞ ∈ I, the rational intervals of <1>11 still cover I ∩ ℝ, and only that is needed. They
  need not exhaust I. The closure of (r,s) in the circle is taken inside the compact set [r,s].
- In <1>7 the point sent to ∞ is the point of Z_h. The convention τ_h = 0 there can put it into τ_h⁻¹(E), and <1>3(c) removes it as a
  null set.
- In <1>12, E∖(E₁∪E₂) ⊆ {p} ∩ ℝ, which is empty for p = ∞. The Lean definition asks nothing else of I₁ and I₂, and both lie in I.

**The other steps.**
- <1>2: the argument for T and T* gives both M_E T = M_E T M_E and T M_E = M_E T M_E. The empty family is covered.
- <1>3: the bicommutant identities, and commutation for all pairs of arcs, not only disjoint ones.
- <1>5(c),(d) and <1>6: independence of the representative, the isometry, and unitarity from W_h W_{h⁻¹} = 1. The value 0 of w_h on Z_h does no harm.
- <1>8 to <1>10: against `CylinderNet.Implements`, `IsMobiusCovariant` and `IsTimeCovariant`.
- <1>13: K commutes with S(J), hence with N(J), and M_(0,1) ∈ N((0,1)) does not commute with K.
- The ground truth: name, file, line 47 and signature agree with the Mathlib source in the checkout. Only the word in finding 1 differs.

Not checked: the closing remarks for Lean beyond the existence of the named declarations, and the finite-dimensional claim in the notes
beyond a reading of the audit's argument. Neither is used in the proof.
