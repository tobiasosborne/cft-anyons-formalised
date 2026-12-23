# Review 1 of fixed-point-diffeos
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.

Verdict: ACCEPT

## Findings
1. **nit**, statement of covariant: the hypothesis that G is a symmetry group of A is redundant. The proof uses of it only uΩ = Ω
   (<1>3, <1>4), and this follows from clauses (i) and (iv) of `fixed-point-net`: Ω = jω is in the range of j. The statement
   is correct, only slightly weaker than what is proved. Drop the hypothesis or say so in the remark, which speaks of phase only.

No blocker, no major, no minor.

## Questions of the orchestrator
- **Is s ↦ χ(g_s) locally constant, for infinite G too?** Yes. The argument fixes one u ∈ G, and the size of G never
  enters. For fixed s_0 the function φ(s) = |⟨U(g_{s_0})Ω, U(g_s)Ω⟩| is continuous on [0,1] with φ(s_0) = 1, so it is not
  zero near s_0. There both vectors are eigenvectors of the unitary u with a nonzero inner product, so the eigenvalues
  agree. χ itself is never assumed continuous. The neighbourhood depends on u, which does no harm.
- **The hypotheses of `circle-net-projective-continuity`.** Met exactly, with n = 1 and S = [0,1]. The definition asks for F defined on all of
  ℝ × ℝ and smooth at each point of S × ℝ, and F(s,t) = (1−s)t + sf(t) is smooth on all of ℝ × ℝ. It asks for members g_s of the
  diffeomorphism group with g_s(e(t)) = e(F(s,t)) only for s ∈ S, which <1>6 gives.
- **The end points.** Covered. S may be any subset, so S = [0,1] is allowed, F is smooth across s = 0 and s = 1, and continuity
  is claimed on S only. For s outside [0,1] the map F(s,·) need not be a diffeomorphism, and none is claimed.
  ∂_tF is 1 at s = 0 and f' > 0 at s = 1.
- **The lift of an arbitrary member.** Covered. Every g in the group has a lift f by definition, and any one of them
  serves, also one far from the identity such as t + 5: the family then runs through rotations, and still g_0 = 1 and g_1 = g.
  f' > 0 is derived from the smooth inverse and not assumed. χ depends on g_s ∈ Diff and not on the lift, so
  the choice of f does not matter.
- **covariant: the four clauses with one V.** Yes. V(g) is the restriction of U(g), fixed once in <1>12.

  | Clause of `diffeomorphism-covariant-net` | Step |
  |---|---|
  | (i) local implementers (D1), (D2), (D3) | <1>13, <1>14 |
  | (ii) projective continuity | <1>15 |
  | (iii) commutant of B(I) when g fixes I | <1>16 |
  | (iv) Möbius maps up to a phase | <1>17 |

  The U in all of them is the single map given by `equivariant-diffeomorphism-covariance`, whose properties (i) to (iv) hold together with (v).

## Checked
- <1>2: χ(g) is determined by g and u, since U(g)Ω ≠ 0 is an eigenvector. So "choose" is harmless.
- <1>4: (D3) for g = h = 1 gives U(1) = z·1, hence χ(1) = 1. This is needed because U(1) = 1 is not part of the definition.
- <1>5, with the inner product conjugate linear in the first slot, as `\ip` is declared.
- <1>6: F(s,·) commutes with the shift by one, is strictly increasing, onto, and has a smooth inverse by the inverse function
  theorem. Both maps descend to the circle, so g_s is a homeomorphism with a lift as the definition asks.
- <1>11 to <1>13: products of operators that commute with G commute with G, so U(g)aU(g)* has a restriction. Both inclusions of (D1)
  are shown. The support condition in (D2) and the point condition in (iii) concern g only and pass over unchanged.
- <1>14 (D3) and <1>17: the phase for V is that for U. In <1>17 the same g serves A and B.
- The remark on phase is right: (D1), (D2), the covariance and the invariance of the algebras are not used.
- Hypothesis (v) is visible in the statement of phase, and in covariant through the cited definition. It is an assumption on A,
  not something this module proves.
- The words and the Lean types of both outputs agree. No Lean build was run and the verdict does not rest on the Lean file.
