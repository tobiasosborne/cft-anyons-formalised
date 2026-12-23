# Review 1 of index-lower-bound
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, interface: the statement uses x ≥ 0 and cx ≤ E(x), but `loewner-order` is not an input and is not cited. Add it.

No blocker, no major, no minor.
## Checked
**Statement.** Judged on its own, there is no upstream row. True for n = 0 and for every sign of c. For n = 1 it says c ≤ 1, which is
E(1) = 1 at a unit vector. For c > 1 the hypotheses contradict each other, since H ≠ 0. H ≠ 0 is needed: on the zero space every c is
allowed. For n ≥ 2 the isometries force H to be infinite-dimensional, so no finite-dimensional case with n ≥ 2 is covered.

*The isometries are needed.* N = ℂ, M = M_d, E = tr/d has c = 1/d (x ≤ tr(x) for x ≥ 0), and the d² Weyl unitaries satisfy
E(u_i*u_j) = 0. So nc = d > 1.

*The bound is sharp.* For N = B(K)⊗1, M = B(K)⊗M_d with K infinite-dimensional and E = id⊗tr/d, the same unitaries give n = d², and the
best constant is 1/d². I computed the operator X of the proof for d = 2, 3 with s_i the unit columns of length d²: XX* = n,
(id⊗tr/d)(X*X) = Σ s_i s_i*, and the largest c allowed by X*X is 1/n.

**Lean type.** Same statement. `IsNormalExpectation N M E` has the subalgebra first, as in `Defs/FiniteIndex.lean`. The bound is asked on
M only. `Nontrivial H` is H ≠ 0. The relations of the s_i are star (s i) * s j, the right side.

**Steps.** ⟨1⟩3: XX* = Σ u_i (s_i*s_j) u_j*, uses the relations of the s_i and u_i u_i* = 1. ⟨1⟩4: X*X = Σ s_i (u_i*u_j) s_j*; the outer
factors are in N, the middle one in M, so `bimodule` applies with b = s_i and c = s_j*, and u_i*u_i = 1 with `of_mem` gives the diagonal.
The order of the factors is right. ⟨1⟩5: p is a projection. ⟨1⟩6 needs X*X ∈ M and X*X ≥ 0, both from ⟨1⟩2. ⟨1⟩7: η = X*ξ gives
c n² ≤ n for either sign of c. Normality, `map_star` and `nonneg` of E are not used.
