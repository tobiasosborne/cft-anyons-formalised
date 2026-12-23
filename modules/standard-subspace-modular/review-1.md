# Review 1 of standard-subspace-modular

Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (xhigh). 2026-12-23.

Verdict: ACCEPT

## Findings

1. **nit**, `notes` in `module.toml`: "the values JΔ^{-1/2}… on the upper line" is not the value. For y ∈ K the value at t + i/2 is
   Δ^{−it}Δ^{1/2}y = Δ^{−it}Jy = JΔ^{−it}y. Write "JΔ^{−it}y". The outputs and the proof do not use this.
2. **nit**, preamble of the proof: "0 ≤ T ≤ 1 means that …" restates `loewner-order`. Cite `\dref{loewner-order}` and add it to the inputs.
   The two agree, since ⟨v, Tv⟩ is real for self-adjoint T. The same holds for `invariant-standard-subspace`.
3. **nit**, for Lean: `invariant-standard-subspace` repeats steps 1, 4, 15 to 18 and the first formula of 19. Its remark names only 15 to 18.
   Put the facts on k_z(X) for 0 ≤ X ≤ 1 (membership in C([0,1]), the derivative, the bound, the values at ±i) in `ForMathlib/`, so that no
   module uses a declaration outside its interface.
4. **nit**, for Lean: step 3(a) for complex-linear A follows from `tendsto_cfc_comp_sub_apply` in
   `lean/CftAnyons/ForMathlib/FunctionalCalculusIntertwining.lean` with constant families. Only the antilinear case (b) is new.

No blocker, no major, no minor.

## Checked

**Statements.** Read before the proof, against the definitions and against Longo I, Section 2.1.
- With Δ and J of K, x = Px gives Bx = Yx, and B = J(XY)^{1/2}. So Jx = Y^{1/2}X^{−1/2}x and Δ = Y/X. Since `stripUnitary X t` is X^{−it},
  `modularUnitary K t` = Y^{it}X^{−it} = Δ^{it}. The orbit Δ^{−it}y continues upwards, so the −t in `strip` is right.
- The types in `module.toml` agree with the seven Lean statements in the worktree `haag-duality` (compared by script, up to white space). The Lean
  statements say what the TeX statements say: `starProjection` is the projection for Re⟨x, y⟩, the scoped real inner product of `ClosedSubmodule`.
  Mathlib's `symplComp` is (iK)^⊥, `IsCyclic` is a closed supremum, `DiffContOnCl` on the open strip gives continuity on the closed one, and the closure
  in `strip` is taken in H for vectors of K, which is density in K.
- H = 0 and spectrum 1/2 in X (there Δ = 1) cause no trouble.
- Every `\dref`, `\mref`, `\tref` of the proof is a declared input, and every declared input is cited.

**Proof.** All 23 steps re-derived. The points of the task:
- *Step 3(b), Bf(X) = conj(f)(Y)B.* An antilinear A conjugates the coefficients, conj(q)(x) = Σ conj(c_j)x^j holds for real x, and
  A(f−q)(S) + (conj(q)−conj(f))(T)A has norm at most 2δ‖A‖. The Bernstein estimate of step 2 is right: the tail is at most
  2m/(4nη²) ≤ δ/2 for n ≥ m/(δη²). B satisfies the hypothesis with S = X, T = Y, and with S = Y, T = X.
- *Step 5.* The signs in ⟨2⟩2 and ⟨2⟩8, both formulas in ⟨2⟩3, and P_{K′} = 1 + B − X = Y + B.
- *Steps 6 to 14.* Each identity is tested on a dense range (X, Y) before the cancellation. BV_{−t}U_t = U_tBU_t = U_tV_{−t}B is right.
- *Ends of the spectrum, steps 15 to 18.* e^{|ℓ|} ≤ 1/p, so |k_z| ≤ p^{2−a} and |k′_z| ≤ ε^{−1}p^ε with positive exponents. Both tend to 0 at 0 and 1.
  The estimate uses c = a + |h| + ε ≤ 2. The bound ‖N(z)‖ ≤ 1 holds on all of |Im z| < 2, which contains the closed strip 0 ≤ Im z ≤ 1/2.
- *Step 19.* D(−t)XY = V_tY·U_{−t}X = g_t(Y)g_{−t}(X), with symbol p·e^{itℓ}. The equation U_tX = g_t(X) of `strip-generator-calculus.basic` is applied to X
  and to Y, both injective and between 0 and 1. k_{t+w}p² = k_tk_w holds, also at the ends.
- *Both lines of `strip`, steps 20 to 22.* Lower line: N(t)x = D(−t)(XY)²x, and (XY)²x ∈ K. Upper line: q = k_{i/2} = p²((1−x)/x)^{1/2} is real,
  (1−x)q(1−x) = xq(x), so BN(i/2)x = XN(i/2)x and Y + B fixes N(i/2)x. Then D(−t) = D_{K′}(t) preserves K′.
- *Density, step 23.* P commutes with (XY)², so (XY)²u_n → x gives (XY)²Pu_n → Px = x with Pu_n ∈ K.

**Numerically**, for one random standard subspace of ℂ³ (eigenvalues of X: 0.103, 0.5, 0.897), to 1e−15: BX = YB, B² = XY, P_{K′} = Y + B, D(t)P = PD(t),
N(t) = D(−t)(XY)², N(t + i/2) = D(−t)N(i/2), and N(t + i/2)K ⊆ K′. The control N(−i/2)K ⊆ K′ fails (1e−2), so the sign of the strip is
tested. On a grid in x the left side of step 17 was at most 0.1 of the bound for 200 random pairs z, h.
