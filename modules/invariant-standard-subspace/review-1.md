# Review 1 of invariant-standard-subspace

Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (xhigh). 2026-12-23.

Verdict: ACCEPT

## Findings

1. **nit**, preamble of the proof: "0 ≤ T ≤ 1 means that …" restates `loewner-order`. Cite `\dref{loewner-order}` and add it to the inputs.
2. **nit**, remark: besides steps 9 to 12, also steps 1, 2 and the first formula of 13 are repeated from `standard-subspace-modular`
   (there steps 1, 4 and 19). In Lean, share the facts on k_z(X), with the values at ±i, through `ForMathlib/`.

No blocker, no major, no minor.

## Checked

**Statement.** It is Longo I, Proposition 2.1.10 (`refs/longo/LN-Part1.pdf`), with the names exchanged: Longo's K ⊂ H is L ⊆ K here. Longo assumes
Δ^{it}L = L for all t. The inclusion for all t is the same, since −t is included. Both spaces are standard in both versions. The assumption that L is
cyclic is needed (L = 0 is invariant), and the proof uses it: X₁ is injective in step 18. The Lean statement `eq_of_modularUnitary_invariant` agrees with the
type in `module.toml` and with the TeX. `modularUnitary K t` is Δ_K^{it} (see the review of `standard-subspace-modular`). All cited inputs are declared.

**Proof.** The argument is not Longo's, which goes through a core of Δ^{1/2}. All 19 steps re-derived. The points of the task:
- *Steps 4 to 6.* QP = Q and PQ = Q split into linear and antilinear parts: B₁B = X₁ − X₁X = X₁Y and BB₁ = X₁ − XX₁ = YX₁. The order of the
  factors is right, and no commutation of X and X₁ is used here.
- *Step 8.* D(t)L ⊆ L and D(−t)L ⊆ L give D(t)Q = QD(t). D(t) is complex linear, so it commutes with both parts of Q.
- *Steps 9 to 12.* The ends of the spectrum and the difference quotient, as in the other module. ±i are in the open strip |Im z| < 2.
- *Step 13.* D(−t)XY = g_t(Y)g_{−t}(X) by the equation of `strip-generator-calculus.basic` for X and for Y. The second equality of the step, D(−t) on the
  right of (XY)², has its own proof in ⟨2⟩3 and is needed in steps 15 and 16.
- *Step 14.* k_i = p²e^{−ℓ} = x(1−x)³ and k_{−i} = p²e^{ℓ} = x³(1−x).
- *Step 15, linear A.* Φ(t) = (XY)²D(−t)AD(t)(XY)²v is constant. At i: XY³AX³Y = X²Y²AX²Y², that is XY²(YAX)X²Y = XY²(XAY)X²Y. XY² is
  injective and X²Y has dense range, as products of commuting injective self-adjoint operators. So YAX = XAY, and AX = XA.
- *Step 16, antilinear A.* z ↦ AN(−z̄)v is holomorphic: the increment −h̄N′(−z̄)v goes to −hAN′(−z̄)v. On ℝ, −t̄ = −t, so Φ is the same constant. At i,
  −z̄ = i, so both factors are XY³, and XY²(YAY)XY² = XY²(XAX)XY². So YAY = XAX, and A − AX − XA = 0. This agrees with the example A = B, where BX = YB.
- *Step 18.* B₁B·BB₁ = X₁Y²X₁ = X₁²Y², and also B₁(XY)B₁ = YB₁YB₁ = YXB₁² = XYX₁Y₁. The difference is X₁Y(X₁Y − XY₁) = 0. X₁Y is injective
  as a composition of injective maps. X₁Y = XY₁ gives X₁ = X because X and X₁ commute.
- *Step 19.* E = P − Q = B − B₁ is antilinear, E² = P − Q − Q + Q = E, and the square of an antilinear map is linear. So E = 0.
- *Identity theorem.* The strip is open and connected, and ℝ∖{0} accumulates at 0. The hypotheses of `mathlib-identity-theorem` are met.

**Numerically**, for one random standard subspace of ℂ³: the real space of linear maps that commute with D(0.3) and D(1.1) has dimension 6 and all of
them satisfy AX = XA. That of antilinear maps also has dimension 6 and all satisfy AX = YA, both to 1e−15. The values N(±i) agree as well. The theorem itself
has no test in finite dimension, because there L ⊆ K standard have the same real dimension.
