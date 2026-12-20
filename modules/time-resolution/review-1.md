# Review 1 of time-resolution
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-20.

Verdict: ACCEPT

The output is true as typed, and it is the right form for `averaged-probes`. I re-derived every step and found no gap and
no step that needs a new idea. The findings are one minor on the interface notes and three nits.

## Findings

1. **minor**, interface notes (no step): what is said about the two other cases of the source's (4) is imprecise.
   - Adjoint. The adjoint of ∫ f_ε(t) U_t dt is ∫ conj(f_ε(−t)) U_t dt, so "the adjoint" in (4) needs the kernel
     u ↦ conj f(−u), not the conjugate of f. The conjugate without the reflection is what the adjoint of an averaged
     *probe* needs (`smeared-probe.adjoint`), so `hres'` in `averaged-probes` is right.
     Repair: say "conj f for adjoints of averaged probes, conj f(−·) for the adjoint in (4); both are integrable with
     integral 1, and the largest of the finitely many ε⁰ serves them all".
   - Represented evolution. `represented-agreement` covers physical vectors only. The represented form of (5) uses (4) at
     A Jξ, which may leave J𝓗. It therefore also needs ‖(1 − j_k j_k*) ζ‖ → 0 for ζ ∈ G, that is the dense union of the
     stages. With it the difference in (4) is at most ‖f‖₁ ‖(1 − j_k j_k*) ζ‖ and no new width is needed.
     Repair: add this to the sentence in the notes that says (4) on all of G is not stated here.
2. **nit**, output type: `(P.emb k).toContinuousLinearMap† ζ` does not parse as an application, because `†` is a postfix of
   precedence 1000. Write `((P.emb k).toContinuousLinearMap†) ζ` or `ContinuousLinearMap.adjoint _ ζ`, as the library does.
   The same holds for `P.limitEmb`, and in `averaged-probes`.
3. **nit**, output type: the adjoint on `K k` needs `CompleteSpace (K k)`, which is not an instance for a finite-dimensional
   space. The file needs the local instance of `Defs/HeatLimit.lean`, as `HeatFunctions/Cfc.lean` has it.
4. **nit**, ⟨1⟩9⟨2⟩2: the detour through the integral and `smeared-probe.eigenvector` is correct but not needed in Lean. The
   calculus acts on an eigenvector directly (see the list below). If Lean takes that way, the input `eigenvector` becomes
   unused and can be dropped from the interface. It is in the same Lean file as `multiplier`, so no import changes.

## Checked

**The statement, before the proof.**
- (a) G = ℂ², 𝓗 = ℂ, X_k = diag(x, e^{-k}). The average is diag(F(−ε_k a), F(−ε_k k)) with a = −log x and
  F(x) = ∫ f(u) e^{-iux} du. The claim holds if and only if F(−ε_k k) → 0. So ε_k k → ∞ suffices, ε⁰_k = k^{-1/2} works, and
  every ε_k ≥ ε⁰_k with ε_k → 0 works too. The width 1/k fails (the second entry stays F(−1) for this k-independent f), and
  k^{-3/2} fails. So the lower bound is a real condition, and the statement rightly promises no prescribed width.
  Numerically, with f(u) ∝ e^{-u}(1 + iu) on u > 0 (complex, not of compact support): the norm error at k = 10², 10⁴, 10⁸ is
  0.109, 0.011, 0.0001 for k^{-1/2}, constant 0.354 for 1/k, and tends to 1 for k^{-3/2}. For stages in ℂ³ whose ranges are
  rotated against J by an angle 1/E, with the third level at energy E → ∞, the widths E^{-1/2} and E^{-3/4} converge and 1/E
  does not. Script: `scratch/time-resolution/review/test.py`.
- (b) 𝓗 = 0: then all heats tend to 0 and the claim is that the averages tend to 0 strongly. True, since g_ε(X_k) → 0 in
  norm at fixed ε. K_k = 0 for some k: the term is 0, and nothing is divided by a dimension. K_k = 0 for infinitely many k
  forces X = 0 and so 𝓗 = 0. ζ ⊥ ran J: the limit is 0, and the proof's bound is ‖ζ‖/m(k).
- (c) Only integrability and ∫ f = 1 enter. The bound is ‖f‖₁, which may exceed 1, and it is used as such.
- (d) `(ε k : ℂ)⁻¹ * f (t / ε k)` is f_ε for ε k > 0, and 0 < ε₀ k ≤ ε k gives this for every k. No junk division occurs.
- (e) No junk integral. The kernel is integrable for ε k > 0, t ↦ U_t ψ is continuous and bounded, and K_k is complete.
  `smeared-probe.multiplier` states the integrability.
- (f) ε₀ depends on P and f only, then ε, then ζ ∈ G. Not vacuous: ε = ε₀ is admissible, `HeatLimit.exists_const` gives heat
  limits, and in example (a) J J* is neither 0 nor 1. Not trivial: 1/k fails there.

**Against the source.** (4) is claimed for the actual and the represented evolution, with adjoints, along one sequence ε_k ↓ 0.
- The robust form gives the common sequence for finitely many kernels, by the maximum. This replaces the source's diagonal
  choice over versions and adjoints, and separability is not needed because the convergence at fixed ε is in norm.
- Monotone: sup_{j ≥ k} ε⁰_j is nonincreasing, at least ε⁰_k, and tends to 0. So "↓" is not lost.
- The temperature: X = e^{-βH} gives stripUnitary X t = e^{itβH}, so the widths here are the source's divided by β. The source's
  common shift H + c only multiplies the average by phases that tend to 1.
- Not covered is the represented evolution on all of G (finding 1), as the notes say.
- `averaged-probes`: `resolution` for f gives `hres` literally, and for u ↦ conj f(u) it gives `hres'` literally after
  beta reduction, with `integral_conj` for the integral. `hε0` follows from ε₀ k ≤ ε k.

**Other filters.** For a general filter the statement is false, already because of ε₀. Along a pure filter at i,
ε₀ → 0 means ε₀ i = 0. Along `atTop` on ω₁ no positive function tends to 0 either. The proof works along any filter l that has
some u : ι → ℕ with `Tendsto u l atTop`: take the greatest m ≤ u(i) for which i is in the eventual set of m. No module asks for it.

**Steps.**
- ⟨1⟩1, ⟨1⟩2: correct. `mathlib-riemann-lebesgue` at w = x/2π is exactly the limit claimed, and it covers both signs of x.
- ⟨1⟩3: `symbol` at E = 0 gives a bundled g : C(Icc 0 1, ℂ) with g 0 = 0 and the integral with `0 + log y`. This is the same g
  and the same formula that `multiplier` takes as `hg`, and both `multiplier` and `functions` apply it as
  `cfc (fun z ↦ Set.IccExtend zero_le_one g z.re)`. No conversion is needed.
- ⟨1⟩4: near y = 0 the case |log y| ≥ 2R/ε₁ uses only |F| < η/2 at both points, since ε > ε₁/2. The other case has
  |ε log y − ε₁ log y| < δ strictly. So the estimate is uniform in y, and ρ depends on ε₁, R and δ only.
- ⟨1⟩5, ⟨1⟩7: `functions` asks for `IsCompact 𝒦` in C(Icc 0 1, ℂ) and `g 0 = 0` on 𝒦, and it returns one eventual set for all
  g ∈ 𝒦. S_{1/m} is compact as the image of [1/m, 1], a nonempty interval for m ≥ 1.
- ⟨1⟩6: the hypotheses of `multiplier` hold. The extended trace norm of X_k is finite by `trace-in-bases.finite`.
- ⟨1⟩8: (a) to (c) hold, also at k = 0 and where no m is allowed, where the width is 1.
- ⟨1⟩9: the bound ‖g_ε(X)‖ ≤ ‖f‖₁ is the norm bound of `mathlib-cfc-calculus` for a normal operator over ℂ. Density is
  `eigenvectors`, and the two estimates add to less than η.
- ⟨1⟩10 and QED: ε⁰_k ≤ ε_k and ε_k ≤ 1 are used once, to place ε_k in [1/m(k), 1]. ε_k ≤ 1, ε_k < r and m(k) ≥ 1 hold
  eventually, which is enough for the limit.

**Inputs.** Every declared input is used, each as its Lean statement gives it, and nothing undeclared is used. The Mathlib
locators in the remark are right. I did not run Lean.

## For the Lean prover

Each declaration was looked up in the pinned Mathlib or under `lean/`.
- The kernel (ε : ℂ)⁻¹ * f(t/ε) is integrable for every real ε, also at ε = 0, where it is 0. So `choose` on `exists_smearing_symbol`
  gives a total g : ℝ → C(Set.Icc 0 1, ℂ), and no subtype (0, ∞) is needed.
- ⟨1⟩1: `MeasureTheory.continuous_of_dominated` for F. Then `Continuous.uniformContinuous_of_tendsto_cocompact`
  (`Topology/UniformSpace/HeineCantor.lean:76`) replaces ω and ⟨2⟩2, ⟨2⟩3. The private `continuous_fourier` and `tendsto_fourier_atBot`
  in `Results/Limits/SmearedProbe.lean` show the two computations. The second is for `atBot` only, so for `cocompact ℝ` use
  `Filter.tendsto_cocompact_mul_right₀` (`Topology/Algebra/Field.lean:34`).
- ⟨1⟩2: `MeasureTheory.Integrable.comp_div`, `MeasureTheory.Measure.integral_comp_div`.
- ⟨1⟩4, ⟨1⟩5: `ContinuousMap.dist_le` (`Topology/ContinuousMap/Compact.lean:119`), `isCompact_Icc`, `IsCompact.image_of_continuousOn`.
- ⟨1⟩6: `extendedTraceNorm_eq_trace` with `ENNReal.ofReal_ne_top`.
- ⟨1⟩8: `Nat.findGreatest` with P m := n m ≤ k, and `Nat.le_findGreatest`, `Nat.findGreatest_of_ne_zero`.
- ⟨1⟩9⟨2⟩2: `ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_continuous` (`ForMathlib/CfcEigenvector.lean:28`) gives
  g_ε(X)ζ = g_ε(y)ζ at once.
- ⟨1⟩9 QED: `Dense.tendsto_nhds_const_of_eventually_dist_le` (`ForMathlib/DensePointwiseLimit.lean:25`), applied to
  ξ ↦ g_ε(X)ξ − ξ along `𝓝[>] 0` with K = ‖f‖₁ + 1, and `Submodule.span_induction` for ⟨2⟩3. The norm bound is `norm_cfc_le`.
