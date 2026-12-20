# Review 1 of averaged-probes
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-20.

Verdict: ACCEPT

Both outputs are true as typed and say what formula (5) of the source says for the actual evolution. I re-derived every
step and found no gap and no step that needs a new idea. The findings are one minor on the interface notes and two nits.

## Findings

1. **minor**, interface notes (no step): two restrictions against the source are not stated.
   - Fixed observables. The source's hypothesis "includes any fixed represented observable and its compressions Q_k A Q_k".
     Here that means B_k = j_k* A j_k, and then `hA` reads Q_k A Jξ → A Jξ with Q_k = j_k j_k*. In a heat limit Q_k → 1 is known
     on J𝓗 only, and A Jξ may leave it. So `hA` and `hA'` need Q_k ζ → ζ at ζ = A Jξ and at ζ = A* Jξ, for instance from a
     dense union of the stages, which the source has. The notes of `represented-agreement` refer to this module for that case.
   - Two towers. The source's "It also works between two towers" (probes K_k → K'_k) is not covered, and the notes do not
     list it under "Not here". §4 and §5 do not use it.
   Repair: one sentence for each in the notes. The outputs stay as they are.
2. **nit**, remark "(Not claimed)" and the same sentence in the notes: a single average over a product is in fact covered.
   Apply `average` to B_k = D_k E_k whenever j_k D_k E_k j_k* Jξ → D E Jξ with adjoints, with A = D E. The limit is the
   compression J* D E J, as the source says. What is not covered is uniformity in a further parameter of the probes.
3. **nit**, `prose.tex`, first paragraph: unitarity is cited from `strip-unitary` only. Add
   `\mref{strip-generator-calculus.basic}`, as ⟨1⟩2 of the structured proof has it.

## Checked

**The statement, before the proof.** Script: `scratch/averaged-probes/review2/test.py` (exact Fourier symbols, t on a grid of
[−2, 2]). I did not elaborate the two types in Lean.
- Kernel of `hres'`. `adjoint_smearedProbe` reads smearedProbe X (B†) (t ↦ conj (f t)), without reflection, because each
  timeTranslate X t B has the adjoint timeTranslate X t (B†) at the same t. `starRingEnd ℂ (f (t / ε k))` is therefore right.
- `hres'` is needed and does not follow from `hres`. Take G = K_k = ℂ², 𝓗 = ℂ, A_k = diag(0.3, k), ε_k = 1/k, a constant
  non-diagonal B, and F(x) = ∫ f(u) e^{iux} du with F(0) = 1, F(1) = 0, F(−1) ≈ 2.26. Then `hres` holds and the operators
  converge, but the adjoints stay at distance 2.1. A hypothesis with conj f(−t/ε) would hold there, so with it the output
  would be false.
- A that maps J𝓗 out of J𝓗, complex f that is not even, and ranges of j_k rotated against J (G = ℂ⁴, two escaping levels
  at energies √k and k, ε_k = k^{−1/4}): heat error, `hres`, `hres'`, output error and adjoint error all tend to 0
  (at k = 10⁸: 2e-4, 7e-3, 7e-3, 1.1e-2, 1.1e-2).
- Sign and order. U_t X = X e^{−it log X}, so U_t = e^{itD} with D = −log X, and timeTranslate X t B = U_t B U_{−t}, as in the
  source. The stages and the limit use the same convention. U_{t+s} = U_t U_s puts the translate outside the smearing.
- K_k = 𝓗 = G = ℂ: everything commutes, and the claim is F(0) B_k → A.
- T < 0: the parameter type is empty (`FullOutput.of_isEmpty`). T = 0: one point. M < 0: `hM` is impossible, also for
  K_k = 0. M = 0: B_k = 0, so `hA` gives A J = 0 and J* A J = 0.
- Some K_k = 0: harmless, the terms are 0. K_k = 0 infinitely often forces X = 0, so 𝓗 = 0. If 𝓗 = 0, the conclusion is
  0 → 0 and only the bound is needed, which holds.
- f = 0: `hres` says J J* = 0, so it is satisfiable only for 𝓗 = 0, and the conclusion is then right. In general `hres` at
  ζ = Jξ gives (∫ f) Jξ, so it forces ∫ f = 1 unless 𝓗 = 0. Nothing in `average` has to assume this.
- The type never meets ε k = 0: `hε0` in `average`, and 0 < ε₀ k ≤ ε k in `exists`. All integrals exist, so no junk value enters.
- A enters the conclusion only through J* A J, which `hA` determines, so the limit is unambiguous.
- `exists`: ε₀ is chosen from P and f, before ε, B, M, A and T. That is the source's "one width for all observables" and the
  proof gives it. `hf1` is used only there. Not vacuous: ε = ε₀ is admissible.

**Against the source.** `hA` only on physical vectors is weaker than the source's strong convergence, and (5) does not use more.
f need not be nonnegative, real or of compact support. With (4) as a hypothesis the width 1/n of §4 can be used; for real f
the two hypotheses coincide. §5 needs products with adjoints and uniform times: `output-words.product` on this output gives
them, each factor with its own time. Finitely many kernels can share one width, the maximum of their ε₀, as `exists` allows
every slower width. The represented evolution is left out, and the notes say so.

**The steps.**
- ⟨1⟩2: g_0(x) = x and uniqueness give U_0 = 1. ⟨1⟩3: ∫ q(s/ε) ds = |ε| ∫ q for every q, with the junk value on both sides.
- ⟨1⟩4, ⟨1⟩5: both integrands are integrable (from `apply` and from ⟨1⟩4), so the difference under the integral is legitimate.
  The bound uses ‖D v‖ ≤ N ‖v‖, which needs only ‖D‖ ≤ N. N ≥ 0 follows and is not needed separately.
- ⟨1⟩6: uniformity for |s| ≤ 1 comes from `heat-functions.unitary` at T = 1, read at −s. δ depends on the limit group only
  and k₀ on η only, so there is no circle. ⟨1⟩7, ⟨1⟩8: R, then δ and k₀, then k₁ is sound, and the two halves add to less than η.
- ⟨1⟩9: the bound ‖R_k(h) φ‖ ≤ ‖h‖₁ ‖φ‖ is applied to φ = j_k*(v_k − V Jξ). The hypothesis on D_k is used at Jξ only, the
  resolution at the fixed vector V Jξ only.
- ⟨1⟩10: all five fields are proved, with (J* A J)* = J* A* J and (conj f)_ε = conj(f_ε) for real ε. The common bound is right.
- ⟨1⟩11: `FullOutput.timeTranslate` gives the parameter type Θ × Set.Icc (−T) T, and `FullOutput.reindex` along t ↦ (θ₀, t)
  gives exactly the two families and the type of the output.
- ⟨1⟩12: `exists_time_resolution` for u ↦ conj (f u) gives the kernel (ε k)⁻¹ * conj (f (t / ε k)), literally `hres'`.

**Inputs.** Every declared input is used, each only as its interface and its Lean theorem state it: `basic` in ⟨1⟩2, `continuity`
in ⟨1⟩2, `apply` in ⟨1⟩5 and ⟨1⟩10, `adjoint` in ⟨1⟩10, `unitary` and `identity` in ⟨1⟩6, `translate` and `reindex` in ⟨1⟩11,
`resolution` in ⟨1⟩12. Nothing else is used. `db.py check` passes.

## For the Lean prover

All of these exist in Mathlib v4.36.0 or under `lean/CftAnyons`.
- ⟨1⟩7 and the splitting in ⟨1⟩8 are not needed. Use `MeasureTheory.tendsto_integral_of_dominated_convergence` with the bound
  2‖ξ‖‖h u‖; ⟨1⟩6 gives the pointwise limit, as ε_k u → 0. (If the tail is wanted after all:
  `MeasureTheory.Integrable.exists_integral_indicator_compl_lt` in `ForMathlib/IntegrableTail.lean`.)
- Substitution: `MeasureTheory.Measure.integral_comp_div` and `MeasureTheory.Integrable.comp_div`. The rewriting of
  ε⁻¹ f(t/ε) under the integral is done in `integral_inv_mul_comp_div_mul_exp`, `ForMathlib/FourierDilation.lean`, whose proof can
  be copied. `integrable_dilation` in `TimeResolution.lean` is private, and two lines.
- Integrability and norms: `Integrable.smul_bdd`, `norm_integral_le_of_norm_le`, `integral_sub`, `integral_const_mul`.
  The private lemmas `integrable_smul_of_norm_le`, `norm_integral_smul_le` and `norm_stripUnitary_apply` in `SmearedProbe.lean` are
  what ⟨1⟩2 and ⟨1⟩4 need.
- Conjugate: `LinearIsometryEquiv.integrable_comp_iff` with `RCLike.conjLIE` for integrability, `integral_conj` for the integral.
  `adjoint_smearedProbe` gives conj ((ε k)⁻¹ * f (s / ε k)); `map_mul`, `map_inv₀` and `Complex.conj_ofReal` bring it to the form in
  `hres'`.
- Isometries: `LinearIsometry.adjoint_comp_self`, `LinearIsometry.norm_map`,
  `LinearIsometry.norm_adjoint_toContinuousLinearMap_apply_le` (`ForMathlib/CfcIsometryComp.lean`).
- ⟨1⟩6: the proof of `eventually_norm_stripUnitary_sub_lt` in `SmearedConvergence.lean` (private) is the same split, for an
  eigenvector. The library names are `HeatLimit.tendsto_stripUnitary` and `HeatLimit.tendsto_proj`.
- ⟨1⟩10: take Θ = Unit; `Set.range_unique` and `Set.Finite.totallyBounded` for the two sets. It saves work to state ⟨1⟩9 once
  for (h, D, V) and use it twice. ⟨1⟩12: `Filter.Tendsto.max`.
- The file needs the local instance `FiniteDimensional.completeSpace` of `Defs/HeatLimit.lean`.
