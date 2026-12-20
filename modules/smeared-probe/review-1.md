# Review 1 of smeared-probe
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-20.
Verdict: ACCEPT

All six outputs are true as stated and every step holds. Findings 1 and 2 are about what
`smeared-convergence` will need. Both facts are already proved inside this proof but are not outputs.

## Findings

1. **minor**, step ⟨1⟩14 (interface): the density of the eigenvectors is proved here but not exported. The route in the
   notes of `smeared-convergence` ends with "density of the span of eigenvectors (as in smeared-probe.multiplier)", and
   `multiplier` does not state it. A module may use only outputs, so that proof would have to repeat ⟨1⟩13 and ⟨1⟩14.
   Repair: add an output `eigenvectors`, for `X` with `h0 h1 hinj hT`:
   `Dense (Submodule.span ℂ {ζ : H | ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ X ζ = (y : ℂ) • ζ} : Set H)`. Its proof is ⟨1⟩14 as it
   stands. Declare it as an input of `smeared-convergence`.
2. **minor**, step ⟨1⟩15 (interface): the claim and ⟨2⟩1 prove that `t ↦ f(t) e^{-itE} U_t ζ` is integrable, but the statement
   and the type of `multiplier` omit it. At a finite stage `smeared-convergence` must estimate
   `∫ f(t) U_t B U_{-t} ζ dt − ∫ f(t) e^{-itE} U_t B ζ dt` as one integral, which needs both integrands integrable.
   `apply` gives only the first. Repair: make the first part of `multiplier`
   `∀ ζ, Integrable (fun t ↦ (f t * Complex.exp (-(t * E) * Complex.I)) • stripUnitary X t ζ) ∧ ∫ … = …`.
   The alternative is to declare `output-words.continuity` in `smeared-convergence` and repeat ⟨1⟩4 there.
3. **nit**, steps ⟨1⟩12 and ⟨1⟩16 ⟨2⟩1 (interface): `smeared-convergence` also needs `U_{-t} ξ = e^{-itE} ξ` for
   `X ξ = e^{-E} ξ` in the limit space. It follows from `strip-generator-calculus.basic` and ⟨1⟩11, but neither ⟨1⟩11 nor
   ⟨1⟩12 is an output, and the library has the calculus on an eigenvector only in finite dimension. If an output is added for
   finding 1, add to it `∀ y > 0, ∀ ζ, X ζ = (y:ℂ) • ζ → ∀ t, stripUnitary X t ζ = Complex.exp (-(t * Real.log y) * Complex.I) • ζ`.
4. **nit**, inputs of `smeared-convergence`, not of this module: to apply `multiplier` at a stage one needs
   `extendedTraceNorm (X_i) ≠ ⊤`, which is not a field of `HeatLimit`. `trace-in-bases.finite` gives it and is not declared
   there. No other form of `multiplier` is needed at the stages.
5. **nit**, step ⟨1⟩14 ⟨2⟩2: "the restriction of X" and "V is the sum of the eigenspaces" combine two Mathlib facts of the remark:
   `orthogonalComplement_iSup_eigenspaces_eq_bot` gives a zero complement, and `Submodule.orthogonal_eq_bot_iff` then gives the
   sum. The eigenvector basis in the list below avoids both.

No output needs a change to be true. Findings 1 to 3 only add conclusions, with the proofs already written.

## Checked

**Statements, before the proof.** Numerically, on `ℂ⁴` with a random eigenbasis, energies `0, 0.5, 1.7, 3`, a random
non-self-adjoint `B` and a complex, asymmetric `f` (script `scratch/smeared-probe/review/check.py`):

| Output | Result |
|---|---|
| `apply` | the integral of `f(t) B_t` agrees with the closed form in the eigenbasis to 1e-11; norm 6.8 against the bound 10.1 |
| `adjoint` | error 3e-15; without the conjugate on `f` the error is 11 |
| `continuity` | `U_t B(f) U_{-t}` is the smearing with `f(u − t)` to 1e-14; with `f(u + t)` the error is 8 and 14 at two times; the bound holds |
| `multiplier`, second part | error at most 2e-14 at all four energies |
| `multiplier`, first part | error 5e-13 at `E = −0.8` |
| `symbol` | `m_E(y)` tends to 0: 4e-17 at `y = 1e-9` |
| source | `m_E(y) = F(−log y − E)` with `F(x) = ∫ f e^{itx}`, exactly |

- Signs by hand: `U_t ζ = e^{-it log y} ζ`; with `y = e^{-E}`, `U_{-t} ξ = e^{it log y} ξ = e^{-itE} ξ`; on an output
  eigenvector of eigenvalue `y` the total phase is `e^{-it(E + log y)}`. This is the exponent in both outputs.
- Degenerate cases: `H = 0` and `f = 0` give `0 = 0`. For `E = 0` the eigenvalue is `1`, which is allowed. For `E < 0` the
  hypothesis `X ξ = e^{-E} ξ` forces `ξ = 0`, and the first part does not use the sign of `E`.
- `Real.log 0 = 0` does no harm: `symbol` and `multiplier` use the integral only for `0 < y`, and the value at `0` is
  stated separately.
- Any admissible `g` in `multiplier` is determined on `(0,1]`, so by continuity `g(0) = 0`. The proof does not use this. The
  spectrum of `X` is real and in `[0,1]`, so `z ↦ g̃(Re z)` is `g` on it.
- Definition: `apply` proves that `W` exists, and the chosen operator has the defining property. That property fixes every
  value `W ξ`, so nothing depends on the choice.
- Source (`thermal-probes.md` §3, first paragraph; the file is unchanged since 7ca309f): the bound and the multiplier are the
  source's, with `β` absorbed. The source has probes between two labels `s` and `r`. This module has one label, like the other
  modules of L60, which refer to `thermal-sectors` for the direct sum.

**Steps.** All re-derived. The ones that could have needed an idea:

- ⟨1⟩1: the group law and unitarity do give `U_0 = 1` and `U_t† = U_{-t}`.
- ⟨1⟩3, ⟨1⟩4: the splitting uses strong continuity only at the fixed vector `η(s)`, and `‖U_t‖ = 1` for the other term. Strong
  measurability needs only that `ℝ` is second countable, so `H` may be nonseparable.
- ⟨1⟩5, ⟨1⟩6: linearity uses integrability for each vector, which is proved first. The inner product is conjugate linear in the
  first slot, as in the database, and the conjugations in ⟨1⟩6 ⟨2⟩3 match it.
- ⟨1⟩8: `U_t B_u U_{-t} = B_{u+t}`, then `v = u + t`. The change of variables needs no integrability.
- ⟨1⟩9, ⟨1⟩10: `w = 2π·(w/2π)` is the right rescaling for Mathlib's `e^{-2πivw}`. `δ = e^{-R-E}` gives `E + log y < −R`.
- ⟨1⟩11: `u` and `r` are continuous on all of `ℂ` because `d ≥ δ > 0`, and `|r| ≤ ε` everywhere, so the estimate is uniform.
  It holds for complex `y` and needs neither `y` in the spectrum nor Weierstrass. Checked numerically on 20000 points.
- ⟨1⟩14: `P` commutes with `X`, `V = ran P` is finite-dimensional and invariant, and its eigenvectors have eigenvalues in `(0,1]`
  by ⟨1⟩13. `limit_tail` then puts `ran X` in the closure of `D`, and `ran X` is dense. `‖X(1−P)‖ < ε` follows from the trace norm.
- ⟨1⟩15: both sides are bounded operators that agree on a set with dense span.

**Inputs.** All twelve declared inputs are used, each as its interface states it, and nothing else from the database is used.
`regular` is applied with `r = s > 0` outside the real spectrum. The Mathlib facts in the remark are at the stated files and lines with the
stated content.

## For the Lean prover

Each name was found in Mathlib v4.36.0 or under `lean/`. Nothing was compiled.

- ⟨1⟩1: `adjoint_stripUnitary` and `norm_stripUnitary_le_one` in `Results/Limits/OutputWords.lean` are this step, but they are
  `private`. Copy the proofs or make the lemmas public. `ContinuousLinearMap.norm_map_of_mem_unitary` gives the norm equality.
- ⟨1⟩5: `LinearMap.mkContinuous`, `LinearMap.mkContinuous_norm_le`.
- ⟨1⟩6: `ContinuousLinearMap.eq_adjoint_iff`, `ContinuousLinearMap.adjoint_inner_left`.
- ⟨1⟩8: `MeasureTheory.integral_sub_right_eq_self` (additive form of `integral_div_right_eq_self`).
- ⟨1⟩9: `VectorFourier.fourierIntegral_continuous` is ⟨2⟩1 in the normalisation of Riemann–Lebesgue, so both substeps can use
  `w/2π`. `continuous_of_dominated` is as short.
- ⟨1⟩10: `Real.tendsto_log_nhdsGT_zero` and `atBot_le_cocompact` replace the `ε`–`δ` argument in ⟨2⟩2.
- ⟨1⟩11: `ContinuousLinearMap.cfc_apply_of_apply_eq_smul` (`ForMathlib/CfcFiniteSpectrum.lean`) has this statement but assumes finite
  dimension, so it does not apply to `X`. Prove ⟨1⟩11 as a public lemma in `ForMathlib/`. For `ĝ` with `0 ≤ y ≤ 1` there is also
  `tendsto_cfc_comp_sub_apply` (`ForMathlib/FunctionalCalculusIntertwining.lean`) with constant families, `K = ℂ`, `Λ = y • 1`
  and the map `c ↦ c • ζ`: the residual is `0`, so the operators intertwine exactly. `cfc_algebraMap` evaluates the calculus at `y • 1`.
- ⟨1⟩14 ⟨2⟩1, ⟨2⟩2: `Commute.cfc_real` gives `PX = XP` without continuity of the indicator. `range_comp_energyBand_le`
  (`Results/Limits/HeatBands/Band.lean`) gives the invariance of the range, with `continuousOn_indicator_Ici_of_notMem`
  (`ForMathlib/IndicatorCfc.lean`) for its hypothesis.
- ⟨1⟩14 ⟨2⟩2: `LinearMap.IsSymmetric.eigenvectorBasis` with `LinearMap.IsSymmetric.apply_eigenvectorBasis` spans `V` directly.
- ⟨1⟩14 ⟨2⟩4: `IsSelfAdjoint.denseRange_of_injective` (`ForMathlib/ContinuousLinearMapBounds.lean`), as the remark says.
- ⟨1⟩15: `ContinuousLinearMap.ext_on` takes the dense span and the equality on eigenvectors in one step.
