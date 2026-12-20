# Review 1 of ground-vector-limit
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-20.

Verdict: REVISE

All four outputs are true exactly as typed, and I found no wrong step in the proof. The one major finding is about
the statement: with the vacuum at eigenvalue exactly 1 it does not reach the source's heats by the route that the
notes name.

## Findings

1. **major**, hypothesis `hX : P.limitHeat Ω = Ω` of `ground`, `states` and `unique` (used in ⟨1⟩5 and ⟨1⟩7), and the
   sentence of the interface notes "in the source μ_k = e^{-tE_k} ..., after one common shift". The common shift
   destroys the hypothesis. A heat limit needs X_i ≤ 1. Hypothesis (1) of the source does not give H_k ≥ 0, and its
   review (§2, bound for L41) has only the lower bound −o(1). So `vector-heat-limit` uses e^{-tc}e^{-tH_k} and
   e^{-tc}e^{-tD} with one c ≥ 0. The limit heat then has top eigenvalue e^{-tc}. If c > 0, it has no nonzero fixed
   vector and the three outputs are empty. If c = 0, X_i ≤ 1 can fail.
   Example: K_k = H = G = ℂ, all maps 1, D = 0, H_k = −1/k. The source's (1) holds and Ω = 1 is the vacuum, but no
   common shift gives both `heat_le_one` and `hX`. As it stands the module covers L42 only when H_k ≥ 0 for all k.

   Repair (changed statement, no new idea): let the limit vacuum have the largest eigenvalue λ of X.
   - In `isolated` add `(λ : ℝ) (hλ0 : 0 < λ) (hλ : X ≤ λ • 1)`. Replace the hypotheses on Ω by `X Ω = (λ : ℂ) • Ω`
     and `∀ ξ, X ξ = (λ : ℂ) • ξ → ∃ c : ℂ, ξ = c • Ω`. Conclude `0 < s ∧ s < λ`, the rest unchanged.
   - In the other three use the same hypotheses for `P.limitHeat`. There 0 < λ need not be assumed: X is positive and
     injective and Ω ≠ 0. Conclude μ_i → λ in `ground` and s < λ in `unique`. λ = 1 is the present statement.
   - Changes in the proof: ⟨1⟩5⟨2⟩1 uses r = λ/2, F = Σ_X ∩ [λ/2, λ) and s = (m+λ)/2. In ⟨1⟩5⟨2⟩3 the function is
     (λ−x)χ_s(x), and x ≤ λ on Σ_X comes from X ≤ λ. ⟨1⟩5⟨2⟩5 takes y = λ. ⟨1⟩6 is needed only for μ_i ≥ 0.
     ⟨1⟩7⟨2⟩1 becomes ⟨JΩ, SJΩ⟩ = λ, so λ − ‖S_i − S‖ ≤ μ_i. The upper bound μ_i ≤ 1 is replaced by
     μ_i = ⟨j_iω_i, S_i j_iω_i⟩ ≤ Re⟨j_iω_i, S j_iω_i⟩ + ‖S_i − S‖ ≤ λ + ‖S_i − S‖, because S ≤ λ. ⟨1⟩8 to ⟨1⟩13 are
     unchanged except that s < λ replaces s < 1 in ⟨1⟩9 and ⟨1⟩13.

   The alternative that keeps the types is to apply them to X_k/‖X_k‖. This needs a further lemma that no module has:
   ‖X_k‖ → 1 from (1), and (1) for the normalised heats. It also makes μ_i → 1 empty. I recommend λ.

2. **minor**, output `unique`: only `s < 1` is stated. The notes read −log s as a uniform gap, which needs s > 0. The
   proof gives it (⟨1⟩5). Add `0 < s ∧` to the type and the statement, with s < λ after finding 1.

3. **nit**, ⟨1⟩9⟨2⟩3: `finrank_eq_one_iff_of_nonzero'` is a deprecated alias in the pinned Mathlib. The name is
   `finrank_eq_one_iff_of_ne_zero'`, `LinearAlgebra/FiniteDimensional/Basic.lean:605`.

4. **nit**, notes on `isolated`: for the heat e^{-tD} the gap bound is −(log s)/t, and after a shift (log λ − log s)/t.

## Checked

**Statements, before the proof.**
- `isolated`. s ∉ spectrum makes the indicator continuous on the spectrum, so the band is not the junk value. The
  statement itself excludes junk, since the band fixes Ω ≠ 0. Non-injective X is fine: X = |Ω⟩⟨Ω| has spectrum in
  {0, 1} and s = 3/4 works, also for dim H = 1. With no spectral point in (0, 1) the form of X vanishes on Ω^⊥.
  "Isolated" rightly needs no hypothesis: finite trace norm gives it. `hsimple` is the right reading of "simple".
- `ground`. `hμ` and `hev` with ‖ω_i‖ = 1 and X_i ≥ 0 force μ_i = ‖X_i‖ at every i, so no other μ_i is possible. At
  indices outside the eventual set μ_i ≤ s, c_i = 0 and a degenerate top eigenvalue can occur and do no harm. A top
  eigenvalue that stays degenerate, or crosses in the limit, contradicts the eventual rank one. ‖θ_i‖ = 1 for all i is
  achievable with θ_i = 1 at c_i = 0. Trivial filter: the limits hold and the θ_i still exist.
- `states`. The eventual set depends on ε and M only. For M < 0 there is no A, for M = 0 both terms vanish.
- `unique`. s comes from the limit heat alone, so it is one number and exists for the trivial filter. The gap
  inequality holds at each index where band_s(X_i) = |ω_i⟩⟨ω_i|. It can fail elsewhere, and nothing is claimed there.

**Source.** For a fixed early observable a, ω_k(α(a)) = ⟨j_kΩ_k, σ(a) j_kΩ_k⟩ with σ(a) bounded on G. So `states` with
A = σ(a) is the source's sentence, and it is stronger because it is uniform on balls. Not proving the GNS statement loses
the cyclicity of JΩ (the source gets it from irreducibility of σ) and the identification of (G, σ, JΩ) with the GNS
triple. The notes say so, and no output claims it.

**Steps.** I re-derived all thirteen.
- ⟨1⟩3: g is continuous at spectral points x_0 ≥ s because χ_s is continuous on the spectrum with values 0 and 1. This
  covers finite dimension with s in the spectrum, and the case y = s. The three uses (y = 1 for X, y = μ_i for X_i in
  ⟨1⟩9 and ⟨1⟩13) meet its hypotheses.
- ⟨1⟩5: the maximum is over a finite nonempty set, and m < s < 1 gives s ∉ Σ_X.
- ⟨1⟩8: 0 < s ≤ 1 and s ∉ Σ_X are what `heat-bands.bands` asks. The rank of E is 1, not 0, since EΩ = Ω.
- ⟨1⟩10: with the inner product linear in the second slot, JEJ* j_iω_i = c_i JΩ for c_i = ⟨JΩ, j_iω_i⟩, and
  θ_i = conj(c_i)/|c_i| is the right phase.
- ⟨1⟩9 gives the one eventual set that ⟨1⟩10, ⟨1⟩11 and ⟨1⟩13 share.

**Inputs.** The three module inputs are used as their interfaces state them, and nothing undeclared is used. No declared
input is unused. Of `consequences` only the norm limit is used, and of `regular` only the finiteness.

**Numerics** (`scratch/ground-vector-limit/review/test.py`). 1800 random cases with a limit heat on ℂ³, stages of
dimension at most 5 and G = ℂ⁷, at λ = 1 and λ = 0.6. The bounds of ⟨1⟩7, ⟨1⟩10 and ⟨1⟩11 and the gap of ⟨1⟩13 held in
the 1789 cases inside the eventual set, and ⟨1⟩7 in all. The λ = 0.6 cases test the form proposed in finding 1.
`shift.py` there is the example of finding 1.

## For the Lean prover

All names were found in the pinned Mathlib or under `lean/`. Nothing was compiled.

- ⟨1⟩3 without the function g. Let ψ = ξ − Eξ. Then Eψ = 0, and Qψ = yψ because E commutes with Q
  (`IsSelfAdjoint.commute_cfc`). So ⟨1⟩2 gives y‖ψ‖² ≤ s‖ψ‖², and ψ = 0 if s < y. Every use has s < y. This works in
  any dimension and removes ⟨2⟩1 to ⟨2⟩3 of that step.
- For the finite stages also `ContinuousLinearMap.cfc_real_apply_of_apply_eq_smul`
  (`ForMathlib/OperatorTraceEigenbasis.lean`), the real calculus on an eigenvector with no continuity hypothesis.
  `cfc_apply_of_apply_eq_smul_of_continuous` needs a function continuous on all of ℂ, so it does not apply to the band.
- Continuity of the indicator: `continuousOn_indicator_heat` for X_i and `continuousOn_indicator_limitHeat` for X
  (`HeatBands/Band.lean`), and `continuousOn_indicator_Ici_of_notMem` (`ForMathlib/IndicatorCfc.lean`) for `isolated`.
- ⟨1⟩1: `isStarProjection_cfc_indicator_Ici` (`ForMathlib/IndicatorCfc.lean`) has no continuity hypothesis.
- ⟨1⟩2: `comp_one_sub_energyBand_eq_cfc` (`HeatBands/Band.lean`) and `norm_cfc_le`.
- Spectrum bounds: `spectrum_nonneg_of_nonneg`, `CFC.le_one_iff`, and `le_algebraMap_iff_spectrum_le` for X ≤ λ.
- ⟨1⟩5: `finite_spectrum_of_extendedTraceNorm`, then `Finset.max'`;
  `cfc_congr` for (λ − X)E = 0.
- ⟨1⟩7 and ⟨1⟩8: `HeatLimit.tendsto_heat_and_trace` (first part) and `HeatLimit.tendsto_energyBand`.
- ⟨1⟩9: `finrank_eq_one_iff_of_ne_zero'`.
- Phases: `RCLike.exists_norm_eq_mul_self` gives ‖θ‖ = 1 and ‖c‖ = θ * c, also for c = 0. No case split is needed.
- Forms: `ContinuousLinearMap.re_inner_real_smul_one_apply` (`ForMathlib/LoewnerForm.lean`),
  `LinearIsometry.adjoint_comp_self`, `LinearIsometry.norm_toContinuousLinearMap_le`.
