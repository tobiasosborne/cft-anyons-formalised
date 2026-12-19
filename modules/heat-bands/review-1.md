# Review 1 of heat-bands
Reviewer: Claude Opus 5.5 (high). Prover: Muse Wonder Full 1.0 (xhigh). 2026-12-19.
Verdict: ACCEPT

No blocker, no major, 1 minor, 6 nits.

## Findings
1. **minor**, interface and step <1>13: the small tail of the *limit* is proved but is not an output. `tail` speaks
   only of the stages. The source also uses the limit tail (§2, last paragraph: "approximate by a finite spectral sum"),
   and the notes of `heat-trace` plan exactly this split of `X` at a regular threshold, with only
   `heat-bands.regular` declared, so `heat-trace` would have to prove <1>13 again. Repair: add a fourth output with
   the statement of <1>13, for `0 ≤ X ≤ 1` with `extendedTraceNorm X ≠ ⊤` (its proof uses no more than that):
   `∀ ε > 0, ∃ s ∈ Set.Ioc (0:ℝ) 1, s ∉ spectrum ℝ X ∧ extendedTraceNorm (X ∘L (1 - energyBand X s)) < ε`,
   and declare it in `heat-trace`. The three present outputs do not depend on this.
2. **nit**, <1>10, <1>11, <1>14<2>2 (the soft spot): no input is missing. The fact needed is the definition of the two
   spectra: for real `x`, `x·1 − a` is the same operator over ℝ and over ℂ, which is Mathlib's
   `spectrum.algebraMap_mem_iff` (`Mathlib/Algebra/Algebra/Spectrum/Basic.lean:147`). With `z = Re z` from
   `mathlib-selfadjoint-spectrum`, `Re z` lies in the real spectrum, hence in `[0,1]`. Lean can avoid even this. Put
   `ũ(x) = u(max(0, min(1, x)))`. The function in the type of `heat-functions.functions` is then literally
   `z ↦ ↑(ũ(Re z))`, so `cfc_real_eq_complex` applied to `ũ` gives `cfc ũ a` with no look at the complex spectrum.
   `ũ = u` on the real spectrum, by <1>1, and <1>3(a) finishes. The same holds for `f` and `x f(x)`.
3. **nit**, output `regular` for `r > 1`: the definition `energy-band` is stated for `0 < r ≤ 1` only, and the TeX
   statement of `regular` uses the band for every `r > 0`. The Lean form is total and the band is then `0`, so the typed
   statement is true. Add "for `r > 1` the band is `0`" to the statement, or restrict its second half to `r ≤ 1`.
4. **nit**, <1>7: it cites "the last part of the proof of <1>6", not a claim. Make the case `r > 1` (`χ_r(Q) = 0`) part (c)
   of <1>6. In Lean it is simplest to prove <1>6 for `cfc χ_r Q` and all `r > 0`, as the argument allows.
5. **nit**, <1>12<2>2: the last sentence on `p = 0` ("gives `dim ran q ≤ 0` from `‖q‖ < 1` unless `q = 0`") is garbled
   and not needed. The injectivity argument covers `p = 0` with no special case. Delete it.
6. **nit**, <1>15: a shorter route. With `h_t(x) = x(1 − χ_t(x))`, `h_r ≤ h_s` on the spectrum of `X_i` for `r ≤ s`, so
   <1>2(b) gives `X_i(1 − P_r) ≤ X_i(1 − P_s)` at once, and the projection `Q` is not needed.
7. **nit**, types of `bands` and `tail`: `X` and `X i` are both written for fields of `P`. The Lean statement needs two
   names (limit heat and stage heat). `bands` in TeX says "the same finite rank", its type only equality of `finrank`. That is
   enough, because finite dimension on `𝓗` is `regular` and on `K i` automatic.

## Checked
**Outputs, independently of the proof.**
- `regular`. True without injectivity. Finite trace makes every spectral point `≥ r > 0` isolated with finite
  multiplicity. The typed statement avoids `r` in the spectrum by its hypothesis. In fact the junk value `0` of `cfc` never
  occurs here: the points of the spectrum above `r/2` are finite in number, so the indicator is continuous on the
  spectrum for every `r > 0`, also for `r` in the spectrum. That is <1>6(a), and it is correct.
- `bands`. The hypothesis that `r` is regular for `X` is needed: for `X = r` and `X_i = r − 1/i` on ℂ the bands are `1`
  and `0`. `r` in the spectrum of some `X_i` is harmless, as eventually it is not. `r = 1` is fine: the
  band of `X` is `0` when `1` is not in the spectrum, the gap argument does not need `β ≤ 1`, and the stage bands vanish
  eventually. Ranks are on `K_i` and `𝓗`. `l = ⊥`, `G`, `𝓗` or `K_i` zero: fine.
- `tail`. The order `∃ r₀, ∀ r ≤ r₀, ∀ᶠ i` is the one proved, with one eventual set for all `r ≤ r₀`. Stages have
  continuous indicators at every `r`, so nonregular `r` is meaningful there. `.re` loses nothing, the trace is real.
- Numerical test with unrelated ranges in `G` (dimension 60, limit of dimension 25, stages of dimension 20 and 30), at a
  regular `r`, at `r = 1` and at `r` in the spectrum of `X`: at the two regular thresholds the bands, ranks and stage tails
  converge. At the spectral threshold a stage had band distance 1 and rank 2 against 3. Script in `scratch/heat-bands/review/`.

**Against the source** (`thermal-probes.md` §2 at `7ca309f`, unchanged since). `E ≤ R` is `x ≥ r = e^{−βR}`, so the band is
the projection of `[0,R]` and the tail is the heat trace above `R`. Covered: norm convergence of the bands at regular
thresholds, finite rank, eventually constant rank, the limsup of the stage tails, and regular thresholds in every
interval (from the finiteness in `regular`, as used in <1>13). Only the limit tail is missing, finding 1.

**Steps**, each re-derived.
- <1>1 to <1>3: the uses of `mathlib-cfc-order`, `mathlib-cfc-norm-attained` and `mathlib-cfc-star-nonneg` match their
  statements (real calculus, self-adjoint operator, continuity on the spectrum where it is needed).
- <1>4, <1>5: the tents have disjoint supports (centres at distance `≥ 3δ`) inside `(r/2, ∞)`, and value 1 at a spectral
  point makes `P_k ≠ 0`. `few_large` is applied to the algebraic sum of the ranges with the bound `r/2`, where the cross
  terms vanish since `φ_k x φ_j = 0`. One unit vector from each range gives `n ≤ dim V`.
- <1>6: the local constancy of `χ_r` is right in both cases, the band is a projection, and its range has the bound `r`.
- <1>8 to <1>11: ramp and bump have the stated values at all joints, with `α, β` strictly inside the gap. `u(X) = 0`,
  `‖j S j†‖ = ‖S‖`, and `u = 1` on `[α,β]` exclude spectrum of `X_i` there. So `f = χ_r` on the spectrum of `X_i`.
- <1>12: transport by an isometry keeps the dimension, and projections at distance `< 1` have equal rank. Both complete.
- <1>13: the dominated split over a Hilbert basis is right, and a regular `s ∈ (ρ/2, ρ]` exists.
- <1>14: `ran(A_i − A)` has dimension `≤ 2d` eventually, so `|τ(A_i) − τ(A)| ≤ 2d ‖A_i − A‖`. `trace-in-bases.trace` is used
  for `G` itself (bound, summability) and for `j_i` and `J` (transport), each with its hypotheses met. The split of
  `‖X‖_tr` is right.
- <1>15, <1>16: right, quantifiers as in the type.

**Injectivity** of `X` and `X_i` is used by no step of this proof. The outputs of `heat-functions` take a heat limit, which
contains it, so it enters only through their interface. Nontriviality of `l` is not used.

**Inputs.** The proof cites 3 definitions, 6 truths and 7 module outputs. All are declared, every declared input is cited,
and each is used as its interface states it. No step needs an idea that the proof does not give.
