# Review 1 of standard-duals-exist

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

The verdict assumes the outputs `decomposition` and `biproduct` of orthogonal-decomposition, which I accepted in its own round 1.

## Findings

1. **nit**, step <1>3: "the pairing in `\dref{standard-solution}`" means its first two equations only, without the trace condition. Say so, since <1>4 starts from a pairing that is not standard.

No blocker, major or minor.

## Checked

- Statement against interface. `simple` keeps the given object `X'` and changes only the pairing, in the type, the interface and `lamport.tex`. `exists` is `HasStandardDuals C`: for every `X` some `X'` and a pairing with `IsStandard`. Uniqueness is not claimed.
- Inputs. Only the two declared module outputs and the declared definitions are used.
- <1>1. Same derivation of Schur's lemma as in orthogonal-decomposition, here for endomorphisms only. Checked again.
- <1>2. Clause (ii) gives `q*q = |c|²·1` in `End I`, clause (i) strict positivity.
- <1>3. Both displayed composites are Mathlib's `evaluation_coevaluation` and `coevaluation_evaluation` with the unitors moved to one side.
- <1>4. `E` or `Q` zero would force `1_X = 0`. With `s = (b/a)^(1/4)` the evaluation `sE` has `R` replaced by `sR`, so the two sides on `1_X` are `s²a` and `s⁻²b`, both equal to the square root of `ab`. Both sides are linear in the endomorphism and `End X = ℂ·1`.
- <1>5, <2>1 and <2>2. I rederived both triangles with associators and unitors. The sources and targets of every displayed factor fit. The middle factors are `v_i* v_j` and `u_i* u_j`. The resolution of the identity is needed once for each family.
- <1>5, <2>3. Off-diagonal terms vanish on both sides because of `v_i* v_j`. `u_i* f u_j` need not vanish for `i ≠ j`, and the proof does not say that it does. The diagonal terms are the two traces on `S_i` at `u_i* f u_i`.
- Zero objects: the empty family gives `R = Q = 0` and `1_X = 1_Y = 0`.
- Numerical check of <1>4 and <1>5 in finite-dimensional Hilbert spaces (`scratch/standard-duals-exist/check.py`): three lines with random pairings, rescaled and summed along random unitary bases. Both triangles and the trace equality hold for a random `f`.
- `prose.tex` gives the same argument.

For the Lean prover: `unitScalar_comp_dagger_nonneg` and `endAlgEquivOfSimple` on `main` cover <1>2 and <1>1.
