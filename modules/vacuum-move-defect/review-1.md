# Review 1 of vacuum-move-defect

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

None.

## Checked

There is no source row. I compared with `cyclic-vector-code-exists/proposal.md` §3.1 (Fact B), §3.3 (summable error) and `definitions.md` (c), (d).
The outputs of `moving-vacuum` are taken as its interface states them; I did not review that module.

- **norm.** Re-derived. The hypothesis on adjoints is used only at `a*` in `A(I)`, which is available. `S*S` commutes with every `A(I)`, and `IsIrreducible` in Lean is exactly
  "the centralizer of the union lies in the scalars". `z = ‖SΩ‖²` uses `‖Ω‖ = 1`, which is a field of the net, so `H ≠ 0`. `S = 0` and `K = 0` give `0 = 0`. No linearity, unit or
  compatibility of `π` is needed, and none is claimed. A 2×2 model with multiplicity 3 and a non-isometric difference of two intertwiners agrees numerically
  (`scratch/review-vacuum-data/norm.py`).
- **Same family for both terms.** `moved` for `(x, x', y')` speaks of every `π` pasted for `y'`, the radius `ρ_{k+1}` and `W_{k+1,x'_i}`. None of these depends on `x`.
  `moved` for `(x', x', y')` has the same class, literally the same `IsPasted` term in Lean. Its hypotheses are `F_k(x') ≠ 0`, `0 ≤ ρ_{k+1}` and the same two facts on `y'`. So the "for every `π`" half of
  the second use applies to the `π` from the first use. `pasted-representation.unique` is not needed, although the proposal names it.
- **Lifts.** `lifts` is used once, for `(x, x')`, and only its `y'` is kept. No second lift of `x'` appears, so different lifts of `x` and `x'`, or a crossing of the seam, cannot matter. The statement
  itself has no lifts.
- **Vanishing amplitudes.** If one is zero, `D(x',x)` is a real multiple of an isometry, and `‖D‖ = ‖DΩ‖` holds without intertwining. If both are zero, `D = 0`, which step ⟨1⟩6⟨2⟩1 covers.
  `G(x',x)J_k(x)` is an isometry for every `x`, by the type of `movingVacuum` and of `moveGates`. So the case needs nothing about the support of `F_k`.
- **k = 0.** The gates go from `W_{0,x_i}` to `W_{1,x'_i}`, as in the first moves of stage 1. `N_0 = m ≥ 2` since `m` is even and not 0, so `i - 1 ≠ i`. `moved` and `continuous` are stated for all `k`.
  Nothing in the proof is special at `k = 0`.
- **Order of the quantifiers.** `ρ_{k+1}` and `h₀` are fixed from `k`, `δ`, the net and the data. `x`, `x'`, `η` come after `h` in the statement, in the Lean type and in ⟨1⟩8. The threshold `ρ_{k+1}`
  is included in `h`, which `moved` needs. The non-strict `‖x'_i - x_i‖ ≤ h` against the strict `d < h₀` is handled by `h₀/2`.
- **Continuity.** What is used is joint continuity of `(x,x') ↦ F(x)G(x',x)J_k(x)Ω - F(x')G(x',x')J_k(x')Ω` on `P × P`, for the one vector Ω. `cut-change.family` gives joint strong continuity in
  the old and new real cuts, and its order "odd product times even product" is that of `moveGates_val`. The small lifts in ⟨1⟩4⟨2⟩3 carry this to the circle. The product estimate at `(x⁰,x'⁰)` is right,
  with `ζ = J_k(x⁰)η` fixed and `G` unitary. The second term is the first one composed with `(x,x') ↦ (x',x')`. No norm continuity of `x ↦ J_k(x)` is claimed or used.
  `F_k` is continuous by `continuous_cutLaw`.
- **Uniform continuity.** The comparison is between `(x,x')` and `(x,x)`, at distance `d(x,x')`, and `f(x,x) = 0`.
- **Typed forms.** `norm` and `defect` say what the statements say. In `defect` the gates have the old family first and the new one second, with `x` for the old and `x'` for the new cuts in the first
  term, and `x'` for both in the second. The two amplitudes are `F_k(x)` and `F_k(x')`, with `D.ξ` and `cutJitter D.q`. This is the form in which `cut-code-error` declares the input.
- **Hypotheses.** Strong additivity enters through `moved`, irreducibility through `norm`. Both hold together with the data for the trivial net.
