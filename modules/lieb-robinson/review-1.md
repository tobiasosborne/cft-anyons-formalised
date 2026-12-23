# Review 1 of lieb-robinson

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

## Findings

No blocker, major or minor.

1. **nit**, `module.toml`, `notes`: they describe a Grönwall argument for weighted commutators and suggest a supremum over B. The
   proof does neither. Say instead: induction on k, with the evolution on A, no supremum.
2. **nit**, step <1>2 and the remark: as worded (β given only on [0,q]) the step is the primed lemma
   `image_norm_le_of_norm_deriv_right_le_deriv_boundary'`. The unprimed one named in the remark wants `HasDerivAt B (B' x) x`
   for every real x. Both uses satisfy that, since β in <2>10 and u ↦ Mu in <1>9 are smooth on ℝ. For <1>9,
   `norm_image_sub_le_of_norm_deriv_right_le_segment` in the same file fits directly.
3. **nit**, remark on step <2>1: `hasDerivAt_exp_smul_const` differentiates `exp (u • x)`, while `evolution` has
   `exp (((t : ℂ) * Complex.I) • H)`. In Lean, first rewrite the exponent as `t • (Complex.I • H)` with t real and take 𝕂 = ℝ.
   The primed version gives the derivative with the generator on the left.
4. **nit**, notation: S is an operator in <1>1 and a time in `uniform`, and d is both the metric and a number. No ambiguity results.

## Checked

**Statement against source.** `collar` and `uniform` are L83.2 with (3). The hypotheses are (2) of the source with J for J_*, and the
speed 2e·r·g·J is the same. The exponent of `collar` is that of the source's <1>2 at one stage, and the prefactor
2|t| Σ‖h_z‖ is that of its <1>QED. The extensions are true: infinite-dimensional K, empty supports, any filter, ℓ and d of any sign.
The prose and Lean statements of the three outputs agree, and so do the database definitions and `Defs/LocalInteraction.lean`.

**Constants.** I re-derived the induction <1>6. One overlap replaces d by d − R, hence the factor e. At most g labels,
each with ‖h_y‖ ≤ b, and the 2 of ‖[B,C]‖ ≤ 2‖B‖‖C‖ give μ = 2gb. So E' is bounded by 2‖A‖‖B‖(eμ·e^{λu−d/R} + μ(μu)^k/k!),
which is β' exactly because λ = eμ. The base k = 0 needs (μu)^0 = 1, also at μu = 0. In `collar` the admissible number is ℓ − R, which gives 1 − ℓ/R.

**Overlap count.** N is a set of labels, so equal supports count separately, as in `card_le`. N is a subset of the labels counted
for z, and z itself is counted if its support is not empty. Labels with empty support are never in N. They go into H_0, which is
correct because M(∅) commutes with every M(S').

**Moving frame, <1>5.** H_0 commutes with B, so [B,[H_0,C]] = [H_0,[B,C]], and the H_0 terms of E' cancel. H_0 does not depend on time.

**Signs of t.** s = ±1 enters only through |s| = 1. <1>8 uses the time −t, and W(t)[B, τ^U_{−t}(A)]W(−t) = [τ^U_t(B), A]. In <1>9,
f' is the conjugate of −is[H − H^U, c(u)], and step <1>7 is applied at the time su with |su| = u ≤ q.

**Degenerate cases.** O empty, a support empty, no labels, U = X, g = 0, d ≤ 0, ℓ ≤ 0, S < 0 and S = 0 all pass. The sign of b is
used only when a label exists. The facts <1>4 (b) to (d) use only the triangle inequality, symmetry and d(x,x) = 0, so a pseudometric is enough.

**Mathlib.** I read both boundary lemmas in `Mathlib/Analysis/Calculus/MeanValue.lean` (v4.36.0). They need continuity on [a,b], right
derivatives on [a,b), ‖f a‖ ≤ B a and ‖f'‖ ≤ B' on [a,b). Steps <3>1 and <3>2 supply this. The comparison is non-strict, so no
ε is needed. `hasDerivAt_exp_smul_const` and `FloorSemiring.tendsto_pow_div_factorial_atTop` exist.

**Limit in `uniform`.** With R = r·a and b = J/a the exponent is 1 + L − ℓ/(ra) + 2egJS/a = 1 + (aL − κ)/a, κ = (ℓ − 2ergJS)/r > 0, using
Σ‖h‖ ≤ e^L. From aL → 0 it is eventually at most 1 − κ/(2a), which tends to −∞ since a > 0 and a → 0. The bound is free of t and A.

**Numerics.** On 12 random chains of 7 qubits (range 1, some with a repeated support, a one-site term or a term of empty support) and
|t| from 0.001 to 0.2 with both signs, `commutator`, the inequality of <1>6 for k ≤ 5 and `collar` all held. The smallest ratio of bound to
actual value was 1.37 for the first two. `collar` was far from sharp. This is a sanity check only.

I did not build any Lean proof. The Lean files still have `sorry`.
