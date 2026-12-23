# Review 1 of periodic-sampled-fields
Reviewer: Claude Opus 5.6 (high, fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, first paragraph of the proof: that (a,a+1) represents ℝ/ℤ with Lebesgue measure on both sides is the truth `mathlib-addcircle-ioc`. It is declared as an input but never cited. Cite `\tref{mathlib-addcircle-ioc}` there, next to `\dref{turn-space}`.
2. **nit**, step <2>1 of <1>6: "zero for almost every t ∉ A" is a statement on ℝ/ℤ in the definition of 𝒱(I) and on ℝ here. The first paragraph covers the change. In Lean, `mem_majoranaSpace_iff_ae` should be tried first.

## Checked

**Statement.** It is true, and the text agrees with the Lean type in `module.toml` and in the statements file. I read the Lean definitions of both site vectors, the embedding, the cut and the point of the circle against the database. In the Lean type, `x / 2` in the last clause of (i) is division of naturals and all other divisions are real, as the text says. For r = 0 the first condition of (i) reads 0 < x < 0, so the family is zero. Only the limit is claimed, so small r cost nothing.

**Conjugation and the coordinate (0,0).** I derived the entries from the definitions.
- With f = e^{-πit}F on (a,a+1), x(F)_m = √2∫e^{2πi(m+½)t}F. The conjugate stands in the branch 0, so its frequency is -(m+½), that of the site vector at (0,m). The branch 1 is not conjugated and has +(m+½), again that of the site vector.
- On the periodic side the branch 1 is shifted by one: q¹_m = y(F₁)_{m+1} has the frequency m+1, that of the periodic site vector at (1,m).
- (1-(-1)^x i)(F₀+(-1)^xF₁) = F₀ - iF₁ + (-1)^x(F₁ - iF₀). The limit is ∫F₀ - i∫F₁, which is y₀ - i z₀. The normalisation √(1/n) at (0,0) matches the missing √2 of the zeroth entry.

**Sites beyond the first turn.** t = x/n is the real number in (a,a+1), not its remainder. The formula of the antiperiodic site vector holds for every natural x and carries the seam sign. The factor e^{πit} of the cut is taken at the same real t. So the two agree for every a ≥ 0, and no sign has to be put into the coefficients. In <1>8 two elements of X_r differ by less than n, so their remainders differ, and `seam` and `period` are applied as often as needed. The signs (-1)^{i+j} matter only for x = y, where i = j. Only r ≥ 1 is used, as `seam` requires.

**The points of the spins.** i = ⌊x/2⌋ gives i/2r = 2i/n with 2i ∈ {x-1, x}. The coefficients are zero unless nδ > 1, and a nonzero coefficient has d(x/n) > δ > 1/n. As d is 1-Lipschitz, d(2i/n) > 0. This holds for every r, because the family is zero when nδ ≤ 1. The last choice keeps it, because the infimum is taken over D_r only.

**One set of coefficients, both limits.** In <1>6 one pair F₀, F₁ serves p and q, by the isometry of `two-branch-periodic-cut.map`. In the last step the error e_r is the larger one of the two, so the choice at r is one family for both limits. This is not two diagonal sequences.

**Density, <1>5.** The cut-off sequence is the vector of the trigonometric polynomial κ: κ̂(m) = conj(y_m)/√2 for 1 ≤ m < M, and M ≥ 1 keeps y₀. The error is given by `function` with the coefficients 1 and -1. The factor χ_j is chosen for k and then multiplied to κ, with 0 ≤ χ_j ≤ 1. The function k need not be bounded or vanish near the ends of the arc.

**Limits, <1>7 to <1>12.**
- <1>7: both sums run over all integers because G vanishes off (a,a+1). At most n+1 cells and at most n pairs contribute. The function G is continuous on ℝ and not periodic, so the cells at a and a+1 need no separate treatment when na is no integer.
- <1>10: the cross term 2(-1)^xF₀F₁ alternates and tends to 0.
- <1>11: r > m makes the mode exist. The two signs cancel for F₁ at (1,m).
- <1>12: M is chosen before r. For fixed M there are 2M coefficients, and the tail is the difference of two convergent numbers.

**Numbers** (numpy, `scratch/review-g16/check.py` and `control.py`).
- Both Gram matrices on X_r are the unit matrix, for r = 1, 2, 3, 5 and a = 0, 0.3, 1, 2.77, 5.5.
- Two smooth bumps, p and q computed from the definitions by Fourier transform, the coefficients of the proof. Errors of v_r against p and of w_r against q:

| a | r = 4 | 16 | 64 | 128 |
|---|---|---|---|---|
| 0 | 6.1e-2 / 6.4e-2 | 1.6e-3 / 1.5e-3 | 2.5e-6 / 2.3e-6 | 1.5e-8 / 1.4e-8 |
| 0.3 | 4.3e-2 / 5.0e-2 | 1.2e-3 / 1.2e-3 | 1.8e-6 / 1.8e-6 | 1.1e-8 / 1.1e-8 |
| 2.77 | 4.4e-2 / 6.0e-2 | 1.1e-3 / 1.2e-3 | 1.9e-6 / 1.9e-6 | 1.2e-8 / 1.1e-8 |
| 7.45 | 5.7e-2 / 5.9e-2 | 1.5e-3 / 1.5e-3 | 2.3e-6 / 2.2e-6 | 1.4e-8 / 1.3e-8 |

- Controls at a = 2.77, r = 64: with +i at (0,0) the error is 0.22, and with the branch 0 of q conjugated it is 0.53. The right one gives 1.3e-6.
- Functions with jumps at the ends of the arc, both limits at once with the best common coefficients under (i). The squared relative distance falls from about 0.1 at r = 4 to between 5e-4 and 2.5e-3 at r = 256, also for the arcs (0, 0.5) with a = 0 and (1.3, 2.2) with a = 1.3, which begin at the cut.
- Points of the spins: 790 000 sites with nδ > 1 and d(x/n) > δ, for random arcs, random a in (0,6) and r < 30. All points lie in the arc.

**Not checked.** `periodic-majorana-ring` is still open. I checked its two outputs used here by numbers only, and `period` by the formula.
