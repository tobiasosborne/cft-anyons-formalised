# Review 1 of sampled-fields
Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (xhigh). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, `module.toml`, notes. They describe an older variant: functions with compact support in I and a diagonal sequence. The proof uses functions that only vanish off J, and near-best approximation. Bring the notes in line.
2. **nit**, `module.toml`, inputs. `turn-space` is declared but never cited. Cite it where $\TurnSpace$ first occurs, or leave it as it is for Lean.
3. **nit**, for the Lean prover. <1>1 is `continuous_circleTurnPoint_lift` and `circleTurnPoint_surjective`. <2>1 of <1>3 is `mem_majoranaSpace_iff_ae`. All three are in `Defs/`.

## Checked

**Statement.** It is the density half of the support argument in F5.6 of the source (`research/ising-limit.md`, unchanged since d0661a7), for the embedding by modes in place of the maps of a chain, and for the sites in I in place of the inner collar.
- *Conjugation.* For g = e^{πit}φ real and antiperiodic, φ̂(m) is the coefficient of g at the frequency m+½. F5.6 has the creators at positive frequencies on the branch 0 and at negative ones on the branch π. So the entries are √2 φ̂₀(m) and √2 times the conjugate of φ̂₁(m). This is \dref{two-branch-space}, with the conjugate on the branch 0 only.
- *Small r.* For r = 0, or if no site lies in I, the span is {0} and g_r = 0 is the only choice. Only the limit is claimed, so nothing is lost.

**Density, <1>1 to <1>6.**
- ψ has the coefficient conj(w_m)/√2 at m ≥ 0. The other terms have the frequencies -(m+1) < 0 and do not disturb it. The symmetry holds term by term. So ιw' = ψ, and the isometry gives the error without any statement about negative coefficients.
- χ_k is real, so the product with ψ keeps the reality condition at every point. J^c is not empty, so the distance is defined, and it is closed, so d > 0 on J. The order of choice is right: first k for h, then ψ, with 0 ≤ χ_k ≤ 1.
- <1>6: conjugation is isometric on ℓ², and conj(x) is the vector in 𝒱(I). The conjugate is taken back in the first component of u.

**The turn 0, the point ∞ and the seam.** φ lives on ℝ/ℤ, so no arc is special. The sign sits in e^{πix/n} with 0 ≤ x < n. The site vector and this factor both change sign under x → x+n, so the products a_x v_x do not depend on the representative. This is the seam rule of `majorana-ring.seam`. In <1>10 the factor turns the half-integer frequencies into the integers m and m+1. So every G in <1>7 is continuous on ℝ/ℤ, which <1>7 needs, for its pairs of neighbours too.

**Limit and sum, <1>7 to <1>11.**
- Both estimates of <1>7 are right. n = 4r is even, so the alternating sum splits into n/2 pairs.
- <1>9: the a_x are real, so only Re⟨v_x, v_y⟩ enters, and that is all that `orthonormal` gives. The cross term alternates.
- <1>10: at (1,m) the two signs cancel for φ₁, and e^{2πi(m+1)t}φ₁ is the conjugate of e^{-2πimt}φ₁.
- <1>11 exchanges no limit with an infinite sum. For fixed M there are 2M coefficients, and the tail of w_r v_r is the difference of two convergent numbers. M is chosen before r.

**The same arc at every r, <1>8, <1>12, <1>13.** A coefficient that is not 0 has x/n in J, so its site is in I. A site at an end point has the coefficient 0. The infimum is over the span for I itself at every r, and the strict inequality with 1/(r+1) needs no closed subspace.

**Numbers** (numpy).
- Squared relative distance of f from w_r(L_r), as a projection on the site vectors in I. The functions jump at the ends of the arc, so they are not in C:

| Arc in turns | r = 1 | 16 | 256 | 1024 | x not conjugated | branches exchanged |
|---|---|---|---|---|---|---|
| (1/10, 2/5) | 0.62 | 2.1e-2 | 1.3e-3 | 2.6e-4 | 0.21 | 1.00 |
| (-1/5, 3/20), contains 0 | 0.83 | 3.8e-2 | 2.3e-3 | 2.8e-4 | 0.10 | 0.21 |
| (3/8, 3/4), contains ∞, ends on sites | 0.87 | 2.6e-2 | 1.7e-3 | 4.1e-4 | 0.46 | 0.64 |
| (3/10, 6/5), contains 0 and ∞ | 0.37 | 2.2e-2 | 1.3e-3 | 1.6e-4 | 0.18 | 0.31 |
| (0, 1/2), ends at 0 and ∞ | 0.62 | 5.1e-2 | 3.3e-3 | 8.3e-4 | 0.47 | 1.00 |
| (1/1000, 3/1000) | 1 | 1 | 0.34 | 8.7e-2 | 0.95 | 1.00 |

  The last two columns are controls at r = 1024. They do not tend to 0. In the last row there is no site in I for r ≤ 64.
- The explicit v_r for continuous functions with a square-root cusp at the ends, so without compact support in the arc: relative error at r = 1024 at most 8e-4 for the first five arcs and 0.13, still falling, for the last. The norms agree to 6e-8, or 5e-7 for the last arc. The a_x are real and vanish off the arc. With the seam sign left out the error stays at 1.57 and 0.42 for the two arcs through the turn 0.

**Not checked.** I compared the Lean type with the text by reading only. The definitions are not on `main` yet.
