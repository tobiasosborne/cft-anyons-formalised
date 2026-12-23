# Review 1 of spinor-generators
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, title of `lean/CftAnyons/Results/Nets/SpinorMobiusGenerators.lean`: "The generators of the one-particle representation".
   The theorem gives derivatives at the unit vectors and nothing on self-adjoint generators. The title of the module says
   "Derivatives", which is better.

No blocker, major or minor.
## Checked
- **Statement.** True as stated, including n = 0. The Lean `type` in the interface, the Lean file and the `statement` agree, and the
  `statement` is the one in `lamport.tex`. For n = 0 Lean has δ_0 with the factor 0 where the text drops the term.
- **Steps, re-derived by hand.** <1>1: α' = i(r − q)/2 and β' = p − i(q + r)/2 from the entries of g⁻¹. <1>2: |α|² − |β|² = det g⁻¹ = 1.
  <1>4: the bound 2K and the difference identity. <1>5: the four product-rule terms, and the case n = 0. <1>6: all six characters.
  <1>7: the reality condition, and that −m − 1 is never in ℕ. <1>8: the three coefficients. <1>9: clause (e) of the input applies to
  f = ι(u(g_t)δ_n), and both forms of the function agree where M, N ≠ 0. <1>10: only real scalars pass through ι, which is only real-linear.
- **Inputs.** `spinor-mobius.unit_vectors` as quoted agrees with the statement of `exists_spinor_mobius_single` in Lean, and its
  clauses (a), (b), (c) are the first three properties here. The hypotheses of `majorana-one-particle.function` are met.
- **Numerics, own script** (`lean/scratch/review/spinor.py`, not in git). Entries √2·conj f̂(k) by FFT from the formula of the input, central
  difference with step 1e-4, against the stated vector. Largest error of an entry:

  | direction | n = 0 | n = 1 | n = 2 | n = 5 |
  |---|---|---|---|---|
  | p | 1.0e-8 | 4.7e-8 | 1.4e-7 | 1.1e-6 |
  | q | 3.8e-9 | 2.6e-8 | 8.6e-8 | 7.0e-7 |
  | r | 3.7e-9 | 2.6e-8 | 8.6e-8 | 7.0e-7 |

  A mixed direction, the rotation (0, ½, −½) and a curve that is not a one-parameter group agree too (at most 3.4e-6).
  For one pair of matrices u(g)u(k) = u(gk) and the norms are 1 up to 1e-15, w is the Cayley image of g⁻¹x, and the
  derivatives in the directions p and q have the bracket of the Lie algebra.
- **Not checked.** No Lean build. The Lean proof was being written during this review.
