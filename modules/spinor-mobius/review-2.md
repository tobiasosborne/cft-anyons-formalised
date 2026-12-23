# Review 2 of spinor-mobius

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (xhigh). Date: 2026-12-23.
Subject: only the second output `unit_vectors`, steps ⟨1⟩28 to ⟨1⟩31, and the last paragraph of `prose.tex`. The first output is covered by `review-1.md`.

Verdict: ACCEPT

## Findings

1. **nit**, the statement of `unit_vectors`. It omits (d) and does not say that its `u` is that of `exists`. As two existential statements the outputs cannot be combined formally. Nothing is lost: every vector is the one-particle vector of some `f`, so (e) fixes every `u(g)δ_n`, hence `u`. For a rotation (e) gives (d) by a short computation. A module that needs (d) and (e) for one `u` must do that computation, or (d) could be added as a clause, since `exists_spinor_mobius_aux` already proves both.

## Checked

- **Statement against type, read clause by clause.** (a) to (c) are the clauses of `exists`. In (e) the pairs `⟨re, im⟩` are α = (a+d + i(b−c))/2 and β = (d−a + i(b+c))/2, with a, b, c, d the entries of `g⁻¹` (not of `g`) in rows. `fourier 1 t` is z = exp(2πit) at period one. The type writes the negative power as `(q^(n+1))⁻¹`, which is q^(−(n+1)). The hypothesis `IsMajoranaVector f (u g δ_n)` is the database definition, with the conjugate and the factor √2, and it can always be met by `majorana-one-particle.function`. The measure is that of `TurnL2`.
- **Texts.** By script, up to white space: the `type` is the statement of `exists_spinor_mobius_single` in the Lean file, and the `statement` is the text in `lamport.tex`. I did not build Lean.
- **Denominators.** |α|² − |β|² = ad − bc = 1, so |β̄z + ᾱ| ≥ |α| − |β| > 0 for every t. The numerator is z times the conjugate of the denominator, so |q| = 1 and the inverse power is defined everywhere, not only almost everywhere.
- **Steps ⟨1⟩28 to ⟨1⟩31.** Rederived. ⟨1⟩28 is ⟨1⟩8 on the class of χ_k with ⟨1⟩3. ⟨1⟩29 is ⟨1⟩13 at x = δ_n, where the two frequencies n and −n−1 differ, and it agrees with ⟨1⟩27, ⟨2⟩1 at λ = 1. ⟨1⟩30 uses only the intertwining rule of ⟨1⟩12 and the linearity of S_g. ⟨1⟩31 takes k = n and k = −n−1. The u is that of ⟨1⟩20, so (a) to (c) carry over. The prose paragraph is the same argument.
- **Numerics, own script** (4096 points of the circle).
  - The formula agrees with a computation without α and β: exp(−πit) times the real function √2 cos((2n+1)πs)/r of g⁻¹(sin πt, cos πt), in polar form with angle πs and radius r. 200 random g, n = 0, 1, 2, 5, relative error at most 3e-14. The reality condition holds to 3e-14.
  - The coefficients √2·conj f̂(m) of the formula give the matrix of u(g), truncated at 700 modes. On the first 40 modes, for one random pair g, h near the identity: unitary to 1e-15, u(g)u(h) = u(gh) to 3e-15 (the opposite order fails by 0.93), u(−1) = −1 to 5e-15, and (d) at θ = 0.7 to 1e-14.
  - A bump supported in the chart interval S = (0.2, 1), moved by that matrix, vanishes off gS to 1e-9 and does not vanish off g⁻¹S. So the use of g⁻¹ in (e) fits (c).
- **Database check.** `db.py check` reports one error, that this module changed since its acceptance. That is expected until it is accepted again.
