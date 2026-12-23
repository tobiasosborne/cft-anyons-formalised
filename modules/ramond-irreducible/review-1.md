# Review 1 of ramond-irreducible

Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

## Findings

1. **minor**, ⟨1⟩2 and ⟨1⟩3. "Represents every point of ℝ/ℤ but one", with null sets carried from (a_r, a_r+1) to ℝ/ℤ, has no citation. It is ⟨1⟩1 of `ramond-one-particle`, which is not an output of
   that module. Repair: declare and cite `\tref{mathlib-addcircle-ioc}`. In Lean, put the lemma on null sets in `ForMathlib` or make it public, so that it is not proved twice.
2. **nit**, ⟨1⟩2. `\TurnSpace` is used without `\dref{turn-space}`, and the interface does not declare that definition.
3. **nit**, remark. Three arcs are convenient, not needed. The same proof works with two proper arcs that cover the circle and so overlap at both ends.

No blocker, no major, 1 minor, 2 nits.

## Checked

- **There is no upstream source row.** I compared the interface with the definitions and §4 of the brief, and proved the claim again. The prose of the statement and the Lean type agree. The statements of
  the four inputs from `fock-representation-rules` (verified) match their use.
- **The hypothesis applies.** I_r = p((a_r, a_r+2/3)) is open, connected and not empty, its complement contains the open arc p((a_r+2/3, a_r+1)), and p(a_r) ∉ I_r. In ⟨1⟩2 the vector x comes from the
  surjectivity in `cut`. Its function vanishes off I_r because k determines f on (a_r, a_r+1). So x ∈ M(I_r), as the hypothesis asks.
- **Different arcs.** The overlaps are (1/3, 2/3), (2/3, 1) and (1, 4/3) ≡ (0, 1/3). The unit vector e is the vector of one periodic function, so it is the same vector in Y_r and in Y_s, and no sign
  between the cuts enters. The vector w = c₂(e)c₂(y′)v is again even, so ⟨1⟩7 applies twice, and c₂(e)² = 1.
- **Sum.** Y = Y₀ + Y₁ + Y₂ is an algebraic sum, and the constants, so also δ₀, are included. No closure is needed.
- **The extension S.** Checked on F₊ and on F₋ separately. Both cases use ⟨1⟩9 with δ₀ ∈ Y as one of the two vectors, on an even vector. S commutes with P. Only the commutation of T with the products
  is used, and nothing about T*.
- **The second zero mode.** ⟨y, iδ₀⟩ = i·conj(y₀) is not zero in general, but its real part is, because y₀ is real. The anticommutator contains only the real part. So c₂(iδ₀) anticommutes with c₂(y),
  y ∈ Y. Then D anticommutes with all fields, PD is a scalar, and D = zP is even and odd, so D = 0. I checked the signs in ⟨1⟩13 and ⟨1⟩14 again.
- **Not vacuous.** A Fock representation of ℓ²(ℕ) and an even part exist, and every scalar T satisfies the hypothesis. For all y, y′ and ξ a vector η with j₂η = c₂(y)c₂(y′)j₂ξ exists, so the hypothesis is
  a real condition.
- **Fewer arcs.** If all arcs used miss an open arc L, the conclusion is false. Take g, g′ of norm one supported in L with Re⟨g, g′⟩ = 0. Then c₂(g)c₂(g′) commutes with all the products, and it is
  not a scalar on K. For two disjoint complementary arcs this proof does not apply, since there is no common e. I do not decide that case. It does not matter here, because the hypothesis is for all arcs.
- **The remark on F₂** is right. P c₂(iδ₀) commutes with c₂(y), y ∈ Y, and is odd.
- **Numerically**, for three modes (F₂ = ℂ⁸, Y of real dimension 5), the dimension of the commutant is 1 for the products on the even part, 4 for the products on F₂, 2 for the fields of Y on F₂ and 1 for
  all fields. With subsets of an orthonormal basis of Y in place of arcs, on the even part: three overlapping sets 1, two overlapping sets 1, two disjoint sets 2, one set that misses two vectors 4.
  This is a model in finite dimension, and not a proof about arcs.
