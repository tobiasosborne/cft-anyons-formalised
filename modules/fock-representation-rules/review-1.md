# Review 1 of fock-representation-rules

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **minor**, choice of order before ⟨1⟩18. The proof invokes the well-ordering theorem without a truth entry. The entry proposed below supplies the order for all index types.

## Checked

- Compared all ten text statements with the Lean output types and the field and even-part definitions. Polarization gives `2 Re ⟪f,g⟫`, and testing the norm on the unit vacuum gives the lower bound. With the second slot linear, `Re ⟪f,i g⟫ = −Im ⟪f,g⟫` and `Re ⟪i f,g⟫ = Im ⟪f,g⟫`, so the mixed anticommutator is `⟪f,g⟫ 1`. The annihilator has the plus sign in front of `i c(i f)` and kills the vacuum. The creator has the minus sign and is complex linear, so the vacuum inner product has the stated slots and no conjugation.
- Moving an annihilator past the leftmost creator gives the term `⟪f,g⟫ w(l)` and the remaining product `−a†(g) a(f) w(l)`. This proves invariance of the span of creator words and hence density by cyclicity. It also checks the Gram comparison in `functor`, which uses the isometry of `u` for the coefficients and its surjectivity for density in `F₂`. The isometry extension uses completeness of `F₂`, and its closed range uses completeness of `F`. The common annihilator kernel is the vacuum line, which suffices for arbitrary bounded `T` in `irreducible`. These arguments work for incomplete `h` and `h₂`.
- In `unitary`, `Γ` is chosen before the family on `X`, and fixes the vacuum and intertwines the field for every unitary. Intertwining first by `v` and then by `u` produces `uv` in the Lean multiplication order. The estimate in ⟨1⟩13 uses isometry uniformly in the parameter and continuity of each evaluation `u(x)f`. It works for any topological `X` at its universe, including the empty space. The sequential argument there tests closedness in the metric space `F`, so it puts no countability condition on `X`.
- The closed subspace in `even_part` is a subtype of `F` and gives `H` in the required universe. The parity construction uses the isometry `−1` on `h`, which also works for incomplete `h`. Every bounded `P` satisfying the two hypotheses of `parity` agrees with the constructed involution by cyclicity. Its projection `(1+P)/2` has range equal to the closed even orbit: the proof uses invariance by the two-field products in exactly the stated unital algebra. Self-adjointness then identifies the orthogonal complement with the minus eigenspace.
- In `basis`, the increasing creator products give one `b` for all even parts and all triples `(u,z,U)` at the stated universes. Occupancy of an index is detected by `a†ᵢ aᵢ`, and the norm induction requires just distinct indices. The totality argument uses finite lists and a dense one-particle span, so it covers uncountable `ι`. In Lean `HilbertBasis ι ℂ h` already includes an isometric equivalence with complete `ℓ²(ι,ℂ)`. The proof itself only needs orthonormality and density on `h`, plus completeness of `F` to obtain the output Hilbert basis. The diagonal formula uses complex linearity of the algebraic map `u` to intertwine the creators with the same `zᵢ`. It assumes neither continuity nor unitarity of `u` or unitarity of `U`. Rightmost creator first gives the scalar `zᵢ₁ ⋯ zᵢₘ`, with order immaterial for these complex scalars.
- At `h = 0`, cyclicity makes `F` the vacuum line, the second quantisation sends the only unitary to the identity, every admissible parity is the identity, and every even part has range `F`. An empty `ι` forces this case and leaves exactly `b∅ = Ω`, with eigenvalue the empty product `1` for every allowed `U`.

## Proposed database entries

- Every type `α` admits a linear order with well-founded strict order. Mathlib v4.36.0, `Mathlib/SetTheory/Cardinal/Order.lean:530–534`, `exists_wellFoundedLT`. The statement has no nonemptiness or countability hypothesis. Shared with `fock-representation-exists`.
