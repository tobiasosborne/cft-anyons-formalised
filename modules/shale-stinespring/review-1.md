# Review 1 of shale-stinespring
Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.6 (xhigh). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **minor**, ⟨1⟩6. The clause `j ≠ i` currently qualifies every conclusion. Apply it only to
   `b_j q_i = q_i b_j`. The proof gives the other identities for each `i` alone, and ⟨1⟩7 uses
   them even for a singleton basis.

## Checked

- The text and Lean interfaces agree. In `exists`, finiteness of the extended sum of nonnegative
  squares is equivalent to real summability. In `overlap`, Cauchy–Schwarz makes the real overlap
  loss nonnegative, so `ENNReal.ofReal` preserves it. If the defect sum is infinite, the upper
  bound is infinite.
- In ⟨1⟩1, the intertwining equations make the bounded operator `U⁻¹V` commute with the source
  field. Irreducibility uses the source representation alone, and its unit vacuum gives the
  scalar's modulus. In ⟨1⟩3–5, the norm, CAR and inner-product rules all use the supplied target
  representation. Expanding the mixed CAR gives the conjugated inner product as written. The
  target vacuum condition gives the defect vector with the stated plus sign and factor of one half.
- The kernel projection induction preserves each existing annihilation condition and bounds the
  loss by the sum of the individual losses. The net of projections uses finite subsets under
  inclusion, so the estimate and the summable tail argument work for arbitrary index types.
  Completeness is supplied on the Fock spaces for the projections. The one-particle argument
  uses dense span from the given `HilbertBasis`, and the rules used here require no separate
  one-particle completeness. The types allow the spaces and index type to live in independent
  universes.
- In ⟨1⟩9–10 the closed cyclic span reduces each pulled-back field. Surjectivity of `R` lets target
  irreducibility apply to its projection. The new vacuum is cyclic, so the functor rule applies with
  the complex-linear identity on the common one-particle space. In ⟨1⟩11–13 the finite removal
  preserves all modes already killed, and uniqueness identifies the common kernel with the line
  through the transported vacuum. For the empty index type, dense span forces `h = 0` and
  surjectivity forces `h₂ = 0`. Both Fock spaces are their vacuum lines by cyclicity, with zero
  defect and zero overlap loss.
- I checked a two-mode example using Pauli matrices `X, Y, Z`. Take the fields on the real basis
  `e₁, i e₁, e₂, i e₂` to be `X ⊗ I, Y ⊗ I, Z ⊗ X, Z ⊗ Y`, with vacuum `|00⟩`.
  The matrices are self-adjoint and obey the CAR. The annihilators kill the vacuum and products of
  the fields generate all four occupation vectors from it. The operator `X ⊗ I` implements
  `R(z₁,z₂) = (conj(z₁), −z₂)` and sends the vacuum to `|10⟩`.
  The two squared defects are 4 and 0, and the overlap loss is 1.
  This attains equality at the coefficient 1/4.

The review uses the declared Fock rules as inputs. The Lean signatures were inspected as text.
