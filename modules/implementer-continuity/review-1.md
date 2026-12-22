# Review 1 of implementer-continuity
Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.6 (xhigh). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **nit**, `module.toml`, statements of `continuous` and `connected`. Say explicitly that
   the sums are in `[0, ∞]`, as in the shared convention in the Lamport statement.

## Checked

- The outputs agree with their Lean types under the extended-sum convention. In ⟨1⟩2–3,
  `(U⁻¹ P₂ U)P` commutes with the source field, and the two involution identities force the
  scalar to be a sign. Both parities come from the supplied Fock representations. They fix their
  respective vacua and anticommute with their own fields, so the parity range rule applies with
  the corresponding even-part data. In the positive case the inverse implementer maps back
  between the fixed spaces, giving surjectivity of the restriction.
- In ⟨1⟩4, oddness gives zero vacuum overlap because both vacua belong to their even ranges.
  The overlap estimate then forces the squared defect to be at least 4. In the two-mode check
  with fields `X ⊗ I, Y ⊗ I, Z ⊗ X, Z ⊗ Y` on `e₁, i e₁, e₂, i e₂` and vacuum
  `|00⟩`, the parity is `Z ⊗ Z`. The implementer `X ⊗ I` of
  `(z₁,z₂) ↦ (conj(z₁), −z₂)` anticommutes with that parity and sends the vacuum to
  `|10⟩`. The squared defect is exactly 4. Thus equality at the threshold can give an
  odd implementer.
- In ⟨1⟩5, the relative implementer acts on the source Fock space for the relative real
  isometry on `h`, so the overlap estimate uses the source pair on both sides. A zero vacuum
  coefficient away from `s₀` admits the chosen phase 1. The estimate uses the extended sum
  and needs no global finiteness bound. With the chosen phases the vacuum converges in norm,
  and the pointwise hypothesis on `R_s` gives invariance of the closed subspace of
  convergence under every field. Cyclicity makes this subspace all of `F`. The proof uses
  neighbourhood limits and applies in arbitrary topological spaces.
- In ⟨1⟩6, each application of the existence input has a finite extended squared-defect sum
  from the strict bound. This gives the real summability that input requires. The base point
  uses the source and target representations, and a nearby relative map uses the source
  representation on both sides. Composing with its even implementer or its inverse gives
  both directions of local membership in `G` without any condition on absolute defects far
  from the base point. Preconnectedness and the base point give `G = X`. The final phase
  comparison uses uniqueness for two implementers of the same map.
- For an empty basis, `h = h₂ = 0`. The even ranges are the entire vacuum lines, and the
  absolute coefficients of the implementers are independent of their phases. For a singleton
  parameter space, continuity is automatic and the connected claim reduces to the small-defect
  case at its sole point. The proof uses arbitrary basis index types, with completeness supplied
  on the Fock and even spaces where the cited rules require it. The restrictions are isometries
  between the supplied spaces and impose no common-universe condition.

The review uses the declared module outputs as inputs. The Lean signatures were inspected as text.
