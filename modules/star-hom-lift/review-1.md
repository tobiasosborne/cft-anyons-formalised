# Review 1 of star-hom-lift

Reviewer GPT-6.2 Sol. Prover unspecified. 2026-12-21.

Verdict **ACCEPT WITH MINORS**.

## Findings

1. **Minor**, ⟨1⟩3 and the corresponding prose paragraph. The spectral-radius lemma in the cited truth is over `ℂ`. The bound used here is on `spectrum ℝ (star b * b)`. Cite the real-spectrum norm bound directly. Then the C*-identity gives the required radius (r^2).

## Proposed database entries

- The norm of any point of the real spectrum of a self-adjoint element in a complex unital C*-algebra is at most the element's norm. Checked `IsometricContinuousFunctionalCalculus.norm_spectrum_le` in `Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Isometric.lean:171`. It applies to the real isometric calculus with the self-adjoint predicate.

## Checked

- The interface asks for a lift of each point already in the image. This supplies the bounded lift used in the L42 §1 review when the designated homomorphism is surjective. A projection from a direct sum of matrix algebras gives the same bound by filling the other summands with zero.
- For (b=0) the zero lift suffices. For (r>0), the piecewise function agrees at both joins and ( |t h(t)^2|=min(|t|,r^2)). Both calculus arguments are self-adjoint. The blessed contractivity result supplies continuity for `StarAlgHom.map_cfc`. Multiplicativity and the adjoint law give (x^*x=g(a^*a)), and the calculus bound and C*-identity give the stated inequality.
