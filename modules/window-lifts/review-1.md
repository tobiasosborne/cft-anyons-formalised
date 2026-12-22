# Review 1 of window-lifts
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high), a separate agent. 2026-12-22.
Verdict: ACCEPT
## Findings
None that needs an edit.

## Checked
- **Words against type.** Same hypotheses in the same order, same four conclusions. Λ is chosen after `A`, `b`, `B`, `good` and `P`, and before `a`. That is what `cut-code-lifts` needs.
  `X` only carries a `Star`, so no involution law, linearity or unit is assumed or claimed. The consumer (`CyclicVectorCode`) asks for none: in particular Λ(1) = 1 is not claimed, and it fails in general, because the scalar off the window words is 0.
- **Hypotheses.**
  - They are not vacuous. Example with N = 1: `X` = B(H), ν the norm, `good` everything, `P x a = a` if the bin of x₀ is in `A` and 0 otherwise. All four hypotheses hold, and Λ is not zero.
  - `hcongr` is needed: two good placements with one mask are served by one entry of the window operator.
  - `ν ≥ 0` is needed exactly if `good` is empty; with ν(a) < 0 the statement would then be false. In the use ν is the operator norm, so it cannot fail.
  - `J ≠ ∅` cannot fail in the use, since the vacuum has norm one.
  - The degenerate cases N = 0, g = 0 and `A` = ∅ or everything are covered by the same argument.
- **Steps.** Re-derived all of them. The placement chosen for a mask does not depend on a, so ⟨1⟩4 and ⟨1⟩8 are right. ⟨1⟩5 proves slot locality only for masks of good placements, and `word-fibres.action` is applied only there.
  The norm rule needs the bound for all masks and for the scalar; ⟨1⟩3 and |0| ≤ ν(a) give it. The adjoint rule returns the scalar conj 0 = 0 and the same letter j₀.
- **Inputs.** The types cited for `word-fibres.action`, `.support`, `.norm` and `.adjoint` agree with the outputs of that module, which is verified. `placeMask` and `IsSlotLocal` in the library say what the proof uses.
- **Lean draft.** I elaborated it: `window_lifts` uses only the three standard axioms, and its conclusion agrees textually with the interface. The verdict on the statement does not rest on this.
