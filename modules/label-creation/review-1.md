ACCEPT WITH MINORS

Reviewer: GPT-6.2 Sol (high)

- **Minor, statement and cut-code entries.** The Lean types allow `n = 0` with finite A, while the repository's ring-sites notation presupposes a positive size. State that the bin index set is ℤ at n = 0 in the prose statements and corresponding entries.
- **Minor, ⟨1⟩3, substeps ⟨2⟩1 and ⟨2⟩4.** Justify the projection and decomposition within the proof. By ⟨1⟩2, the normalized differences form an orthonormal family. Extend the basis assignment from finite sums to an isometry V and use VV* for F. The same construction for the union of the two families gives the decomposition used in uniqueness.
- **Minor, `label-creation` entry notes and ⟨1⟩8.** Qualify “t occurs twice” by “in A”. One occurrence inside and one outside can be changed. For a singleton A, one offset and amplitude 1, the exchange erases the inside occurrence with letter `j₀` and leaves the outside occurrence in place.

**Independent checks**

- At ⟨1⟩2–⟨1⟩3, erasing t recovers the source and reading t recovers the insertion place. This gives the two orthonormal families with disjoint basis supports. The reflection negates their differences, fixes their sums and fixes the orthogonal complement of the two families. The argument works with uncountably many words.
- At ⟨1⟩8, the glued word has no t outside A because `x t = none` holds globally. At ⟨1⟩9 both source and insertion words of an active exchange have the same occurrences of s and s′, so a failing condition makes the input orthogonal to both even when t is present in A.
- `partial-placement-word` and `pair-amplitude` specify the operations in their Lean signatures, including coincident places and s = s′. For s = s′, both occurrences in the condition refer to the same place. If s or s′ equals t, the action hypotheses are inconsistent and the pair-amplitude exchange has no active sources. If A is empty or g = 0 the gate is the identity. Empty labels or empty J give no choice of t or `j₀`. Nothing changes for n = 1, A all bins or infinite J.
- R1 and R2 can be passed as the condition. The circuit still needs the window-restricted normalization, and each summand must preserve the absence of the other new labels until their own gates. The two action outputs suffice for that induction. The last bridge can use the definitional equality `partialWord (some ∘ x) e = placedWord x e` and the basis rule for `wordFibre`. Support of a product on one run follows from `IsBinSupportedOn.comp`.

Lean elaboration, the normalization for the specific grid law and the assembled circuit were outside this review.
