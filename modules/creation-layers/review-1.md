# Review 1 of creation-layers

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.6 (high). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

None.

## Checked

- The Lean output matches the written statement and the circuit design. The two ordered layer products apply layer 0 first. `Fin N` addition wraps the second old label to `evenLabel 0` at the last index. The first old label is `evenLabel i`, and its bin determines the window. The input interleaves present even labels with absent odd labels. The output interleaves their unchanged even places and letters with the odd places and letter `j₀`. `IsCreationRule` gives the three assumptions in words, and the result sums over all functions from `Fin N` to the full place set.
- In ⟨1⟩1–⟨1⟩4, the fixed-layer runs are disjoint by dividing the representative of `j - 2r` by four. Across the two layers each bin selects exactly one start by taking the even bin at or immediately before it. This also distinguishes the two starts for `m = 4`, when their runs are equal as sets. The creation input makes each factor unitary and supported on its run for arbitrary restricted amplitudes. In ⟨1⟩3 the coefficient sum for a product is absolutely convergent by Cauchy–Schwarz on the basis coefficients of `O† B_v` and `O' B_w`. When the exterior letters agree, each intermediate local word extends uniquely to that exterior, so the product has the stated support. These facts apply to the prescribed list order, including on words with repeated labels.
- In ⟨1⟩5–⟨1⟩8, the even places and letters are fixed in every summand. For a given `i`, its active pair `(a_i,i)` occurs exactly once in the actual order of application. Before that factor, `i` is outside `S` and the odd label is absent in every bin of every summand. At any other start for this `i`, the first old label fails the first-two-bins test. Both old labels differ from the target by parity, so `no-action` applies before and after the active factor, in either layer, including when both runs cover the whole ring. The induction uses only these actions in product order.
- In ⟨1⟩7, `near` puts the second old place in the active run. The creation rule makes every amplitude outside that run zero, so the sum of squared moduli over the subtype of run places equals the global sum `1`. This gives the normalization required by `action` and permits extending its output sum to all places. The extension of a function on `S` by one new coordinate is bijective, and each extension gains exactly the one indicated amplitude factor. At the final step all indices are in `S`, so the partial word agrees with the declared placed word.
- For `N = 1`, the two old labels and their places coincide. The relation is tested at `(q₀,q₀)`, and both creation inputs allow the same old label in both roles. The target label remains distinct. The interface requires `N > 0` and a supplied `j₀`, so `N = 0` and an empty `J` are excluded. For `g = 0` and positive `N` the equation has no input placement, and existence of the layers still follows from the construction. Empty lists are permitted by the output, including in that vacuous case.
