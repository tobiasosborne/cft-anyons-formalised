# Review 1 of pair-gate-layers

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.6 (high). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

None.

## Checked

- The Lean output matches the written statement and the circuit design. `List.Pairwise` compares entries at different positions, and its four inequalities are precisely disjointness of their two slot sets. The gate lists are chosen before the placement and vector. The displayed product applies layer 0 first and layer 1 second. Both the ordered slots of `placePair` and the ordered place arguments of `U` put `s i` first. For example, on eight bins, a left label at bin 7 selects the run starting at 6 and can act with a right label at bin 1. Reversing the bin arguments would select the window from 0, which excludes bin 7.
- In ⟨1⟩2–⟨1⟩6, dividing the representative of `j - 2r` by four determines the unique run of layer `r` containing bin `j`, including wrapped runs. Dividing the representative of `j` by two determines the unique start for which `j` is in the first two bins. For `m = 4` both runs cover the ring and their first two bins partition it. The mask construction gives unitary factors for every mask. Each nonidentity factor uses two slots visible in the mask, so the verified single-slot commutation input gives slot locality with respect to every absent slot. On a placement mask the test recovers both places with their offsets. This supplies all hypotheses of the window support, unitarity and action inputs, with `z = 1`.
- In ⟨1⟩7–⟨1⟩9, applying each gate to the result of the suffix leaves the state in the same fibre. The commutations in ⟨1⟩8 are between factors belonging to different list positions on the tensor power, using the four slot inequalities. They preserve the order of factors within each position. The unique start selected by the left bin then removes all but one candidate factor for each position. As a check on the restriction to fibres, take runs from 0 and 2 on eight bins and disjoint pairs `(0,1)` and `(2,3)`. Let the word show label 0 in bin 0, label 1 in bins 2 and 4 with equal letters, label 2 in bin 2 and label 3 in bin 4. With two basis letters, let the first pair flip the letter of label 1 and the second flip that of label 2. The run from 0 flips the copy of label 1 in bin 2, so the run from 2 sees unequal letters for label 1 and acts by `z = 1`. In the opposite order the run from 2 flips label 2 while the repeated letters still agree. The two gate products can therefore differ on a word outside the fibres.
- An empty pair list gives the identity on the fibres. For `N = 0`, the pair list must be empty and the empty placement remains available even when `g = 0`. For `N > 0` and `g = 0` there is no placement. In ⟨1⟩1, an empty `J` forces `H` to be zero. The positive tensor powers then vanish by density of product vectors, and the zeroth tensor power is covered by the empty list case. Thus the empty-`J` branch needs no default basis letter.
