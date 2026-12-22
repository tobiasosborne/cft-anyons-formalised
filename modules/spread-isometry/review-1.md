# Review 1 of spread-isometry

**ACCEPT WITH MINORS**

Independent review by GPT-6.2 Sol of the Claude Opus 5.6 draft at `8335086`, 2026-12-22.

## Findings

1. **Minor, `columns`, ⟨2⟩2 under ⟨1⟩5.** The decomposition cited from ⟨1⟩2 is stated for a coarse place under the ring hypotheses. The column theorem has only the offset and no ring parameters. Apply ⟨1⟩1 directly with `k = 2` and `h = g'`: the input offset gives `g > 0`, so `g' > 0`, and `Mo + r < 2g'`. This yields exactly the same `s, o'`.
2. **Minor, `matrix` and `action`, spread-operator definition, draft Lean form at lines 214–215.** The displayed signature omits the ambient `[Fintype ι']` that `spreadMatrix` needs and that both outputs already supply. Show it as a binder or ambient instance in the signature.
3. **Minor, interface notes at line 12.** “Any labels with a finite set of new labels” allows infinite old labels, whereas the interface requires `ι'` itself to be finite. Use “any alphabet and any injection into a finite target label set.”

## Checked

- I compared all six output types, the statements in words, and both proofs with the declared definitions. This is a local design lemma with no upstream register row. The design proposal uses the same fine-place index and product over labels.
- In ⟨1⟩1–⟨1⟩4, flattening a place, adjoining the child number, and unflattening give the required bijection and identify the new bin. The real point identity follows from `mg' = Mng`; the Lean point expression elaborates as real division, and `ZMod.toAddCircle_apply` uses the chosen representative. In `bins` and `point` the argument `c : Fin M` already forces `M > 0`, so the Lean types cover the same cases as the Lamport statement.
- In ⟨1⟩5–⟨1⟩7, an output pair in the support recovers the input option, including the basis letter. Each nonempty input option has exactly `M` distinct outputs of squared modulus `1/M`. Extension along the injection preserves the old entries and supplies `none` elsewhere. The two products of supports and the finite distributive law give the claimed `HasSum`. This reasoning applies to arbitrary infinite or uncountable `J`, because each column uses only the letters of its input.
- In ⟨1⟩8–⟨1⟩9, `(p,s) ↦ 2p+s` has inverse given by quotient and remainder by two on the fine residue representative. A change of parent representative by `kn` alters the child index by `km`. The resulting word bijection permits the finite product of Gram sums. The vectors built from those coefficients are orthonormal, so extension from the dense basis span into the complete target gives the bundled linear isometry used by the typed `matrix` output. The matrix entries determine it uniquely.
- The two field signatures agree with `BinCircuit`. Take `pair p = spreadMatrix M f` for every `p` and use the classical equality decision in `hasSum_pair`. For `pairOp`, use the continuous linear map of the spread isometry, which has the identical application and matrix coefficients in `inner_pairOp`.
- In ⟨1⟩10, the support condition is checked separately for each pair of parent bin and target label. It places each old label exactly once with its original basis letter, and each new label is absent. The `Function.extend` and `partialWord` in the typed statement express those same choices. The map `i ↦ (j_i, f(i))` is injective even when coarse places coincide. There are exactly as many factors of `M^{-1/2}` as there are old labels. Distinct choice functions give distinct words because the location of each old label recovers its child choice.

## Small cases

I checked 108 grids with `1 ≤ n ≤ 4`, `0 ≤ g ≤ 5`, `1 ≤ M ≤ 6` and integral `g'` by script. Each satisfied the place bijection, the bin assignment and the point identity in exact rational arithmetic. The enumeration included `n = 1, m = 2`, `M = 1` with even `g`, and odd `M` with even `g`. For example, with `n = 1, g = 2, M = 3`, offset 0 goes to all three offsets in bin 0 and offset 1 goes to all three offsets in bin 1.

I enumerated 62 small columns and checked disjoint supports, unit squared norm and equality of the matrix and direct-placement supports for one parent. This included empty source and target label sets, empty source with a nonempty target, and two labels at the same coarse place. A separate two-parent collision check with `M = 3` gave nine distinct words of coefficient `1/3`, including words placing both labels at the same fine place. With `g = 0` and `M > 0`, both place sets are empty, each word space has just its all-absent basis word, and a total input placement requires an empty source label set. With an empty source label set there is one choice function, and the all-absent word maps to the all-absent word.

Lean checks were limited to isolated expression elaboration and existing API signatures. The six draft declarations and their proofs remain to be checked by Lean. The later gates and full refinement circuit were outside the review scope.
