# Review 1 of cut-circuit

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.6 (high). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

1. **minor**, steps ⟨1⟩3–⟨1⟩4, also the prose. State the R1 and R2 controls explicitly at the calls to the layer constructions. The left label in bin `j` selects the unique start `2⌊j/2⌋`, and the selected creation gate also tests `near` on the two old places. These controls are supplied by the accepted constructions in `pair-gate-layers` ⟨1⟩2 and ⟨1⟩9 and `creation-layers` ⟨1⟩2 and ⟨1⟩6–⟨1⟩8. The concrete distance test is the relation supplied by `cut-refinement` ⟨1⟩2.
2. **nit**, product convention before ⟨1⟩1. Use list order for products over gate lists and increasing label order for products over sets of labels. The gate lists have no comparison on their entries.

## Checked

- The Lean output matches the fibre identity and provides the data used in `cut-refinement` ⟨1⟩5. The extra proof argument `hi` follows from positive even `N` and supplies the slot inequality to `placePair`. The hypotheses permit arbitrary dependence of the unitaries on both fine places, as required for the moving coordinates. The circuit is selected before the placement, and near is required on every adjacent child pair for every choice of children. When `g = 0` the existence construction remains available and the placement condition is vacuous.
- The spread matrix and operator give the columns and product matrix required by `BinCircuit`. Spreading a basis word puts each old slot at its child place with coefficient `(√M)⁻¹`, while the creation layers attach the new slots with basis vector `b j₀` and the product of the amplitudes. Both sums are finite even for an infinite basis index set. The basis calculation therefore extends to every slot vector by continuity.
- With even `N`, cyclic predecessor reverses parity, including at zero. Each move pass has disjoint slot pairs. For `N = 2` the ordered pairs in the enlarged tensor power are `(2,0)` in the even pass and `(0,2)` in the odd pass. They occur in separate passes and keep their different orderings. Both directions of near are hypotheses in this case. On a four-bin ring the two windows have the same support as sets, and their first halves still select exactly one of the two starts.
- `BinCircuit.op` reverses the list of layer products before composing with the spread operator. This gives spreading, creation, even moves, odd moves, then insertion in order of application. Within each layer the proof uses the list product in the layer lemma. It uses no commutation across passes. On each placed fibre, `extendSlots_placePair` puts the moves in the even slots, and `extendSlots_fillSlots` gives the operator identity with the moves acting before filling in the slot formula delivered to the consumer.
- The near hypothesis puts the second old place in the ordered pair window for each move, with the pair indexed by `i-1,i`. Every summand of nonzero coefficient puts each new place in the window of its associated old place by the support condition on the creation rule. Hence the last two layers deliver every insertion factor in those terms. Zero coefficients make the formula independent of the window test in their terms.
- I ran the eleven module 3 cases in `test_circuit.py` for `N = 2,4`. The largest vector discrepancy was `5.7e-16`. The four negative controls that remove R1 or reverse the move passes had discrepancies from `1.40` to `1.62`.
