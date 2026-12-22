ACCEPT WITH MINORS

Reviewer: GPT-6.2 Sol (high)

- **Minor, statement and ⟨1⟩12.** The five window prose outputs in `module.toml` omit the parameter `j₀ : J`, which is explicit in the Lamport statement. Specify it in each and use the same `j₀` on both sides of `adjoint`. Independence on the placed fibres does not make the construction available for empty J.
- **Minor, statement, ⟨1⟩3 and cut-code entries.** The types of `orthogonal`, `shift` and the placement and mask definitions allow `ZMod 0 = ℤ`, while the repository's ring-sites notation presupposes a positive size. State the integer-indexed case explicitly. Limit the mask finiteness note to finite A (in particular n ≥ 1), as used at ⟨1⟩4. With A = ℤ and N = g = 1 there are infinitely many masks.
- **Minor, module notes and ⟨1⟩6–⟨1⟩10.** The notes promise a product result that the proof does not state. Drop the promise or give the product law under slot locality of the right-hand family. In the example at ⟨1⟩10, the window of the swap is zero and the window of its square is the identity.
- **Minor, downstream §3.3 BinCircuit, applied to ⟨1⟩12.** Reorder the controlled gates on placed fibres, as in the circuit design. For overlapping windows A and B, put two copies of a label in B, one in the overlap, with different letters. An A gate can flip the overlap letter to make the copies agree. A B gate on a disjoint pair that ignores this label in its mask test then acts only in the order with A first.

**Independent checks**

- At ⟨1⟩4–⟨1⟩6 I recovered the mask by erasing letters, and recovered the displayed letters from the word. Repeated occurrences with the same letter lie in one block. Conflicting letters give a word outside all blocks. The completed entry fixes each block column, including every coefficient outside its block, and fixes each remaining column to `z δ_u`. The finite sum of compressed blocks and the scalar on their orthogonal complement gives existence and uniqueness.
- At ⟨1⟩9–⟨1⟩12 the rank-one slot maps replace the frozen letters and commute with the local operator. The frozen-slot projection commutes with the operator and its adjoint, so the compression of a unitary is unitary. Intertwining on each placed fibre uses locality for that mask alone and gives the same action for any choice of auxiliary letter.
- For n = 1 the shift is the identity. Empty A gives one scalar block, all bins give the full tensor power on the placed mask, and N = 0 gives the empty word and tensor power ℂ. For g = 0 and N > 0 there are no placements, but the window statements still apply. Empty J leaves the first two outputs, with H raised to a positive tensor power equal to the zero space. Infinite J affects the size of blocks but preserves mask finiteness for finite A.
- For R1 the first-parent condition belongs in the family's mask test. For R7 equality of placement masks enforces both which labels are present and where. With the representative independent of the observable, the action, norm, support and adjoint outputs cover the proposed lifts. The norm and adjoint arguments need no slot locality.

Lean elaboration and the geometric hypotheses for the circuit and lifts were outside this review.
