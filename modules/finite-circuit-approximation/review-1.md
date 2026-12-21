# Review 1 of finite-circuit-approximation

Reviewer: GPT-6.2 Sol. Prover: unspecified in the module interface. Date: 2026-12-21.

Verdict: ACCEPT

## Findings

None.

## Checked

- Compared the eventual output type with `BinCircuit`, `BinCircuit.op`, the interface audit, and L40 §2 equation (3) and its review at `a19ec78`. The type requires the same depth and width bounds. The constructed witness also preserves the ordered list of runs in every layer. The two charts give precisely the comparison of operators on the old finite input in equation (3).
- In ⟨1⟩1–⟨1⟩2, the gate input applies to each occurrence with the same child alphabet and charts. The start and size fields determine the run as a finset, so each ordered pair in a replacement layer has the original `Disjoint` proof after rewriting. This applies to repeated empty runs and to a full run, which can share a layer only with empty runs. The layer count and width proofs are preserved.
- In ⟨1⟩3–⟨1⟩4, composition within a layer follows `List.prod` of the gate operators in their list order, and reversal of the list of layer products applies the first layer first. For example, on a two-bin binary space the layer that flips the first bit followed by the layer that multiplies by $(-1)^{w_0}$ sends $\lvert 00\rangle$ to $-\lvert 10\rangle$, as does the reversed product of layer operators. For fixed $j$, the extension fixes the chart complement, sends the identity to the identity and respects multiplication by $(e'_j)^*e'_j=1$ and vanishing cross terms. Thus the ordered product is the extension of the spin product and intertwines the chart. The multiplication lemma takes a uniform bound only on the left factor, which is at most one by unitarity, so induction gives strong convergence. An empty layer or an empty list contributes the identity.
- In ⟨1⟩5–QED, `uniform-subspace-cutoff.uniform` applies with $F=V.\mathrm{pairOp}\,e$, whose range is finite dimensional because the spin input is finite dimensional. The pair approximation supplies both fields, with the same child indexing and complex conjugation as `BinCircuit`, and an error bounded by half the positive tolerance. Both conditions are eventual in the same cutoff index. Expanding the intertwining identity gives the displayed difference of circuit operators and the sum of the two bounds. For zero input the comparison is zero and the empty parent columns are valid. A zero spin output has identity ambient extensions, and the pair bound is used only at indices where the parent witnesses exist.
- The module passed the database reference check and typeset with the shared preamble.
