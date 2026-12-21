# Review 1 of alphabet-chart

Reviewer: GPT-6.2 Sol. Prover: unspecified in the module interface. Date: 2026-12-21.

Verdict: ACCEPT

## Findings

None.

## Checked

- Compared all four output types with `BinWords.lean`, the interface audit, and L40 §§1 and 3 and their review at `a19ec78`. The finite sub-alphabet gives the same one-bin subspace at every site. The support rule applies to the operator on the spin space obtained by chart compression.
- In ⟨1⟩1–⟨1⟩2, the injection of words maps the finite spin basis to an orthonormal family. The range is closed and consists of the span of exactly those basis words with all letters in the image. The adjoint kills the orthogonal complement and inverts the chart on its range. These arguments use a finite family even for an infinite ambient alphabet.
- In ⟨1⟩3–⟨1⟩4, precomposing by subtraction of one implements the right shift, and addition of one inverts the permutation. Composing with the letter injection commutes with precomposition, which gives the intertwining identity for any bounded maps with the stated basis values. On one bin the shift is the identity.
- In ⟨1⟩5 and QED, moving the adjoint to the first slot gives the matrix coefficient at the two image words. Injectivity gives the converse implication for agreement off the run, so restricting the support witness to the image alphabet gives the required function. For empty support the witness is one scalar, and for full support the outside agreement is automatic. When $d=0$ the chart domain has the empty basis and the alphabet projection is zero. When the ambient alphabet is empty, the injection forces $d=0$ too.
- The module passed the database reference check and typeset with the shared preamble.
