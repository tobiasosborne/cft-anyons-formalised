# Review 1 of local-gate-approximation

Reviewer: GPT-6.2 Sol. Prover: unspecified in the module interface. Date: 2026-12-21.

Verdict: ACCEPT

## Findings

1. **minor**, interface notes for ⟨1⟩1–⟨1⟩4. Qualify the assertion that the support witness $f$ defines a unitary local operator by requiring an outside word. For $m=1$, $eta'=\varnothing$ and size $0$, the ambient space is zero and $f=0$ is a valid witness. The local word space is $\mathbb C$, on which that matrix is zero. The proof already gives the identity construction for the empty alphabet in ⟨1⟩1.

## Checked

- Compared the output with `IsBinSupportedOn`, `BinGate`, `cyclicArc`, the interface audit and L40 §2 at `a19ec78`. Both numerical run fields are preserved. Strong convergence here concerns the extension by identity on the complement of the full-ring chart. The target and the extended operators are unitary, so strong convergence of adjoints, as used in the upstream account of finite gates, also follows from $\|(U_j^*-g^*)\psi\|=\|(g-U_j)g^*\psi\|$.
- In ⟨1⟩1–⟨1⟩4, splitting a word gives disjoint orthogonal blocks by outside word. For a fixed outside word $v$, the map $J_v$ extends isometrically by completeness. The local operator can be constructed as $J_v^*gJ_v$. Its boundedness and square-summable columns come from the ambient operator. The vanishing of coefficients between different outside words for both $g$ and $g^*$ means the block reduces $g$. Their restrictions are inverse, making the local operator unitary. Its matrix is the same in every block by support. With a nonempty alphabet a constant outside word exists. For size $0$ this gives a scalar phase, and for size at least $m$ the outside word is uniquely empty.
- In ⟨1⟩5–⟨1⟩9, the projection ranges are finite and nested. Each local basis vector is eventually fixed, and contractivity extends this to strong exhaustion. This meets all the projection hypotheses of `strong-gate-approximation.approx`. Commutation with the projection gives a reducing subspace for the approximating unitary, which transports along the local chart. Repeating the transported matrix in each outside block gives the unitary spin gate and its support witness. For $d_j=0$ the full spin space is zero, even when the local run is empty and its local space is one-dimensional.
- In ⟨1⟩10–QED, the extension is a direct sum of unitaries and has norm at most one. For each fixed ambient word, every letter belongs to the exhaustion past a common finite index. There the error on its basis vector is precisely the local error by the isometry $J_v$. The uniform bound and density extend convergence to every vector. As a check on the role of the tail, for $\beta'=\mathbb N$, $G_j=\{0,\ldots,2j-1\}$ and a gate swapping adjacent letter pairs on a single bin, restricting the swap to the kept letters gives eventual agreement on each word, although an omitted pair always gives a vector with error of norm two.
- The module passed the database reference check and typeset with the shared preamble.
