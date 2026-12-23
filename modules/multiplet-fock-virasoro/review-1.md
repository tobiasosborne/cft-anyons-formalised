# Review 1 of multiplet-fock-virasoro
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, outside the Lamport proof, `lean/CftAnyons/Results/Fermion/MultipletFockVirasoro.lean`, header and docstring of
   `virasoro_sum_zero_eq_smul_iff`: "The sum of the operators `L 0` is the generator of the [second quantised] rotations". The theorem
   says less: for every E the eigenvectors of L_0 in D are the common eigenvectors of the W_θ. L_0 is defined on D only, and the
   generator is its closure. The accepted `FockVirasoro.lean` has the same words. Suggested: "The eigenvectors of `∑ i, L 0` are the
   common eigenvectors of the rotations."

No blocker, major or minor.

## Checked
- **Statement against Lean.** The four types in the interface agree with the theorems in the Lean file: the conclusions and the
  hypotheses are textually equal, and only the `variable` binders stand elsewhere. They say what the TeX statement says. `⨅ i` is the
  intersection D, and it is F for empty ι. The families ψ of the last three outputs are fixed by `hψc`, as ⟨1⟩4 says. In
  **derivative** the vector `e (n - 1, i)` at n = 0 has the factor 0. The theorems in Lean had `sorry` when I read them; I judged the
  statements only.
- **Small cases.** ι empty: h = 0, F = ℂΩ, D = F, all L_n = 0, central element 0, and L_0v = v/2 only for v = 0; all four outputs
  hold. One fermion: the outputs become those of `fock-virasoro` and `fock-generators`, with the same constants. Two fermions: the
  eigenspace for 1/2 has dimension 2.
- **Computation** in exact arithmetic on finite vectors of the Fock space, without truncation, for 0, 1, 2 and 3 fermions, random
  vectors and indices from −4 to 4: the Virasoro relations with N/2, the adjoint relation, ⟨1⟩1, ⟨1⟩7 and its step ⟨2⟩2, L_nΩ = 0 for
  −1 ≤ n ≤ 5 and L_{−2}Ω ≠ 0 for N ≥ 1, L_0 on words, the parity of the energies. The dimensions for the energies 0, 1/2, 1 are 1, N,
  N(N−1)/2.
- **New steps.** ⟨1⟩1: the real parts of all four inner products vanish, since ⟨f, g⟩ = 0 as a complex number. ⟨1⟩3: the bound N for
  ψ^{i'} on v serves for ψ^i_kv. ⟨1⟩5: membership in D depends only on the finiteness of S(v), by the finiteness of ι, and finiteness
  is invariant under the bijection σ, so D is the space of the renamed basis and both outputs of `fock-modes` apply. The empty case is
  separate and right. ⟨1⟩7: the finite index set K serves for v and for ψ^{i'}_kv, and the two signs cancel. ⟨1⟩15 to ⟨1⟩18: the
  lists with N(l) = 1 are the ((0,i)), their words are orthonormal, and the projection argument is complete.
- **Other steps.** ⟨1⟩11 to ⟨1⟩14 for arbitrary complex E, also not real; ⟨1⟩13 uses k + 1/2 > |E|. ⟨1⟩19 and ⟨1⟩20: the parity of n
  decides, and v ≠ 0 is used where needed. ⟨1⟩21: the commutators at k = −n−1 have the factors n + 1/2, n, n + 1, the product rule is
  in the operator norm, and W_0 is the identity on words.
- **Inputs.** Every cited output and definition is declared and none is superfluous. The hypotheses of `fermion-virasoro.mode`,
  `.vacuum`, `.sum`, `.adjoint`, `fock-modes.*` and `fock-representation-rules.*` are met, with ε = 1 throughout.
- No sentence of the module claims a central charge of a net or speaks of implementers of diffeomorphisms.
