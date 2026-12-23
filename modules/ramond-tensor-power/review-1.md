# Review 1 of ramond-tensor-power
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 7bc2b443.
Verdict: ACCEPT
## Findings
1. **nit**, step ⟨1⟩1: the same argument is ⟨1⟩2 of ramond-multiplet-representation. In Lean prove it once here, as a lemma on r(ρ_x), and import it there.

No blocker, major or minor.

## Checked
**Statement.** The text in `module.toml` and the statement environment are the same words, and the Lean type says the same: y' is the family (r yᵢ), and |ι|/16 is a division of complex numbers. I read the type, I did not elaborate it. Nobody had read this statement independently before, so I tested it.

- ι empty: F = ℂΩ, V = 1, weight 0. (b) reads 0 = 0.
- One fermion: this is `ramond-mobius-representation.whole` plus the claim that the weight 1/16 is attained at Ω. The input gives a basis without saying what its first vector is, so the claim needs an argument, and ⟨1⟩3 has it.
- (b) is for all y, also with mean values that are not real. This is right, because r fixes iδ₀ and is real linear on all of ℓ²(ℕ), and the input has all y too.
- In (c) the condition fixes one operator P, by ⟨1⟩2.

**Proof**, every step re-derived.

- ⟨1⟩1: r is only real linear a priori. The special rotation by 1/(4n) turns δₙ into iδₙ, and n = 0 is covered by r(iδ₀) = iδ₀. The real span of all δₙ and iδₙ is dense.
- ⟨1⟩2: PP₀ commutes with the fields, both signs checked, and the number is fixed on Ω.
- ⟨1⟩3: the hypotheses of `phase` with s = 1/16. All energies are sums of natural numbers, and ∅ has energy 0 in both bases.
- ⟨1⟩5: the signs for P₁ ⊗ P' with both terms of the field. ⟨2⟩4 needs V₁P₁ = P₁V₁, which is part of ⟨1⟩3. ⟨2⟩3: strong continuity on elementary tensors, their span, and the closure by the bound 2‖ζ − ζ₁‖.
- The last step of ⟨1⟩5: q is compatible with r in each component, and UPU* is the parity of ĉ because q is onto.
- The induction is over all Fock representations of ι' at once, so the choice in ⟨2⟩1 is allowed.

**Inputs.** The nine declared types are those of the modules. Seven are verified, the two of fock-rotation-basis are reviewed with this one. `graded-tensor-fock.tensor` asks for P self-adjoint with P² = 1, which ⟨1⟩2 gives. The universes agree: ι and ℓ²(ℕ)^ι are in `Type`.
