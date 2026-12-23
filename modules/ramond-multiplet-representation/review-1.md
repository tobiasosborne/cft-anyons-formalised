# Review 1 of ramond-multiplet-representation
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 7bc2b443.
Verdict: ACCEPT
## Findings
1. **nit**, statement: `[Nonempty ι]` is not used, as the remark says. For empty ι the frame condition (c) forces h₂ = 0, and V = 1 has weight 0. Drop it, or keep it knowingly.

No blocker, major or minor.

## Checked
**Statement.** The text in `module.toml` and the statement environment are the same words, and the Lean type says the same. I read the type, I did not elaborate it. (b) is for real mean values only, as it must be, because a frame says nothing on the others.

- n = 1 with B the identity: V is the representation of one fermion with the auxiliary mode iδ₀, weight 1/16, two vectors of lowest weight.
- n = 2: h₂ has one zero mode, the lowest weight 1/8 has multiplicity 2, one vector in each part.
- Dimension count for n = 1 to 5 up to energy 6, computed: the Fock space of the n copies (n zero modes) has 2^⌊n/2⌋ times the dimensions of that of h₂ (⌈n/2⌉ zero modes). This agrees with W = 1 ⊗ V.

**Proof**, every step re-derived.

- ⟨1⟩1: Re⟨iδ₀, u⟩ = Im u₀ with the product antilinear in the first entry, so r keeps the imaginary parts of the mean values.
- ⟨1⟩3: the commutant of a(w) ⊗ 1, by slices. It needs a(w) self-adjoint and the irreducibility only. For m = 0 it says that every operator is 1 ⊗ X, since E has dimension one.
- ⟨1⟩6: L ⊆ M and v_i ∈ M use that K₀ is a complex space. M is in the real span of L and the v_i, so it has finite dimension.
- ⟨1⟩7 to ⟨1⟩9: with ℂᵐ in the first factor its fields are a(w) ⊗ 1 without a parity, so W commutes with exactly the operators of ⟨1⟩3. This is where the order of the factors matters.
- ⟨1⟩11: Q⊗Y = 0 gives Y = 0 on Φ ⊗ ξ, as QΦ = Φ.
- ⟨1⟩12: (b), and the field of l ∈ L commutes with V. The second claim is needed in ⟨1⟩15 for odd n.
- ⟨1⟩13: Z is a multiple of P_K. The multiple is not needed.
- ⟨1⟩14 and ⟨1⟩15: B is complex linear on K₀ only. The mean values are treated separately, and D_x is the identity on M.
- ⟨1⟩16: `phase` for W(ρ_x) and two bases of E ⊗ F₂, not for V directly. All energies are at least 0 and 0 occurs in both. This fixes the weight at Ω₂ although U does not map Ω_K to Φ ⊗ Ω₂.
- ⟨1⟩17: ∑_ν q_ν = p + n∑e^{−tk}, and the finite products are at most e^σ.

**Inputs.** The thirteen declared types are those of the modules. Condition (b) of `ramond-frame-rules.extension` is the one of `shale-stinespring.exists`, for the basis δ_{k,i}. Its part (c) is used with v ∈ L, and that is its hypothesis. I took its statement as given. `mathlib-orthogonal-decomposition` is blessed and is used for complete subspaces, over ℝ in ⟨1⟩6 and over ℂ in ⟨1⟩14.
