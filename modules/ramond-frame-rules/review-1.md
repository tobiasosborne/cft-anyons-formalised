# Review 1 of ramond-frame-rules
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 31e15f8b.
Verdict: ACCEPT
## Findings
1. **nit**, statement of `independent`: `[Nonempty ι]` is not used, as the remark says. For empty ι both spaces h and h' are zero and the argument is the same. Drop it from the text and the type, or keep it knowingly. Nothing depends on it.
2. **nit**, `notes` of `module.toml`: they use the operator `c₂(e)P`, the proof uses `A = Pc(e)`. The two differ by a sign only. Write `Pc(e)`.

No blocker, major or minor.
## Checked
**Statements.** For all five outputs the text in `module.toml` and the statement environment are the same words, and the Lean type says the same. I read the types, I did not elaborate them.

- `missing`, read without a previous reader. True. B(Y) is closed and its real orthogonal complement Z is a real line for odd n, so h₂ = B(Y) + ℝd. The type has both halves, the norm of d and the real scalar t. d is unique up to sign, and the statement does not claim more. n = 1 with B the identity: d = ±iδ₀. The empty set is excluded, because 0 is even.
- `extension`, read without a previous reader. True. The complement of Y is the real span of the iδ₀,ᵢ, of dimension n. The complement of {(0, By)} is ℂᵐ ⊕ Z, of dimension 2m + (n mod 2) = n. So R exists, and R⁻¹ takes the second complement to the first, which is (c). In (c) the type gives a real t for every i, which is the family (tᵢ) of the text. n = 1: m = 0, and R is B on Y with iδ₀ sent to ±d. Empty ι: (c) of the definition forces h₂ = 0, since v and iv are dependent only for v = 0, and all claims hold for zero spaces. In (b) the index type is in `Type`, which loses nothing, because the space is separable.
- `exists`, `parity` and `independent` agree with their types too. The sign in `independent` is needed for even n: for n = 2 and the frames y₁ + iy₂ and y₂ + iy₁ I computed the intertwiner on ℂ². It is unique up to a scalar and satisfies UP = −P'U.

**Proof**, every step re-derived.

- ⟨1⟩2: D_A(zx) = z̄ D_A x, D_A vanishes on K, and the bound r Σⱼ‖D_A fⱼ‖² is right for every Hilbert basis.
- ⟨1⟩3: the wₗ are real orthonormal, 2j ≤ l < n puts every vⱼ in κ, and the only coefficient left free is the imaginary one at vⱼ for n = 2j + 1. The dependence in (c) of the definition also holds for s = t = 0.
- ⟨1⟩5 and ⟨1⟩6: the parity argument. dim Z ≤ 1 from (c), dim h₀ = n + dim Z, and it is even because h₀ is a complex space. It holds for n = 0.
- ⟨1⟩9: both dimension counts, and (b) with K = Y₀, whose complement is spanned by the δ₀,ᵢ.
- ⟨1⟩10 to ⟨1⟩13: V is complex linear on B(Y₀). P is the parity of `exists_parity` by irreducibility and the vacuum. Q = zP' with z² = 1.
- ⟨1⟩15 and ⟨1⟩16: all signs. For n = 1 I checked numerically on ℂ² that A = Pc(i) commutes with c(1) and anticommutes with P.

**Inputs.** The types of the five module inputs are those of the modules, all of them verified. Their hypotheses are met: F and F' are complete, V is onto, the Hilbert basis in `shale-stinespring.exists` is arbitrary. `adj c(f) = c(f)`, `c(f)² = ‖f‖²` and ‖Ω‖ = 1 are in the definition of a Fock representation. Every symbol of the proof is introduced in it or is a macro of the database.
