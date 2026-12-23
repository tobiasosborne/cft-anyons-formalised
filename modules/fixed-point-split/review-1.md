# Review 1 of fixed-point-split
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, step <1>6: the definition of a type I factor is \dref{type-i-factor}, not \dref{split-property}. It is not among the declared inputs. Add it there, with \dref{hilbert-tensor} and \dref{operator-tensor}, which the proof uses for
   S₁ ⊗ S₂ and T₁ ⊗ 1, and \dref{compactly-inside}.
2. **nit**, step <1>6: "commutes with all 1 ⊗ d if and only if it is c ⊗ 1" is the commutant of 1 ⊗ B(K). It has no citation. If the library has it (the module `tensor-commutation` or a declaration behind `type-i-factor`),
   the Lean prover should cite it rather than prove it again.
## Checked
**Statement.** True as written, and the Lean type says the same. H and K in one universe is a restriction of the Lean type only, and it is recorded in the notes. Strong additivity and Haag duality of A are used only to get the spatial split and
duality of B. A reader finds both in the words.

**Arcs.** The closures of J and of I^c are disjoint: I is open and misses I^c. The arc I₃ from the end point of I to that of J is proper and misses both. The absorb arcs are I₁^c, I₂^c and I₃, and A(I_i) commutes with the algebra of its
absorb arc by locality in each case, so A(I_i) ∩ G′ lies in the commutant that `charged-isometries.absorb` asks for.

**Both arcs at once, with adjoints.**
- V = (S₁ ⊗ S₂)W₀j is one isometry for both arcs. For T₁: W₀a₁ = (a₁ ⊗ 1)W₀, then S₁a₁ = T₁S₁ in the first leg, and S₂ is untouched. For T₂ the same in the second leg. So VT₁ = (T₁ ⊗ 1)V and VT₂ = (1 ⊗ T₂)V hold for the same V.
- W = S₃W₀*(j ⊗ j) is one isometry for both. (j ⊗ j)(T₁ ⊗ 1) = (a₁ ⊗ 1)(j ⊗ j), then W₀*(a₁ ⊗ 1) = a₁W₀*, then S₃a₁ = T₁S₃. The single S₃ works for a₁ and a₂ because I₃ misses both arcs.
- S₁ and S₂ alone would not do for W, and S₃ alone would not give a map into K ⊗ K, so the choice of three isometries is needed.
- Adjoints. B(I_i) is a von Neumann algebra, so T_i* ∈ B(I_i), and the relations above, proved for all members, hold for T_i*. With (T₁ ⊗ 1)* = T₁* ⊗ 1 these are the two adjoint relations of the Cantor–Bernstein lemma.
- One R for all. `intertwiner-bernstein.main` gives R before the pair (a, b), so the same R serves all T₁ ∈ B(I₁) and all T₂ ∈ B(I₂). The proof needs exactly this.

**The factor lies in B(I).** F = R*(B(K) ⊗ 1)R commutes with R*(1 ⊗ T₂)R = T₂ for T₂ ∈ B(I^c). So F ⊆ B(I^c)′ = B(I^cc) = B(I) by Haag duality of B. This is the only place where duality of B enters, and `fixed-point-net-exists.haag`
gets its hypotheses: G finite, a symmetry group, B the fixed point net, A Haag dual. B(J) ⊆ F because T₁ = R*(T₁ ⊗ 1)R.

**Other inputs.** `spatial-split-from-split-property.main` gets separable H, rotation covariance, strong additivity, duality and split. `charged-isometries.absorb` gets separable H, finite G, split and the range of j.
Cases: dim H = 1 gives K = H and F = ℂ. G = {1} allows S_i = id, and then V = W₀ = W*. K ≠ 0 always, since the vacuum of A lies in the range of j.

**Open inputs.** `charged-isometries.absorb` is taken as given and looks true: jS = |G|^{-1/2} Σ_u uψ with ψ from `exists` is an isometry onto invariant vectors and commutes with b.
