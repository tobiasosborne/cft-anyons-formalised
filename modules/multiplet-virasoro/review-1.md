# Review 1 of multiplet-virasoro
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, statement: the letter r is used twice, for the operator with (rf)_i = sf_i and for the entry of the derivative matrix.
   And U(g_t) stands for U at the class of g_t ∈ SL(2,ℝ); the proof writes [g_t]. Both are clear from the context. If the interface is
   touched again, write "U([g_t])" or say it in words.

No blocker, major or minor.

## Checked
- **Statement against Lean.** The type in the interface is textually the theorem in the Lean file, and the TeX statement is the same
  in the interface and in `lamport.tex`. Lean asks the hypothesis on U for bounded r. In TeX r is bounded automatically, as a finite
  direct sum of the bounded s. So the hypotheses agree.
- **The hypothesis on U is satisfied by the net.** In Lean it is textually the last clause of
  `multiplet-completely-rational.net`, and in TeX it has the same content, for every finite nonempty ι (there `ι : Type`), and jω = Ω is a clause of the same output. The example at the end of the Lean file applies
  the theorem to this net.
- **It is consistent.** If s and s' are both admitted for one m, with operators W and W', then s⁻¹s' preserves every localised
  subspace and is complex linear, so it is a real scalar. The relation Wc(f) = c(rf)W forces r to be isometric, so the scalar is ±1. The
  second quantisation of −1 is the parity, which is the identity on j(H). So W and W' agree on j(H). With arbitrary r that move the
  subspaces of the multiplet it would be inconsistent for N ≥ 2: for m = 1 the reflection of one fermion changes the sign of
  a*(δ_{0,1})a*(δ_{0,2})Ω, which is even. The restriction to one s in every component is needed, and the notes say so.
- **ι empty.** The one-particle space is 0, F = H = ℂ, the hypothesis says U = 1, and all operators are 0. The statement holds.
  **One fermion**: it is `majorana-virasoro` with ℓ²(ℕ)^ι in place of ℓ²(ℕ), with the same constants.
- **One unitary in every component.** ⟨1⟩1 and ⟨1⟩2: û is unitary, ûκ_i = κ_iu, and with s = u, r = û, W = Γ(û) all conditions of the
  hypothesis hold. `fock-representation-rules.unitary` needs h complete, which ℓ²(ℕ)^ι is. The localisation property is (c) of
  `spinor-mobius.exists` and the third clause of `spinor-generators.main`. The proof does not use that the two homomorphisms agree.
- **Weight spaces.** ⟨1⟩3 to ⟨1⟩7: the sign and the factor of θ agree in `net-mobius-rotation`, `spinor-mobius.exists` (d),
  `rotation-weight-space` and `multiplet-fock-virasoro.rotation`. In ⟨1⟩7 the odd eigenvectors lie in the orthogonal complement of j(H),
  and the difference argument is complete.
- **Operators.** ⟨1⟩8 to ⟨1⟩10: each L^i_n is a finite sum of products of two modes without a constant, so K_n preserves D ∩ j(H) =
  j(D_H), and the restriction along j is unique and linear. ⟨1⟩11 to ⟨1⟩15 follow by injectivity and isometry of j. Continuous orbits
  and positive energy are part of `local-mobius-net`.
- **Derivative.** x = q − r, y = (q+r)/2 − ip, z = (q+r)/2 + ip match `spinor-generators.main`, also for n = 0. I checked by computer
  that (p,q,r) ↦ i(xL_0 + yL_1 + zL_{−1}) respects the brackets of sl(2,ℝ) and the Virasoro relations, that it is iL_0 for the
  rotations (q = 1/2, r = −1/2), and z is the conjugate of y, as the adjoint relation requires.
- **Inputs.** Every cited output and definition is declared. `multiplet-completely-rational.net` is cited only in the remark and used
  only in the example.
- **Claims.** Statement, proof, remark, prose, notes and the docstrings of the Lean file claim no central charge of the net and no
  generation of implementers by the L_n. They say that the L_n give the derivatives of the Möbius representation at the vectors of
  finite energy, and do not call the L_n its generators.
