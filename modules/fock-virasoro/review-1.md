# Review 1 of fock-virasoro

Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings

1. **nit**, preamble of the proof. a(f) and a*(f) are defined again, although the database has them as `field-annihilation` and
   `field-creation`. Cite \dref{field-annihilation} and \dref{field-creation} and declare both as inputs. The formulas agree.
2. **nit**, interface. `fermion-modes` is a declared input that the Lamport proof never cites. ⟨1⟩1 is the place for it.
3. **nit**, remark. "Orthogonal to all words": the term "word" is not introduced in this file, say "to all w(l)". The sentence on
   `fock-representation-rules.unitary` calls it an input, but the interface does not declare it. Drop the sentence.
4. **nit**, `notes` in `module.toml`. The sketch there (W_θ unitary, linear independence of eigenvectors, expansion of v) is not the
   argument of the proof, which uses neither. Update or shorten it.

## Checked

- Statement. True also for v = 0, for E not real, and for E not in ½ℕ: then both sides of `rotation` say v = 0. The case v = 0 is excluded
  in `energies` where it must be. W_θ is only assumed bounded, for each θ alone; the proof uses nothing more.
- ⟨1⟩1. The operators L_n depend only on the maps ψ_k on D, and these are fixed by their values in F. So the family that `main`
  provides and the given ones in the other two outputs agree. With ε = 1 the adjoint index −k−ε is −k−1.
- ⟨1⟩2, ⟨1⟩11. The adjoint of a*(f), and a*(if) = i a*(f), with the inner product linear in the second slot. W_θ a*(f) = a*(r_θ f) W_θ
  needs r_θ(if) = i r_θ f, which holds.
- ⟨1⟩4. The sign and the constant of the commutator with m = 0 and k = −n−1. Repeated entries give the zero vector, and the claim holds.
- ⟨1⟩6 to ⟨1⟩10, the core. Testing against the total set w(l) replaces linear independence and any expansion. ⟨1⟩8 is applied to v in D
  only, and ⟨1⟩10 puts v into D before ⟨1⟩14 uses ⟨1⟩8, so there is no circle. In ⟨1⟩10, k + ½ + ½N(l) > |E| excludes equality with a
  complex E, and the bound holds for all integers k ≥ |E|, as the definition of D asks.
- ⟨1⟩12. The set of v is a closed subspace, and ⟨1⟩9 covers the pairs with N(l) ≠ N(l').
- ⟨1⟩13. The choice θ = 1/|z| also works for z not real.
- ⟨1⟩15 to ⟨1⟩18. (0) is the only list with N = 1, and both vectors have norm 1.
- ⟨1⟩19 to ⟨1⟩21. The parity of N(l) is that of the length. Pv = v and Pv = −v exclude each other for v ≠ 0, so both equivalences follow.
- Exact computation with rational numbers on the 57 occupation vectors with at most 4 of 6 modes, each L_n computed without truncation:
  the eigenvalues of L_0 and their parity, the Virasoro relations and the adjoint relation for |m|, |n| ≤ 3, L_nΩ = 0 for −1 ≤ n ≤ 3
  (and L_{−2}Ω ≠ 0, so the bound −1 is sharp), and the two lowest eigenvalues. No failure.
- Lean types. The three outputs in `module.toml` say what the statements say, and agree with the declarations in
  `Results/Fermion/FockVirasoro.lean` on `t3/fermion-virasoro`. The clause on ψ ties the modes to `fieldMode c e`, Ω ∈ D is stated, and the
  supremum of the eigenspaces is the span of the eigenvectors. The definitions used there agree with the database.
- The cited outputs of `fermion-virasoro` and `fock-modes` were taken as stated. Their hypotheses are met at every use.
- Not checked: no Lean was compiled.
