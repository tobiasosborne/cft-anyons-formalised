# Review 1 of fock-modes

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings

1. **nit**, step ⟨1⟩13. The letter w denotes the vector a(e_N)v, while w(l) denotes the words since ⟨1⟩8. Another letter for the
   vector avoids the clash.
2. **nit**, steps ⟨1⟩3 and ⟨1⟩6. l is an integer in ⟨1⟩6 and a list from ⟨1⟩8 on. Harmless.

## Checked

- Statement. True for an orthonormal sequence (modes) and a Hilbert basis (span, dense). Repeated letters give the zero vector, and the
  empty list gives Ω. Completeness of h is not used beyond the density of the span of the e_n.
- ⟨1⟩2. Re⟨f, ig⟩ = −s, Re⟨if, g⟩ = s and Re⟨if, ig⟩ = r for ⟨f, g⟩ = r + is, linear in the second slot. All three anticommutators were
  recomputed. The second is the adjoint of the first.
- ⟨1⟩3, ⟨1⟩4. All sign cases of j, k, including n = m, and the index −k−1 of the adjoint.
- ⟨1⟩6. For k ≥ max(N, −l) one has k + l + 1 ≥ 1, so the anticommutator is zero.
- ⟨1⟩10, ⟨1⟩11. W' is invariant under every a(f) and a*(f), so under the algebra of the field, and cyclicity applies. The set G is
  closed and complex linear, because a*(f)x is complex linear and continuous in f. No circularity: ⟨1⟩12 uses only ⟨1⟩1 and ⟨1⟩11.
- ⟨1⟩12, ⟨1⟩13. The induction is over N with v arbitrary. Both u and w are killed by a(e_n) for n = N and for n ≥ N + 1, so the
  induction hypothesis applies to both. Also a*(e_N) maps W to W.
- ⟨1⟩14. A bound N in ℤ is replaced by max(N, 0).
- Exact computation on finite combinations of occupation vectors: the relations of ⟨1⟩3 for −5 ≤ j, k ≤ 4 on five words, and
  the decomposition of ⟨1⟩13 with the claims on u and w for N ≤ 3 on random vectors. No failure.
- The Lean types of the three outputs in module.toml agree with the statements and with the declarations on `t3/fermion-virasoro`.
  The second clause of `modes` ties ψ to the bounded modes. The product of the list has the order of the text. All declared inputs are used.
- Not checked: no Lean was compiled.
