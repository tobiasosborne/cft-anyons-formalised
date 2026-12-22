# Review 1 of ring-clock-family
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT
## Findings
No blocker and no major. Every step of the proof is true as written.

1. **minor**, statement of `heat`, Lamport text against the interface: the Lamport text quantifies over every category after N₀
   ("the following holds …, for every 𝒞, Y, m, …"). In the Lean type `C` is a parameter before `∃ N₀`, so there N₀ may depend on 𝒞.
   L42 has one fixed category, so the Lean type is enough, and it is the weaker of the two. *Repair:* delete "every 𝒞" from the list in
   the Lamport statement, since 𝒞 is fixed in its first line. The proof still shows that N₀ depends on ε only.
2. **minor**, type of `code`: it does not elaborate as it stands. `EuclideanSpace.single` on the payload families needs a
   `DecidableEq` instance that is not found. *Repair:* `open Classical in` before the theorem, as in `ClockWordMatrix.lean`. With it all
   four types elaborate. The meaning is unchanged.
3. **nit**, statement of `code` and step <1>4: in `∑_w ⟨e_w, H_w e_u⟩ b_w f` the index of H_w stands for "words" and is not the summation
   variable w. Rename the summation variable, for instance to w′.
4. **nit**, step <1>7: V is the intersection of the kernels here and the spin basis in the interface.
## Checked
**Statements against the source** (module 9 and question 2, clauses 3 and 4, of the audit; L42 §2 "Bound for L41"; L41 §§1-2).

- `code` and `lower` are the two halves of "Bound for L41": the same matrix at every z, and the invariant unused part at weight s⁵⁴.
  `member` is clause 3 and `heat` is clause 4 with the constant that the audit left open.
- `heat` gives what (4) of L42 needs. In a tower 𝒞 and Y are fixed, N_k → ∞, and L41 §1 supplies dⁿ ≤ N and ‖K‖ < N. One c₀ for all
  K_k gives ‖e^{-tS_k}‖ ≤ e^{t(c₀+ε)} for all k with N_k ≥ N₀. The finitely many earlier stages have e^{t‖S_k‖}, as the remark says.
  The uniform c₀ is a hypothesis on the tower, and the consumer has to supply it.
- N₀ does not depend on Y, m, n, R, d, b, K, S or t.
- The hypotheses are compatible, for both signs of c₀. For c₀ < 0 they need |c₀| ≤ ‖K‖ < N, which K = |c₀| meets for large N. Unit
  copies exist for large m if Y contains two copies of the unit.
- The types of `lower`, `member` and `heat` elaborate against the current library. Lamport text, prose and types agree apart from finding 1.

**The matrix (<1>1 to <1>5).**

- In `unit-code-ring.arc` the word at site i is the letter i − j of (u, r). So the first letter of the arc is at j and the second at
  j + 1 mod N, which matches `finRotate` in `clock-word-matrix`. In all gate matrices and in the cited outputs the first index is the input.
- Scalars: N times −s²⁰c/N is −s²⁰c, and the hopping matrix carries +N⁻². So both sides have N⁻² − 2(1 − Z⁻¹).
- N = 2: k = 2 and no other blocks. The bonds are (0,1) and (1,0), each replacement runs over all words, and both are counted.
- Seam: the arc operator is a conjugation by U^j, so a full turn cancels and only the letters on the arc change.

**The lower bound (<1>6, <1>7, <1>14 to <1>19).**

- `all-puncture-lower-bound.code`: the order of the indices in its quadratic form is that of ⟨v, H_w v⟩ with t_{uw} = ⟨e_w, H_w e_u⟩. Its P_j are
  literally `unusedAt`. Both invariances follow from commutation and self-adjointness. `ring-clock-local.bound` is on the same K^⊥.
- `sparse-word-limit.band`: N₀ comes from ε alone, before n, R, d and K. W depends on K and starts from the sparse code X. The third
  clause with x = y gives H_w ≥ K′ − ε on the range, with K′ evaluated on X only. The last clause is on the complement. Its H is
  `wordHamiltonian (programOnData K)`, the operator of `heat`.
- The band gives invariance of the range only. That of the complement needs H_w self-adjoint, and <1>14 proves this without a circle:
  <1>6 does not use words.
- <1>16 is needed as written. The clause of `sparse-program.energy` on lower bounds has c ≥ 0 and does not cover c₀ < 0. The direct
  computation on X uses `sparse-program.isometry` and −c₀ < N, and is right for both signs.
- N³⁶/4 ≥ N³⁴ ≥ N and N¹⁰⁸/2 ≥ N hold for N ≥ 2. The sign in `all-puncture-lower-bound.heat` with m = −(c₀+ε) gives e^{t(c₀+ε)}.

**`member` (<1>8 to <1>13).**

- `ring-of-blocks.gate` is used with a + b = N for a = 1, 2, and b = 0 at N = 2. It needs Nm ≥ 1.
- m = 0 is excluded correctly: R and B⁰ with a blank payload are two letters also for empty V, and End(𝟙) = ℂ has no two orthogonal
  isometries.
- The self-adjoint part has the same diagonal blocks, because g_p H_p g_p* is self-adjoint at every puncture.
- `heat` uses only that S is a self-adjoint element of the algebra with the given diagonal blocks. <1>18 covers every state because g_p
  is onto. So it holds for every such S and not only for the one from `member`.

**Computed** (scratch/review-ring-clock-family, floating point).

- `puncture.py`, `puncture1.py`: the ring in S₃-graded Hilbert spaces, with unused blocks of trivial and nontrivial grade and U built with
  the half-braiding. Punctures: the unit, the sign charge and the two-dimensional charge. The weights s⁵⁴ and s²⁰ were replaced by 10⁶ and
  10² to keep double precision, so this tests the structure and not the size of the constants. K is complex.
- N = 2, (n,R,d) = (2,1,1), (1,2,1), (2,1,2), (1,2,2), all three punctures: H acts on f followed by a unit word by the matrix h of <1>3, to
  relative error 4·10⁻¹⁶. H is self-adjoint and commutes with every P_j. The lowest eigenvalue on the ring is that of the word
  matrix, and that of the unused part is close to 10⁶.
- N = 3: (3,1,1) at the sign and the two-dimensional charge, (1,3,1) at the two-dimensional charge. Same matrix test, error at most
  7·10⁻¹⁶.
- `program.py`: the lowest eigenvalue of K′ on X equals that of K in nine random cases with both signs.
- `Types2.lean`: elaboration of the four types with `sorry` for the proofs.

**Not checked:** `heat` numerically, since N₀ is not explicit. h of <1>3 was not compared again with the word-space definition: this is
`clock-word-matrix` (verified). The proofs of the cited modules were not read. `sparse-word-limit` is accepted and not yet verified.
