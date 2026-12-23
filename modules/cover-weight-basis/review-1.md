# Review 1 of cover-weight-basis
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 7bc2b443.
Verdict: ACCEPT
## Findings
None.

## Checked
**Statements.** For both outputs the text in `module.toml` and the statement environment are the same words, and the Lean type says the same. I read the types, I did not elaborate them. Nobody had read these statements independently before, so I tested them.

- `weights`. True for every real family of energies: not integers, negative, unbounded below, with repetitions. Nothing is assumed on their growth, and nothing is needed. Empty index set: K = 0, every weight space is zero and no k exists.
- `heat`. Negative energies are allowed, and the summability at t = 1 leaves finitely many below any bound. Empty index set: all weight spaces are zero and the sum is 0. One vector: one weight space of dimension 1.
- The assumption is on all vectors of the basis and all real x. It is used at x = 1/(2(E_k − a)) and not only at integers, so weights that differ by an integer are separated.

**Proof.** ⟨1⟩1: the coefficient of V(ρ_x)ζ at b_k in both ways. ⟨1⟩4: each k with E_k = a contributes e^{−a} > 0. ⟨1⟩5: the expansion of ζ is a finite sum, so the b_k with E_k = a are an algebraic basis, which is what the dimension in `cover-trace-class-heat` counts. ⟨1⟩6: the bound for finite sets A of reals is the sum over all k, since the sets C_a are disjoint. This is summability over ℝ as in the Lean form of the definition.

**Inputs.** Four definitions, used as the database states them. No module inputs.
