# Review 1 of fock-generators

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings

1. **nit**, step ⟨2⟩2 under ⟨1⟩7. The comment "ψ_0 = a(e_0) is not a creation operator" uses a(f), which this proof does not introduce, and
   `field-annihilation` is not an input. The step does not need the comment. Drop it, or write "ψ_0 is not a creation operator".

## Checked

- Statement. The hypotheses are used as stated: R_0 = 1 in ⟨1⟩3 and ⟨1⟩8, complex linearity of R_t in ⟨1⟩2, W_tΩ = Ω in ⟨1⟩3 and ⟨2⟩1 under
  ⟨1⟩9. No continuity of W_t is assumed or needed: only the derivative on words is claimed first, and D is their algebraic span.
- ⟨1⟩5. With ε = 1 the condition 2k + ε > 0 is k ≥ 0, so fermion-virasoro.vacuum applies, and ε is odd for L_{−1}.
- ⟨1⟩6. −(m/2 − n − 1 + 1/2) = n + 1/2 − m/2, that is n + 1/2, n and n + 1 for m = 0, 1, −1, with the modes −n−1, −n and −n−2.
- ⟨1⟩7. The terms give a*(X_n), as a* is complex linear. For n = 0 the middle term vanishes by its factor, although ψ_0 is an
  annihilation operator.
- ⟨1⟩8. The product rule for the bounded real bilinear map (S, v) ↦ Sv, with a*(R_t e_n) differentiable in operator norm. The value
  at 0 of the second factor is u(0), which ⟨1⟩9 identifies by W_0 w(l) = w(l).
- ⟨1⟩9, ⟨1⟩10. The induction prepends a letter, in agreement with ⟨1⟩2 and ⟨1⟩7. The set E is a complex subspace.
- Exact computation with the definition of L_n, for one rational choice of x, y, z: TΩ = 0, and ⟨1⟩7 for all n ≤ 3 on all words of
  length at most 3 with letters 0, …, 3, repeated letters included. No failure.
- The Lean type of `main` in module.toml agrees with the statement and with the declaration on `t3/fermion-virasoro`. For n = 0 the term
  e (n − 1) is e 0 with the factor 0. The type takes every ψ with `hψ` and `hψc`, which fixes ψ, so it is the ψ of fock-modes.modes.
- `fermion-virasoro.mode` and `fermion-virasoro.vacuum` were taken as stated; that module is not accepted yet and is reviewed separately.
- Not checked: no Lean was compiled.
