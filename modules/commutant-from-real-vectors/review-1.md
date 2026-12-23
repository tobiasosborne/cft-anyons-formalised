# Review 1 of commutant-from-real-vectors
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, `module.toml`, notes: the source, Longo I Prop. 2.5.1 (a), assumes Ω cyclic and separating for M and compares two subalgebras
   N₁, N₂ of M. The module takes N₁ = M and does not assume Ω cyclic for M. A half-sentence in the notes could say so.
## Checked
- **Statement.** It is the case N₁ = M, N₂ = N of Longo's (a), with the superfluous hypothesis "Ω cyclic for M" dropped. The
  hypothesis that M'Ω is dense is the one the argument uses, and it is equivalent to Ω separating for M. The type in the interface and
  the theorem in the worktree file `CommutantFromRealVectors.lean` agree with each other and with the prose. The closure in Lean is
  the norm closure of the same set, and the set of `hΩ` is M'Ω.
- **The hypothesis on Ω is needed.** On ℂ² let M be the diagonal matrices, N the scalars and Ω = e₁. Then M_sa Ω = N_sa Ω = ℝe₁, but
  N ≠ M. Here M'Ω = ℂe₁ is not dense.
- **Degenerate cases.** H = 0 and N = M are consistent. Ω = 0 forces H = 0 through the density.
- **<1>1.** Re-derived with the inner product conjugate linear in the first slot: ya = ay and yb = by because y ∈ M, and yc = cy because
  c ∈ N'. Self-adjointness of y is used once, to move it to the first slot.
- **<1>2.** Both sides are continuous in v, the right one through the first slot. So the set is closed. No boundedness of a
  net or sequence in N is needed, which is the point where Longo uses strong resolvent convergence.
- **<1>3, <1>4.** The four equalities use xa = ax, xb = bx and x* = x, and no relation between x and c. The density of M'Ω is used twice, once for
  the test vectors bΩ and once for the vectors aΩ.
- **<1>5, <1>6.** x commutes with every c in N', so x ∈ N'' = N. The two parts of x are self-adjoint and in M.
