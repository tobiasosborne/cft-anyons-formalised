# Review 1 of majorana-virasoro
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, `notes` in `module.toml`: "acts on the even part as U(g_t) by the last clause of majorana-even-net.net". In the theorem this is
   the hypothesis on U. The clause of `majorana-even-net.net` only shows that its net satisfies the hypothesis. Write "by the hypothesis on U".
2. **nit**, outside the module, `roadmap.toml`, item `g13-virasoro`: "L_{-1}, L_0, L_1 are the generators of the Möbius representation of the
   net". The theorem gives derivatives at the vectors of finite energy and nothing on closures. Write "give the derivatives of the Möbius
   representation at these vectors".

No blocker, major or minor.
## Checked
- **Statement against `type`, clause by clause.** Hypotheses hc, hj, hΩ, hU; density of D_H; Virasoro relations with ½·1; adjoints;
  L_0 = n on the weight space of n, for all n in ℤ; vacuum in D_H and killed for n ≥ −1; derivative, with the same coefficients of L_0, L_1,
  L_{−1}; the last clause on j, the modes and their operators. Each says the same in both. The `type` from `hc` on is literally the one of the
  Lean file, and the `statement` is the one in `lamport.tex`. I read the Lean definitions of the modes, of L_n, of the space of finitely
  many modes, of the weight spaces and of the Virasoro relations against the database.
- **Hypotheses on the net.** hΩ is a clause of `majorana-even-net.net`. hU is literally its last clause, and also literally the hypothesis of
  `majorana-diffeo-covariance.covariant`. The Lean file applies the theorem to that net in an example, so the hypotheses are satisfiable.
- **Inputs.** All hypotheses are met. `fock-virasoro.rotation`: the eigenvalues are (d) of `spinor-mobius.exists`. `fock-virasoro.energies`:
  used only for w ≠ 0. `fock-generators.main`: R_0 = 1, and x = q − r, y = (q + r)/2 − ip, z = (q + r)/2 + ip match
  `spinor-generators.main`, also for n = 0. `rotation-weights.dense`: continuous orbits and positive energy are fields of the net.
  The two homomorphisms u_0 and u need not be equal, and the proof does not use that they are.
- **Steps.** All re-derived. The one with an idea is <1>5, that jx ∈ D implies x ∈ D_H, by the split into even and orthogonal eigenvectors. It is
  right. In <1>7 there is no constant, because ε = 1 is odd.
- **Sign.** For the rotation p = 0, q = ½, r = −½ the derivative is iL_0, which agrees with exp(inθ) on the weight space of n.
- **Claims.** Interface, prose, remark and docstrings do not say or suggest that the net has central charge 1/2 or that it is the Virasoro or
  the Ising net. They say "central element ½", and the notes, the remark and the module docstring deny a statement on an invariant of the net.
- **Not checked.** No Lean build. I read the Lean proof and found no `sorry` in it or in the files of its inputs, except in
  `SpinorMobiusGenerators.lean`, on which it rests. So the theorem is not proved in Lean until that file is.
