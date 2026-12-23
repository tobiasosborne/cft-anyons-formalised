# Review 1 of critical-ising-chain
Reviewer: Claude Opus 5.6 (high, fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, inputs: `extended-trace-norm` (the supremum in <1>3) and `majorana-ring-ground-energy` (the formula in <1>9) are used but neither cited nor declared. Both are right as used. They come in through `heat-limit` and `majorana-ring-energy.hamiltonian`.
2. **nit**, inputs: `majorana-ring-heat.heat`, `ising-chain-hamiltonian` and `spin-string` are declared but not cited. Keep the first: the remark sends Lean to `exists_heatLimit_of_diagonal`, which lives in that module.

## Checked

**Statement.** It is true. Text, interface and Lean type agree in all six clauses, in the sign of ⅛ in (ii) and in the two sums of (vi). The operators Y, X, X' and the basis are chosen before k and t. The isometries V_k are chosen before t.

**The vectors of the vacuum clauses, <1>6.** The definition of the comparison gives some ζ with Vζ = h_(τ,∅) and does not say what ζ is. The step shows that it is the vacuum up to a phase.
- Pζ = (-1)^τ ζ follows from the symmetry clause and the injectivity of V.
- The clause on pairs says nothing about a single a(f). So the step multiplies by c_τ(g) with ‖g‖ = 1. Then η = c_τ(g)a(f)ζ has the same P, its component 1-τ is 0, and its component τ is c(g)a_c(f)Ω = 0. So η = 0, and c_τ(g)² = 1 gives a(f)ζ = 0. A unit vector g exists as r ≥ 1.
- a_{c_τ}(f) goes to a_c of the embedded f because the embedding is complex linear.
- ζ is orthogonal to all words with an occupied mode, so ζ = zΩ', and |z| = 1. This includes the mode (0,0) of the periodic ring, whose energy is 0. An argument by energy alone would not exclude that mode, but a(f)ζ = 0 for all f does.
- The new pair (c_τ, ζ) satisfies all conditions of a Fock representation, so <1>5 applies to it.

**The energies, <1>9.** I derived them again. H = ring + 2r, and the ring has the constant -2r - 1/sin(π/4r). So H + 1/sin(π/4r) has the constant 0 for τ = 0 and tan(π/8r) for τ = 1. The generator for 2r spins has the factor 2r/2π = r/π and the scalar 1/sin(π/(2·2r)), the same one. One scalar serves both values of P, and tan(π/8r) is not subtracted. The seam operator is γ'_{4r} = -(-1)^τ γ'_0, as `split` requires with σ = (-1)^τ.

**The order of the modes, <1>8.** The words of the ring and of the limit are both in lexicographic order, and the order of I_r is the one of I. The creation parts are taken in pairs from the left, which `pairs` allows because |S| is even. So no sign appears, and V maps words to basis vectors exactly.

**Domination for all k, <1>10 and <1>11.** E_r ≥ (2/π)E holds for every r ≥ 1 and every S in D_r, not only for large r.
- The second branch without a seam needs m+1 ≤ r, which holds as m < r. This is the top mode, with the energy 2r/π and the bound attained.
- The constant satisfies (r/π)tan(π/8r) ≥ ⅛ ≥ (2/π)·⅛, by `ground`.
- For i outside Z_r the entry is 0, so the majorant e^{-(2t/π)E(i)} serves there too. It is summable by <1>1.
- <1>1: ½(m+½) ≤ m+β except at (0,0), where ¼ is missing. As (0,0) occurs at most once, E(1,S) ≥ ½E(0,S) + ⅛ - ¼.

**V_k is not onto, <1>12 and <1>13.** For i outside Z_r, h_i is orthogonal to all VB^τ_S. These are a basis of the range of V, so V*h_i = 0. So VQV* is diagonal in the full basis with the entries w_r(i), and Y^t is compared with it on all of H ⊕ H. The entries outside Z_r are part of the sum in <1>11. No inclusion of ranges is assumed.

**The basis of the chain, <1>7.** The even words of both representations are a basis of the whole space: 2^{2r-1} + 2^{2r-1} = 2^{2r}. The proof does not count, it uses the odd words as vectors of the other eigenvalue. This is right.

**Trace norm and powers, <1>3.** The bound by Σ|d_i| is right. The d_i lie in (0,1], and x ↦ x^t is continuous on [0,1] for t > 0. The conditions of `heat-limit` (0 ≤ Q ≤ 1, injective, finite dimension, finite trace norm of the limit) are all shown.

**For Lean.** I read the hypotheses of `exists_heatLimit_of_diagonal`. It takes an injective map of the indices, any isometry with V(a_i) = b_{f(i)}, a constant θ in (0,1] and energies for every stage. It fits with θ = 2/π and the index k = r-1. It does not ask for V to be onto.

**Numbers** (`scratch/review-g16/chain.py`).
- For 2, 4, 6 and 8 spins every even word is an eigenvector of the generator with the energy E_r(τ,S) and of P with (-1)^τ, to 6e-15. All these energies are at least (2/π)E(τ,S).
- Errors of the two halves of the partition function, from the formulas for E_r and E:

| t | limits of the halves | 2r = 4 | 16 | 64 | 256 | 1024 |
|---|---|---|---|---|---|---|
| 0.5 | 13.144338, 13.142978 | -9.3 / -9.3 | 5.2 / 5.2 | 0.55 / 0.55 | 3.0e-2 / 3.0e-2 | 1.9e-3 / 1.9e-3 |
| 1 | 2.520359, 2.484621 | -0.25 / -0.25 | 0.25 / 0.25 | 1.1e-2 / 1.2e-2 | 7.0e-4 / 7.1e-4 | 4.4e-5 / 4.4e-5 |
| 2 | 1.224760, 1.046952 | 7.2e-2 / 9.0e-2 | 8.7e-3 / 1.1e-2 | 4.8e-4 / 5.9e-4 | 3.0e-5 / 3.7e-5 | 1.9e-6 / 2.3e-6 |
