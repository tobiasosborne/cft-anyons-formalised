# Review 1 of ramond-vacuum-orbit

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-23. Read at commit 8c2c752d.

Verdict: ACCEPT

No blocker, no major, 1 minor, 3 nits. The proof uses four outputs of `fermion-virasoro` that are not proved yet (`sorry` on the
branch `t3/fermion-virasoro`). The verdict takes their statements as given.

## Findings

1. **minor**, interface and steps <1>2, <1>3. `fermion-virasoro.mode`, `.relations`, `.vacuum` and `.adjoint` are cited but are not declared
   inputs, and `db.py check` rejects them. The definitions behind them are described in words only. Repair, when that branch has landed: declare the
   four outputs, and declare and cite `finite-mode-space` for X in <1>2, and `fermion-modes` and `fermion-virasoro-operators` in <1>3. The
   Lean form is V = X as a submodule, ε = 0.
2. **nit**, notes of the interface. They speak of the outputs `gram` and `annihilated`. The only output is `exists`; these are its parts (b) and (c).
3. **nit**, notes of the interface. "With fock-representation-rules.functor this gives the unitary of g" needs also that the vector is cyclic
   for the moved fields, since `functor` takes two Fock representations. This module does not prove it, as the remark after the proof says correctly.
4. **nit**, step <1>17, <2>1. In Lean the representative of k, too, differs from the continuous function on a null set, not only that of k'. That
   set needs no argument on f⁻¹, only that a null set of ℝ/ℤ lifts to a null set of ℝ.

## Checked

**The statement.** The Lean type and the text agree: the inner product is antilinear in the first slot, the logarithm is principal and Re(1 − w̄z) > 0 on the
disc, `discAct g.1.1 0` = β/ᾱ, and r is any bounded real-linear map with `IsRamondAction`. Φ is a total function in Lean and its values outside the disc are free. (c) is
claimed for all y in ℓ²(ℕ), also with y₀ not real. The types of the five declared module inputs equal the current outputs of their modules.

**Where 1/16 comes from.** It is not an assumption of the result. The definition of L₀ contains it, but the relations leave no other value.
- From the modes alone: L₋₁Ω₂ = ½ψ₋₁ψ₀Ω₂, and L₁L₋₁Ω₂ = ½·½·ψ₀ψ₁ψ₋₁ψ₀Ω₂ = ¼ψ₀²Ω₂ = ⅛Ω₂. So ‖L₋₁Ω₂‖² = ⅛.
- [L₁, L₋₁] = 2L₀ and L₁Ω₂ = 0 then force L₀Ω₂ = (1/16)Ω₂. Without the constant the relation fails by exactly ⅛ (computed below).
- (b) uses the constant only through [L₁, L₋₁] = 2L₀ in <1>5, and the first norm there agrees with the direct one of <1>4.

**The four outputs of `fermion-virasoro`,** read in `FermionVirasoro.lean`, `FermionModes.lean` and `Virasoro.lean` of that branch, for ε = 0.
- Hypotheses: {ψ_j, ψ_k} = δ_{j+k,0} and local finiteness hold on X by <1>1 and <1>2. The vacuum condition is 0 < 2k, that is k ≥ 1. The adjoint
  condition is ⟨ψ_k v, v'⟩ = ⟨v, ψ_{−k} v'⟩. All hold.
- The operators are the same: sum over 2k > n, coefficient (2k − n)/2, order ψ_{n−k}ψ_k, and 1/16 at n = 0 because 0 is even.
- Conclusions: [L_m, ψ_k] = −(m/2 + k)ψ_{k+m}. I re-derived it from the anticommutators, for all three signs of 2k + m. The cocycle (m³ − m)/12 vanishes for
  m = 0 and m = 1, so (ii) is right.

**Steps re-derived by hand.**
- <1>1: all anticommutators, those of c₂(iδ₀) included, and √2ψ₀Ω₂ = −i c₂(iδ₀)Ω₂.
- <1>5 to <1>7: the induction n(n − 7/8) + 2n + 1/8 = (n+1)(n + 1/8), the norms, orthogonality, the binomial series with its branch, and (b), also on the diagonal
  and for negative w̄z. <1>8: P commutes with L₋₁ on X, so Φ(w) is even.
- <1>9, <1>10: c̃ is complex linear. The coefficient of Im χ_n at n is −i/2, its conjugate gives iδ_n, and c̃(χ_n) = √2ψ_n. So ψ_n belongs to zⁿ, not to z⁻ⁿ.
- <1>11, <1>12: the recursion (k+1)b_{n,k+1} = (k + ½ − n)b_{n,k} matches [L₋₁, ψ_{n−k}]. The bound on b_{n,k} holds, n = 0 included, and the double series converges absolutely.
- <1>13, <1>18: (1 − w/z)^{−1/2} is only a fixed bounded factor on the circle and is never expanded in powers of z. Only (1 − w̄z)^{−s} is
  approximated by polynomials in z, uniformly for |z| ≤ 1. Closedness of Z_w is used in L², where uniform limits converge.
- <1>14 to <1>16: g itself acts by ω ↦ αω + βω̄, f' = |αz + β|⁻², the inverse map, the weight and the branches of the roots.
- <1>17 to <1>19: for n = 0, κ(w) = |α|⁻¹(1 − |w|²)^{−1/2} = 1, and this is what makes the coefficient of i c₂(iδ₀) equal to one. A(iy) = −iA(y), so A vanishes on a closed complex
  subspace that contains all δ_n.

**Numerics.** Fock space with 12 modes (dimension 4096), written from the definitions. f and f' were computed from the real matrix and the lift, not from α and β, and r from the weighted composition.
- (i) for |m| ≤ 2 and |k| ≤ 4, (ii) and (iv): errors below 5·10⁻¹⁴. Without 1/16, [L₁, L₋₁] − 2L₀ = 0.125 on a random vector.
- ‖u_n‖² = p_n(1/8), orthogonality, S_{n,N} = 0 for 1 ≤ n ≤ 4, and √2S_{0,N} = −i c₂(iδ₀)u_N, for all levels up to 11: errors below 2·10⁻¹⁶. With the wrong sign of b_{n,k} the sum S_{1,3} has norm 0.06.
- (b) at five pairs, one on the diagonal and two with negative w̄z: error 7·10⁻¹⁰, from the truncation.
- (c) for random g and y = δ₀, δ₁, δ₂ and a random y. The error is from the truncation and falls with |w|¹²:

| abs(w) | largest residual of (c) | Φ(−w) | Φ(g⁻¹·0) | weight f' for √f' | r(iδ₀) = −iδ₀ | −i for i |
|---|---|---|---|---|---|---|
| 0.149 | 1.8·10⁻¹¹ | 0.47 | 0.47 | 0.23 | 2.00 | 2.00 |
| 0.245 | 8.2·10⁻⁹ | 0.55 | 0.51 | 0.35 | 2.01 | 2.01 |
| 0.336 | 1.5·10⁻⁷ | 0.59 | 0.35 | 0.34 | 2.02 | 2.02 |

- Two more controls for the same g: Φ(w̄) gives 0.35, 0.54, 0.09, and the vector of a function without the conjugate gives 0.31, 0.63, 0.08. The last value of each is small because w is almost real
  there (|w − w̄| = 0.09). It is still far above the residual.
- The formula for G_n in <1>16, n ≤ 3, at |w| = 0.29 and 0.83: error below 10⁻¹¹. κ(w) = 1 to 2·10⁻¹⁶.
