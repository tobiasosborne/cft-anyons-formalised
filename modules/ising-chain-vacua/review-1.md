# Review 1 of ising-chain-vacua
Reviewer: Claude Opus 5.6 (high, fresh context). Prover: Claude Opus 5.6 (xhigh). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, inputs: `majorana-ring.span`, `periodic-majorana-ring.span` and `pauli-z` are declared but not cited. The proof does not need the two spans: <1>3 gets the basis from the real dimension 4r of the modes. If Lean uses the spans there instead of the dimension, keep them.

## Checked

**Statement.** Both outputs are true, and text, interface and Lean type agree. `NeZero (2 * r)` says r ≥ 1. Ω is any vacuum of any Fock representation with the given values at the sites, so its phase plays no role.

**Step <1>2, completely.**
- <1>1: with ⟨f, ig⟩ = iz and ⟨if, g⟩ = -iz the scalar is ¼(4 Re z + 4i Im z) = z. So a(f)a⁺(g) + a⁺(g)a(f) = ⟨f, g⟩, and a⁺(f) is the adjoint of a(f).
- <2>1: a(g) lowers W_{k+1} to W_k. The two cases k = 0 and k ≥ 1 are both needed and both there.
- <2>2: W is invariant under a and a⁺, so under the algebra. It contains Ω, so it is dense because Ω is cyclic. No finite dimension is used.
- <2>3: ⟨a⁺(f)η', G⟩ = ⟨η', a(f)G⟩ = ⟨η', a⁺(g)G⟩ = ⟨a(g)η', G⟩. The degree falls from k to k-2, and to 0 for k = 1. So only ⟨Ω, G⟩ = 0 is needed, also for odd k. The vector g may depend on f, and linearity in f is not used.

The step needs that a(f)G is one a⁺(g)G for every f in h, not only for basis vectors. <1>11 gives this, with the conjugates of the coefficients in the right place.

**Step <1>10, completely.** I derived the four formulas of <2>1 again. For odd x the sign (-1)^x is -1 at x and +1 at x+1, which gives the factors 1 ± ie^{±iθ}. Both denominators have the real part 1 + sin θ. The factors κ and λ do not depend on x.
- σ = 1: (0,m) and (1,m) have the same θ = 2π(m+½)/n < π/2. Here ⟨e_p, s_x⟩ is the value of s_x at p, and ⟨s_x, e_q⟩ its conjugate, so A_j(e_p) = κB_j(e_q) is the formula of <2>1.
- σ = -1: (0,m) and (1,m-1) have the same θ = 2πm/n for 1 ≤ m < r.
- The mode (0,0): the value is √(1/n)(1+i) at odd x and √(1/n)(1-i) at even x, and i(1+i) + (1-i) = 0.
- The mode (1,r-1): θ = π/2, and 1 - ie^{-iθ} = 0.
- For r = 1 and σ = -1 the only modes are (0,0) and (1,0) = (1,r-1). Then G is annihilated by all a(f), so it is a multiple of Ω.

**The rest.**
- <1>8, the bond across the end: iγ_{n-1}γ_n = -σ·iγ_{n-1}γ_0 = σP X_{N-1}X_0, and PG = σG gives σ² = 1. This is the only place where the sign of the seam meets the sign of P. With the other sign the relation at the end fails.
- <1>9: s_n = -σs_0 and γ_n = -σγ_0, so the term x = 0 may be replaced by x = n. The seam is applied at x = 0 with r ≥ 1.
- <1>5 uses <1>2 with g = 0. It needs no uniqueness of the vacuum from another module.
- <1>6: G is not zero for both signs, as N ≥ 1.
- <1>12: conj z ⟨Ω, G⟩ = σ⟨Ω, G⟩ with ⟨Ω, G⟩ ≠ 0.

**Not circular.** No energy, no Hamiltonian and no output of a later module is used.

**Numbers** (numpy, exact matrices, `scratch/review-g16/chain.py`). The vacuum is computed as the kernel of the number operator, built from the site vectors.

| Spins | 2 | 4 | 6 | 8 |
|---|---|---|---|---|
| overlap of Ω with G/‖G‖, σ = 1 | 0.924 | 0.816 | 0.727 | 0.649 |
| overlap, σ = -1 | 1.000 | 0.924 | 0.837 | 0.753 |

PΩ = σΩ holds to 1e-10 or better in all eight cases. The relations A_j(e_p) = κB_j(e_q) and a(e_p)G = κa⁺(e_q)G hold to 8e-15 for all modes, with κ and λ from <2>1.
