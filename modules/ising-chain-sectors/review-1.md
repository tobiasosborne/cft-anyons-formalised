# Review 1 of ising-chain-sectors
Reviewer: Claude Opus 5.6 (high, fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor, no nit.

## Checked

**Statement.** It is true. I compared `ising-chain-embedding` with the Lean structure `IsIsingChainEmbedding`: the clause on the symmetry, the two clauses on pairs and the two on the vacuum are the same in both. Every r ≥ 1 is covered, r = 1 included.

**Both eigenspaces land in H, <1>4.** This is where the two signs of `ising-chain-vacua` enter.
- For τ = 1 the vacuum has P = -1. So `parity` is applied to -P, which fixes Ω₁ and anticommutes with c₁. The range of j₁ is then the eigenspace of -P for 1, that is P = -1.
- Both hypotheses of `parity` are met. PΩ_τ comes from `ising-chain-vacua`. The relation Pc_τ(f) = -c_τ(f)P holds for all f, because c_τ is real linear and the sites span over ℝ.
- With the other sign for the periodic vacuum, ξ₁ would be odd, and U₁ξ₁ would be orthogonal to the range of j. So the module depends on `ising-chain-vacua.periodic` in an essential way.

**The isometry, <1>5 and <1>6.** The embedding of the modes is complex linear and isometric, as `isometry` and `even` require. The two maps U₀ and U₁ are different, and each is applied to one component only. V^τ is well defined because j is injective, and ‖V^τξ‖ = ‖ξ_τ‖. The sum of the squares is ‖ξ‖² because P is self-adjoint with P² = 1. V need not be onto, and the text does not say it is.

**Pairs, <1>8.** γ_xγ_y commutes with P, so it acts on each component. It equals c₀c₀ on the seam vectors and c₁c₁ on the vectors without a seam, on the same space. A single γ_x would exchange the components. This is why only pairs appear.

**The clauses on the vacuum, <1>9.** Ω₀ has the components (Ω₀, 0) and Ω₁ has (0, Ω₁), by the signs. With U_τΩ_τ = Ω both clauses follow, and in each the other component is 0, as the definition asks.

**Order of the choices.** `(c_τ, Ω_τ)`, j_τ, U_τ and W_τ depend on r and on the given (c, Ω, j) only. The theorem states existence for each r separately, so no choice has to be uniform in r.

**Numbers** (`scratch/review-g16/chain.py`). For 2, 4, 6 and 8 spins the even words of c₀ and the even words of c₁ together are an orthonormal basis of the whole space, to 2e-15, with P = 1 on the first and P = -1 on the second. So the two halves have the dimensions of the eigenspaces of P, as <1>4 says.
