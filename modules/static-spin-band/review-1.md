# Review 1 of static-spin-band
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-23. Read at 2d76f896, sources at cft-anyons ef53f4f.
Verdict: ACCEPT

The three outputs are true as typed and not vacuous. I re-derived all 14 steps and found no blocker, major or minor.

## Findings

1. **nit**, steps <1>1 and <1>3: `τ = R^{-16}` in <1>1 is not the τ of **main**, and `F` in <1>3 (the count of forbidden
   letters) is not the space `F` of **main**. Both are local and lead to no error. Write `R^{-16}` and `F_0`.
2. **nit**, step <1>4: say that `D_2 = |X|^n` with `X` the letters of the ring of links. This is the dimension that enters
   `band-heat` twice, as the large space in <1>13 and as the small one in <1>12.

## Checked

**Statement.** Quantifiers: n, d, K, ε, G, T, then τ, P, Q, R₀, then R, e, then F, H, W. The type has the same order, so neither
ε nor R₀ sees F. Not vacuous: K = 0 is allowed, and F = word space, W = 1, H = L meets the hypotheses.
- d = 1: K = 0, all roots a_h vanish, the ring of links is τ^{-n}D, and the claim is trivial.
- n = 2: two parallel edges. `link-interaction` and `static-chain` both allow n = 2 (the sources of the ring have n ≥ 3), and the
  pairs (0,1) and (1,0) are two different terms.
- G ≤ 0, ε > 1 and T = 1 only weaken the conditions of <1>5 and <1>7. The proof uses ε > 0 and T > 0.

**matrices, ground.** The coefficients ½R^{-32}(R-1) and R^{-16}√(R/2) lie in [0,1] for R ≥ 1. The entries match `chainSite` and
`chainBond`, first index input. A placed matrix is a sum of copies of the transpose, hence <1>2. The lower bound of e uses only that
the penalty is nonnegative, the upper bound the word without forbidden letters. So R^36 does not enter |e| ≤ nR·2κR^32.

**Use of the inputs.**
- `link-interaction.ring`: τ in (0,τ₀], errors cτ, gap ¾τ^{-n}. c is any real there and is replaced by max(c,1), which is allowed.
- `link-interaction.pair`: holds for every τ. The index set of P, Q is the set of pairs of letters, as in the type.
- `static-chain.main`: n ≥ 2, nonempty X, Hermitian P, Q, and e₀ with `pairEnergy - e₀ ≥ 0` with kernel. This is <1>4 read through
  <1>6. The errors 32R^{-12} and 16384R^{-6} and the gap ¾R^30 are quoted as stated.
- `band-composition.main`: ‖K‖+q₁+cτ ≤ v since both errors are at most ½; 16v ≤ g₂; ‖I‖ ≤ 1. Errors at most ¾ε, gap min(g₁, 7g₂/8).
- `band-heat.main`: D₂(tq₁+2p₁) + dim F·exp(-tg₁) and D₁(t+2)cτ + D₂exp(-tg₂), each ε/4 plus the term with dim F.
  Sum ½ε + dim F·exp(-tg₁).

**Step <1>9.** Re-derived: ran W reduces H because H is self-adjoint, W^*y ⊥ ran V, and the cross terms vanish.

**Signs.** Second order on the chain gives -½(R-1)(P²+Q²) + P^{(j)}Q^{(j+1)} from the entries (R-1)/R and 1/R of the inverse Laplacian. The
one-site matrix cancels the squares, so the band is +`pairEnergy`.

**Computed.**
- Ring of links from the Lean definitions, n = d = 2, random cyclic K, all 48 sectors (9216 words), τ = 0.02, 0.01, 0.005: errors p ≈ 1.5τ
  and q ≈ 2.0τ, energies off the band 0.98 to 0.995·τ^{-2} (claimed: 0.75).
- Chain Hamiltonian from the Lean definitions at the true coupling R^{-16}, 60 digits, random complex Hermitian P, Q, for (n,R) = (2,2), (3,2),
  (2,3), (2,4): the band agrees with `pairEnergy - e₀` as an operator within 4e-8, the next level is at 8 to 9.4·R^30, and
  |e| is far below the bound. Except for (2,4), where I did not compute them, the forbidden blocks start at R^36.
- Steps <1>9 to <1>14 on 200 random two-stage examples: no violation, errors and heat at most 0.21 of the bounds.

Not checked: `link-interaction` and `static-chain` have no Lamport proof here yet. I compared their statements with A19 and A20 and with
the computations above. The result rests on them.
