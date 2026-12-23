# Review of the static definitions and statements (goal G8), 2026-12-23

By Claude Opus 5.6, independent reader. Branch `t3/static-ring` at 8ce0b7b5, against A19–A22 of cft-anyons and their reviews.

## Verdict

**Definitions: yes, proofs may rest on all of them, without a change.**
**Statements: yes after one change.** `isBandApproximation_chain` is true, but its hypothesis excludes the only matrices it is needed for (F1). No false statement was found. Two steps of the plan are not covered by any drafted or existing statement (F2, F3).

Each line below says whether the check was *proved* (an argument on paper, written out here or complete in the study), *computed*, *Lean* (elaborated), or only *read*.

## Findings above nit

### F1, major. `Results/Fusion/StaticDraft.lean:122-123`, `isBandApproximation_chain`: `hL` never holds for the static ring

`IsStaticHamiltonian` (`Defs/StaticRing.lean:82`) and `exists_pairEnergy_eq_linkRing` fix `pairEnergy n P Q = linkRing K τ`, without a subtracted constant. The chain theorem assumes `0 ≤ pairEnergy n P Q`. But for `n ≥ 2`, `τ > 0`, `K ≥ 0` with a kernel and `K ≠ 0`, `linkRing K τ` is **not** nonnegative.

*Proof.* Let `D` be the number of occupied registers, `V` the sum of the moves, `J = linkRingInsert`. Every move changes a register, so `J†(D + τV)J = 0`. If `D + τV ≥ 0`, then `(D + τV)J = 0`, so `VJ = 0`. The images of the moves on `J x` have orthogonal register states, except for `n = 2`, where the move at one site and the adjoint move at the other share one. So `VJ = 0` forces the root of every label `h ≠ 0` to vanish, for `n = 2` because `a W₀(h₀) + a' W₁(h₁)† = 0` with `(a, a') ≠ 0` needs both Weyl operators to be scalar. Then `K` is a scalar with a kernel, so `K = 0`. ∎

*Computed* for the K of the table below: the lowest eigenvalue of `linkRing K τ` is about -1.67 (n = 2, d = 2), -3.00 (n = 2, d = 3) and -3.3/τ (n = 3, d = 2).

So the chain theorem as drafted cannot be used for `exists_staticSiteHamiltonian`. The latter is still true, because the argument of A20 needs the minimum only for the final subtraction. Corrected text:

```lean
theorem isBandApproximation_chain {n : ℕ} [NeZero n] {X S : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype S] [DecidableEq S] (hn : 2 ≤ n) (P Q : S → Matrix X X ℂ)
    (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) {e₀ : ℝ}
    (hL : 0 ≤ pairEnergy n P Q - (e₀ : ℂ) • 1)
    (hL0 : ∃ ψ, ψ ≠ 0 ∧ (pairEnergy n P Q - (e₀ : ℂ) • 1) ψ = 0) :
    ∃ R₀ : ℕ, ∀ R, R₀ ≤ R → ∀ _ : NeZero (n * R), ∃ e : ℝ,
      let L := chainHamiltonian n R P Q - (e : ℂ) • 1
      0 ≤ L ∧ (∃ ψ, ψ ≠ 0 ∧ L ψ = 0) ∧
        IsBandApproximation L (pairEnergy n P Q - (e₀ : ℂ) • 1) (chainInsert n R X S)
          (32 / (R : ℝ) ^ 12) (16384 / (R : ℝ) ^ 6) (3 / 4 * (R : ℝ) ^ 30) := by
```

*Lean:* this elaborates, and an example without further `sorry` derives from it, `isBandApproximation_linkRing` and `exists_pairEnergy_eq_linkRing` the two bands `K ← linkRing - e₁ ← chainHamiltonian - e` with one pair `P`, `Q`.
*Proved, same constants:* put the penalty into the unperturbed part, `D' = D + R⁴ · #(letters not allowed)`. It has gap `g = R⁻²` off the range of `chainInsert`. For `R ≥ max(4, nκ)`, `κ = Σ_α (‖P_α‖ + ‖Q_α‖ + ‖P_α‖² + ‖Q_α‖²)`, one has `‖V‖, ‖W‖ ≤ R²` and `r = 1/(16R⁴)` in `exists_band_expansion`. The first order is 0 and the second is `pairEnergy`. The error `2gτ/r³ = 8192 R⁻⁶` bounds both the compression and the shift of the lowest energy, whatever `e₀` is, together `16384 R⁻⁶`. Off the band `R³²(7g/8 - g/8) = (3/4) R³⁰`.
Changing the pair statement and `IsStaticHamiltonian` to `linkRing K τ - e₁ • 1` would also work, but changes a definition.

### F2, minor. No statement composes two bands

`exists_staticSiteHamiltonian` needs that a band of a band is a band. The isometries do not simply compose: the low band of `B₁†hB₁` is not the range of `B₂`, only close to it. The step follows from `exists_band_expansion` with `t = 1`. Let `B₁`, `B₂` be the isometries for `h ← Λ` and `Λ ← K`, with constants `(p₁, q₁, g₁)`, `(p₂, q₂, g₂)`, and `P₂ = B₂B₂†`. Take the unperturbed part `Λ(1 - P₂)`, the perturbation `ΛP₂ + (B₁†hB₁ - Λ)` of norm at most `v = ‖K‖ + q₁ + q₂`, `J = B₂` and `r = g₂/(8v)`. If `g₂ ≥ 16v` and the comparison maps are isometries, the result is a band for `h ← K` and `J₁J₂` with constants `p₁ + p₂ + 16v/g₂`, `q₁ + q₂ + 128v²/g₂` and `min(g₁, 7g₂/8)`. Here `g₂ = (3/4)τ⁻ⁿ` is as large as we like. Add it as an output, for instance `IsBandApproximation.trans`, next to `IsBandApproximation.heat`.

### F3, minor. The existing tower modules do not apply to `staticCode`

`UnitSite.isStaticallyRealised` is true by A21.2 and A22.1, but `exists_latticeStageTower`, `exists_siteLift` and `represents_latticeArc` are stated for `siteCode` only, and the first asks for `R k ∣ R (k + 1)`, which `StaticSchedule` rightly drops. `exists_pairLift` is general: `Λ = Unit`, `μ = 1`, `χ = 1` meet its hypotheses. Plan static (or general `groupCode`) versions of the three.

## Definitions, one line each

| Definition | Result | Check |
|---|---|---|
| `LinkLabel`, `weylPhase`, `weylWord`, `weylCoeff` | right; `K = Σ k_h W(h)` | computed, d = 2, 3 |
| `monomialOp` | right; `x ↦ c x · f x` | read |
| `cutSize`, `cutCoefficient` | right; loops count 0, parallel links count each; the ring of 2 has cut size 2, c = 1 | Lean (`decide`) for the cut size, computed c = 2^(1-n) binom(2n-2, n-1) for n = 2..6 |
| `linkRoot` | right; principal root, `aⁿ = (-1)^(n-1) k/(2c)`, 0 for k = 0 | computed |
| `linkMove`, `linkInteraction`, `linkCost`, `linkInsert` | right; + on edges that leave, - on edges that enter; a loop register never changes | computed |
| `linkRingMove`, `linkRing`, `linkRingInsert` | right; `σ⁻¹b = b(· - 1)` on the incoming register; the sum and the sign bind as intended | computed; Lean (`rfl`) for the bracketing |
| `pairAt`, `pairEnergy` | right for n ≥ 2, row = output; for n = 1 not a product, excluded by `hn` | computed |
| `ChainLetter`, `allowed`, `chainSite`, `chainBond`, `chainAt` | right; input first and `A y x`, so no transposition against `pairAt`; `R - 1` is real | computed exactly |
| `chainHamiltonian`, `chainInsert` | right; `τ⁻² = R³²`, penalty `R³⁶` per letter, spins at `jR` | computed; Lean (`rfl`) for the bracketing |
| `staticSiteTerm`, `staticBondTerm`, `staticHamiltonian` | right; on words this is `chainHamiltonian - nR·e`; `wordGate` also takes the input first; seam as in `clockHamiltonian` | read |
| `IsStaticHamiltonian` | right; one `P`, `Q`, `c` for all punctures; see F1 for the unshifted `linkRing` | read |
| `staticCode` | right; one word, no sum over registers, so a product code | read |
| `IsBandApproximation` | right; `B` need not be `J`, the range is invariant | read |
| `StaticSchedule`, `StaticVacuumModel` | right; the fields give what the docstring says: nonnegative at all punctures, ground energy 0, terms `≤ 2R³⁶` on two blocks, period one group | read |
| `HasBands`, `IsStaticallyRealised` | right; the gap `T.c k` and `n² ≤ c` are what clause (6) needs | read |
| `RingTowerClauses`, `HasStaticClauses` | the same list as `HasLatticeClauses` | Lean: `hasLatticeClauses_iff` has no `sorry`; the texts agree after renaming |

Junk values do no harm: `Ring.inverse` is used only on `|w| = g/2`, where the inverse exists; the cut sizes are positive under `hcut`; `R₀` excludes `R ≤ 1`.

## Statements, one line each

| Statement | Result | Check |
|---|---|---|
| `exists_band_expansion` | true; also for a zero-dimensional X and for range J = E; `a 0 = 0`, `m 0 = 1` make the scalar clause right | proved |
| `IsBandApproximation.heat` | true; `hg` is not needed (nit) | proved |
| `isBandApproximation_link` | true, also with loops and parallel edges, d = 1, K = 0 | proved; computed on 4 graphs |
| `isBandApproximation_linkRing` | true, also n = 2; `hKsh` is needed | proved; computed |
| `exists_pairEnergy_eq_linkRing` | true for every K; the two-site term is Hermitian and `card (X × X)` products suffice | proved, not computed |
| `isBandApproximation_chain` | true, but unusable: F1 | proved; computed |
| `exists_staticSiteHamiltonian` | true; `R₀` depends only on what is chosen before it; follows with F1 and F2 repaired; the heat follows in the order τ, then R | argued as in A21.1 with F1 and F2, the categorical part read |
| `UnitSite.isStaticallyRealised` | true; see F3; `T.K k` has a kernel vector `T Ω` | read against A21.2, A22.1 |
| `IsStaticallyRealised.clauses` | true; clause (6) below | proved for (6), the others read: the old proof uses the model only through `isSelfAdjoint` and `isTimeResolution_inv` |
| `staticUniformInverse` | same hypotheses and same formula for the double cones as `uniformInverse_completelyRational` | compared by script: equal up to the name of the clauses |

**Clause (6).** In `exists_norm_average_sub_le` take `B = stageProjection (h k)`, `Q = T.K k`, `W` the isometry of `HasBands`, `E = T.T k`, `Λ = staticCode ∘ T.T k`, `g = T.c k`, `η = 1/n`. The two closeness hypotheses hold once `ε k ≤ ε`. Off the code `exp_neg_K` gives `K x = c x`. Off the band `HasBands` gives `c k`. Finally `η g ≥ n → ∞` by `n² ≤ c`.

**Hypotheses.** Those of `exists_staticSiteHamiltonian` can be met together. The number of letters is fixed before `R`, so blocks of `m = O(log R)` sites have enough unit copies, with one constant for all stages.

**Trivial reasons.** None found. The spaces, algebras, arcs and limit clauses are those of the clock theorem.

## The subtracted constant and the bound 2R³⁶ (asked by the advisor)

Fix `P`, `Q` (they depend on K and τ, not on R), `κ` as in F1, `R ≥ max(2, κ)`. All norms are at most those of the matrices, at every puncture, because the `b` are orthonormal unit copies.

1. *Site term without the constant.* The penalty and the matrix live on orthogonal projections, so the norm is at most `max(R³⁶, R³² · max(2, R⁻³²(R - 1)κ/2)) = R³⁶`.
2. *Bond term.* `R³² · max(1, R⁻¹⁶ √(R/2) κ) ≤ R³²`. The hopping summed over types is a partial isometry plus its adjoint with orthogonal supports, norm 1.
3. *The constant.* `nR·e = E₀`, the lowest energy of the sum without the constant. Above: `E₀ ≤ ⟨W⟩ ≤ (R - 1)nκ/2`, from the empty registers. Below: the Laplacian of the registers, the penalty and `W` are nonnegative, so `E₀ ≥ -R¹⁶ √(R/2) nκ`. Hence `|e| ≤ κR¹⁶ ≤ R¹⁷`.
4. *Sum.* `‖x i‖ ≤ R³⁶ + R³² + R¹⁷ ≤ R³⁶ + 2R³² ≤ (9/8)R³⁶ < 2R³⁶`.

So the bound holds with room, already for `R ≥ max(2, κ)`. By the band estimate `E₀` in fact tends to the lowest energy `e₁` of `linkRing K τ`, so `e ≈ e₁/(nR)`. Computed at R = 2: `e` is between -0.29 and -1.12, against `2R³⁶ = 1.4·10¹¹`.

## Numerics

The scripts transcribe the Lean definitions. They are not committed; copies are in `lean/scratch/static-review/` of this worktree.

**Ring of links**, `linkRing K τ - e` on the sector reached from `linkRingInsert`, K cyclic with minimum 0 and norm 1:

| n, d, labels | dimension | `‖B†LB - K‖` | wrong conventions |
|---|---|---|---|
| 2, 2, all 16 | 192 | 4.9e-3, 1.2e-3, 3.1e-4 at τ = 1.57e-2, 3.9e-3, 9.8e-4 | |
| 2, 3, all 81 | 2187 | 3.2e-3, 1.6e-3 at τ = 4e-3, 2e-3 | against the transpose of K: 0.64 |
| 3, 2, 7 (chiral, XYZ and X) | 73728 | 3.2e-2, 1.7e-2, 8.5e-3 at τ = 0.02, 0.01, 0.005 | against the reflected K: 0.60 |

The error is linear in τ, as stated, and far below the constants of `isBandApproximation_link`. `‖B - J‖` is linear in τ too. For n = 2, d = 2 on the full space of dimension 9216 the next level times τⁿ is 0.990, 0.998, 0.999, against 3/4.

**Advisor's (a), n = 2 with two parallel links.** Both cuts have size 2, c = 1, and the coordinates with `i - 1 = i + 1` give the right band (first row).

**(b) `linkRing` against `τ⁻ⁿ(linkCost + τ • linkInteraction)` on the cycle.** The relabelling reads register `e` as `i ↦ h(i + e)`. For random K that commutes with the shift, on random states of the full space, every term agrees: largest difference 4e-17, 4e-16, 0 for n = 2, 3, 4. (For n even the root of a positive coefficient lies on the branch cut, so in floating point equal coefficients must be made exactly equal. In Lean they are.)
**It fails for K that does not commute.** The ring uses `k_b` at every site, the graph `k_h` with `b = σʲh`. Site by site the difference is about 0.3 to 0.4. The spectra differ as well, n = 2: for `K = 1 + Z₀` the graph band is {0, 0, 2, 2}, as K, and the ring band {0, 0, 0, 0}. For `K = 1 + (X₀Z₁ + 2Z₀X₁)/3` the graph band is {0, 0.667, 1.333, 2} and the ring band {0, 0.943, 0.943, 1.886}, the geometric mean of the coefficients. So `hKsh` cannot be dropped from `isBandApproximation_linkRing`.

**(c) Translates.** `S T_j S† = T_{j+1}` holds for **every** K, difference exactly 0 for n = 2, 3, 4, because the coefficient depends on `b` only and not on the site. Commuting with the shift is not needed for this. It is needed for the band to be K. This is why `exists_pairEnergy_eq_linkRing` has no hypothesis on K.

**Loops and parallel edges**, n = 2, d = 2, K not cyclic: edge 0→1; the same with a loop; two parallel edges; 0→1, 1→0 with a loop. Errors 1.6e-3 → 8.0e-4 and 1.1e-3 → 5.7e-4 when τ is halved.

**Chain**, in exact arithmetic: `J†VJ = 0` and `J†(W - V D⁻¹ V)J = pairEnergy` hold exactly for (n, R) = (2, 2..5), (3, 2), (3, 3) with matrices such as Y, Z and complex Hermitian ones, one and two types (one type at (3, 3)). `pairEnergy` is not symmetric there, so a transposition would show.
**Band of `chainHamiltonian`** at the actual τ = R⁻¹⁶, eight cases with n = 2, 3 and R = 2, 3, 4, by iteration of the graph equation, not by diagonalisation, which has no digits left at R³². All these pair energies have a negative minimum, so this also tests the statement of F1. `‖B - J‖` is 2e-5 to 4e-5, 6e-8 to 1e-7, 8e-10 for R = 2, 3, 4, against 32/R¹². The error of the band is at most 1.5e-8, against 16384/R⁶. The energies off the band are at least 7.99 R³⁰ by a norm estimate from the computed gap, against 3/4 R³⁰. The letters that are not allowed were included for n = 2, R = 2.

**Not tested.** Everything categorical: arc operators, the seam and other punctures were only read. The decomposition of `linkRing` into `P`, `Q`. The chain applied to `linkRing` itself, where the letters number 96 and the types 9216. The full space for n = 3.

## Nits

- `StaticDraft.lean`, headline docstring: "the comparison maps are product codes". The comparison maps are the spin encodings followed by product codes, as the docstring of `Λ_eq` says.
- `LinkInteraction.lean`, `linkRing`: "without the shift" can be read as the cyclic shift. Say "without the subtracted ground energy". The same in `chainHamiltonian`.
- `IsBandApproximation.heat`: `hg` can go, since `0 ≤ h` covers `g < 0`.
