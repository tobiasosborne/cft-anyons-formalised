# Review 1 of two-branch-periodic-cut
Reviewer: Claude Opus 5.6 (high, fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, step <2>2 of <1>8: `\MajSp{I}` is used, but `majorana-space` is not among the inputs. It comes in through `two-branch-space`, which is cited, so nothing is missing in the argument.

## Checked

**Statement.** Both outputs are true. There is no upstream row. I compared the text, the Lean types in `module.toml` and in `lean/scratch/IsingChainStatements.lean`, and the Lean definitions `IsTwoBranchPeriodicCut`, `IsRamondCut`, `IsRamondVector`, `IsMajoranaVector` and `twoBranchSpace`. They agree.

**Conjugation of the first branch.** The definition conjugates twice: x₀ before the cut, and y_m after it for m ≥ 1. Both conjugations are real linear and isometric, so they cost nothing here. <1>4 puts them in the right places, and in <1>6 the preimage is (conj x, x') with Bx = y, as it must be.

**Coordinate (0,0).** The formula y₀ - i z₀ is isometric only because y₀ and z₀ are real. For complex y₀, z₀ the map U is not even injective (y₀ = i, z₀ = 1 gives 0). The proof uses reality in <1>2 and gets it from the range clause of `ramond-one-particle.cut` in <1>5. In <1>3 the sign z₀ = -Im q⁰₀ is right. The range clause is an equivalence, so <1>6 may use it in the other direction.

**Every y with real y₀ is reached, and nothing else is needed for onto.** The entries (0,m), m ≥ 1, and (1,m), m ≥ 0, are y_m and z_{m+1}, each used once.

**Sign.** The sign of `ramond-one-particle.sign` is chosen before the vector, so it is one sign for both branches. <2>2 needs conj x₀ ∈ 𝒱(I), which is the definition of the space of two branches, and not x₀ ∈ 𝒱(I). The order of quantifiers in the output is that of the input.

**Numbers** (numpy, from the definitions by Fourier transform, `scratch/review-g16/control.py`). For the arc (0.2, 0.7) in turns and a = 0.1, the vector for a' is σ times that for a, with both branches together:

| a' | -0.9 | -0.25 | 0.15 | 0.2 | 0.7 | 0.95 | 1.1 | 1.75 | 2.15 |
|---|---|---|---|---|---|---|---|---|---|
| σ | -1 | 1 | 1 | 1 | -1 | -1 | -1 | 1 | 1 |

These are the signs of the number of whole turns between the two lifts of the arc. The end points 0.2 and 0.7 are included. The norms of p and q agree to 10⁻¹⁵ in the test of `periodic-sampled-fields`.

**For Lean.** The map is `LinearIsometryEquiv.ofSurjective` of the isometry of <1>5. The second remark, that cuts at a and a' need not agree up to a sign for p outside the space of I, is right and used nowhere.
