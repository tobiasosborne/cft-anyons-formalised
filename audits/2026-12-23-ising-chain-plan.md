# G16: the critical Ising spin chain with both seams. Plan

*star*, 2026-12-23.

## State, 2026-12-23, end of the day

Stage 1 is complete: the heat theorem of the chain, for even numbers of spins, and everything below it.

| # | Module | State |
|---|---|---|
| 1, 2, 3, 4, 5, 6 | `periodic-majorana-ring`, `periodic-ring-energy`, `ising-chain-majoranas`, `ising-chain-vacua`, `ising-chain-sectors`, `critical-ising-chain` | verified |
| 7, 8 | `two-branch-periodic-cut`, `two-branch-local-equivalence` | verified |
| 9 | `periodic-sampled-fields` | accepted, no Lean proof begun |
| 10 | `ising-chain-local-limit` | open, no proof written |
| 12 | `ising-chain-evolution` (new, after the plan) | open, no proof written; statements approved |
| 11 | `ising-chain-and-net` | open; Lean derives it from 6, 10 and 12, see the appendix |

**Next steps, in this order.**
1. Lean proof of 9, about 350 lines. The density and Riemann sum lemmas in `lean/CftAnyons/Results/Nets/SampledFields.lean` are private; make them public or move them to `ForMathlib`, do not copy them.
2. Lamport proof of 10 and a normal review, then Lean. The ideas are in the notes of the interface. All its inputs are verified except 9.
3. Lamport proof of 12 and a normal review, then Lean. The ideas are in the notes of the interface; the numerical test is described there too. It does not need 9 or 10, only the pair formula that 10 proves.
4. The headline theorem 11: the final type is in its interface, with the two clauses of 12. The advisor has seen it. Accept it when 6, 10 and 12 are verified.

**What changed against the plan below.**
- `ising-chain-vacua` has a shorter proof than section 2: an overlap with the sum of all words of one spin flip value, without Hamiltonian, energies or absolute values.
- Module 12 is new: the second heat moves the represented operators as the first moves the operators themselves, in arcs that contain the whole way, and the two representations are not equivalent.
- The statements file is no longer on a branch. The statements are the output types in the interfaces.

The rest of this file is the plan as approved. Formulas marked [N] were tested by exact diagonalisation for 2, 3, 4, 5, 6 and 8 spins, or numerically as stated.
Scripts: `scratch/star/chain/ed.py`, `ed2.py` in the main checkout.

**Repaired after the reader** (`2026-12-23-ising-chain-definitions.md`). The reader found that the final statement of stage 2 was false in my first version: the conditions on the comparison isometry did not fix where the vacuum goes. The conditions are now one definition,
`ising-chain-embedding`, with two clauses on the vacuum, and modules 5, 6 and 10 use it. Also repaired: module 9 now puts the spins of its sites into the arc, and modules 1, 2 and 3 have the outputs that later modules need. New is the headline theorem, module 11. Lean derives it from 6 and 10.
The repaired statements were read by the advisor and, module by module, by the reviewers of the proofs.

## Answers in short

1. The splitting is exact for every number N of spins, and no sign depends on N. The chain is the antiperiodic ring where the spin flip is +1 and the periodic ring where it is −1. The energy difference is `tan(π/4N)`.
2. The ring modules carry over. The periodic ring uses the same space of modes, the same embedding and the same limit space `ℓ²(ℕ) ⊕ ℓ²(ℕ)` as the antiperiodic one. Of G12 we need the periodic cut and its local equivalence, for stage 2 only. Of G13 nothing.
3. Yes: every operator of the net of an arc is, in both summands together, a limit of spin-flip-even operators of the same arc of the chain. So the second summand is an irreducible, locally normal representation of the net of G3. This is stage 2.
4. Jordan–Wigner is neither in the library nor in Mathlib. One definition and one module of about 250 lines are enough.
5. Eleven modules: six for the heat, four for the local operators, and the headline theorem that joins them.

## 1. The splitting

`P` is the product of all `Z_j`, and `H_N = -½ Σ_j (X_j X_{j+1} + Z_j)` with `j` modulo `N`. Let `S_j = Z_0 ⋯ Z_{j-1}`, `γ_{2j} = S_j X_j` and `γ_{2j+1} = -i S_j X_j Z_j` for `0 ≤ j < N`.

- `iγ_{2j}γ_{2j+1} = Z_j`, `iγ_{2j+1}γ_{2j+2} = X_j X_{j+1}` for `j < N-1`, and `iγ_{2N-1}γ_0 = -P X_{N-1}X_0`.
- So with `n = 2N` and the ring Hamiltonian `-½ Σ_x (1 + iγ_xγ_{x+1})` of G3: `H_N = N + ring`, with `γ_n = -γ_0` where `P = 1` and with `γ_n = γ_0` where `P = -1`. [N]
- The older remark in `majorana-ring-hamiltonian` uses `γ_{2j+1}` with the other sign. That gives the chain with `+Z` and `+XX`, and needs an even N to turn it back. With the signs above no such step is needed.

**Energies.** Antiperiodic: momenta `2π(m+½)/n`, lowest energy `-n/2 - 1/sin(π/n)`. Periodic: momenta `2πm/n`, lowest energy `-n/2 - cot(π/n)`. Mode energies `2 sin k`.
- Difference: `1/sin(π/n) - cot(π/n) = tan(π/2n) = tan(π/4N)`. [N]
- In units of the rotation: `(N/2π) tan(π/4N) → 1/8`, from above. This inequality is what the domination needs.

| N | 2 | 3 | 4 | 5 | 6 | 8 |
|---|---|---|---|---|---|---|
| `(N/2π)·`difference [N] | 0.131848 | 0.127936 | 0.126632 | 0.126038 | 0.125719 | 0.125403 |

**Zero modes.** The momenta 0 and π give the two real modes `a_0 = Σγ_x/√n` and `a_π = Σ(-1)^xγ_x/√n`, without energy. Together they are one complex mode. The vacuum of the periodic ring is fixed by a choice of sign, `(a_0 ± i a_π)Ω = 0`.
- With `(a_0 - i a_π)Ω = 0` the vacuum has `P = -1`; with the other sign `P = +1`. [N], the same for all tested N. The definition `majorana-periodic-site` uses the first sign.
- So `P = -1` is exactly the **even part** of the Fock representation of the periodic ring, with the zero mode counted as a mode of energy 0. Even parts are what the library has.
- The antiperiodic vacuum has `P = +1`. [N]
- The whole spectrum of `H_N` for each value of `P` is that of the even subsets of modes. [N, error below 2·10⁻¹⁴]

**Energies of the limit.** First summand: `Σ (m + ½)` over even sets of modes of both branches. Second: `1/8 + Σ m + Σ (m+1)`, where the first branch has the energies 0, 1, 2, … and the second 1, 2, 3, …

**Partition functions.** At `t = 1` the limits are 2.520359 and 2.484621; the second number is the one of the audit. Errors of the two halves at N = 4, 16, 64, 256, 1024: −0.25/−0.25, 0.25/0.25, 0.011/0.012, 7.0/7.1·10⁻⁴, 4.4/4.4·10⁻⁵. They fall like N⁻².

## 2. The signs of the two vacua, without determinants

This is the only step of stage 1 that is not a repetition of G3. The sign of `P` on a vacuum looks like the sign of a determinant of size 2N. Positivity gives it in a few lines.

**Fact A.** In the basis of words, `H_N` has no positive off-diagonal entry, because `-½ X_j X_{j+1}` has none. In the basis of the eigenvectors of all `X_j` the same holds, because `-½ Z_j` flips one of them. `P` keeps each word up to a sign, and permutes the second basis.
So replacing the coefficients of a vector by their absolute values does not raise its energy.

**Antiperiodic: `PΩ = Ω`.** `P` anticommutes with all fields, so `PΩ = ±Ω`. Take a vector of lowest energy of the whole chain that is an eigenvector of `P`, which exists because `H_N` commutes with `P`, and the absolute values of its coefficients in the second basis. The result has lowest energy too, and `P` fixes it. So the lowest energy with `P = 1` is at most the one with `P = -1`.
The latter is `E + tan(π/2n)`: with the zero mode, both values of `P` occur at the lowest level of the periodic ring. If `PΩ = -Ω`, the lowest energy with `P = 1` would be `E + 2 sin(π/n)`, which is larger. Contradiction.

**Periodic: `PΩ = -Ω`.** Assume `PΩ = Ω`. Then `ψ = a_0Ω` has `P = -1` and the lowest energy with `P = -1`, and it is the only such vector up to a factor. By fact A for words, `|ψ|` has the same properties, so `ψ` is a multiple of `|ψ|`.
Let `G` be the sum of all words with `P = -1`. Then `X_iX_jG = G`, so `iγ_{2j+1}γ_{2j+2}G = G` for all `j`, and by summing, `i a_0a_πG = G`. From `(a_0 - i a_π)Ω = 0`, `i a_0a_πΩ = Ω`, hence `i a_0a_πψ = -ψ`. So `G ⊥ ψ`. But the overlap of `G` with `|ψ|` is positive. Contradiction.

## 3. The local operators

**Lattice.** For a set `S` of the circle the algebra `isingEvenAlgebra N S` is generated by the `Z_j` and the `X_iX_j` with sites in `S`. Its definition contains no Jordan–Wigner operator. It keeps both values of `P`, so each of its operators acts on both summands.

**Seams.** Let `I` be an arc and `a` a point outside. Count the sites in the turn that begins at `a`. Then a pair `γ_xγ_y` of sites whose spins lie in `I` is an operator of `I`, and for the two values of `P` the same pair becomes `c(v_x)c(v_y)` and `c(w_x)c(w_y)`, where `v` has the seam and `w` has none.
The bond across the end of the chain was tested in both sectors. [N]

**Limit.** The limit of the site vectors `w` is the map `R_a` that cuts both antiperiodic functions at `a` and continues them with period one (`IsTwoBranchPeriodicCut`). Sampled fields converge to it: error 7·10⁻¹¹ at 64 sites. [N]

**Difference from G12.** One periodic fermion leaves a zero mode over, the vector `iδ₀`. Two branches have two real zero modes, and they fill the complex coordinate at 0. So `R_a` is onto, and irreducibility is simpler than for *sectors*.

**Local normality** (`two-branch-local-equivalence`). For every arc a unitary of `H` carries the pairs `c(p)c(p')` to `c(R_ap)c(R_ap')`. Proof from outputs that exist or are accepted:
1. `ramond-local-equivalence.one_particle` gives for one branch an orthogonal map `S` of `ℓ²(ℕ)` onto itself with a Hilbert–Schmidt antilinear part, equal to the cut on the vectors of `I`. Use it on both branches.
2. The rearrangement of the two zero coordinates is an orthogonal map `ℓ²⊕ℓ² → (ℓ²⊕ℓ²) ⊕ ℂ`. It differs from a complex-linear one by finite rank. The summand `ℂ` holds the two imaginary parts, which are 0 on vectors of functions.
3. Absorb the summand `ℂ` with `hilbert-schmidt-absorption.absorption` and pairs in arcs outside `I`. That the images of the pairs under `R_a` are almost complex follows from step 1 for a larger arc.
4. `shale-stinespring.exists` and `implementer-continuity.even_or_odd`, as in G12.

**What stage 2 states.** For every `T` in the algebra of `I` there are operators `A_N` of the same arc of the chain, bounded by `2‖T‖`, that converge strongly, with their adjoints, to `T ⊕ π_I(T)`. The family `π` is locally normal and compatible, irreducible, and given on pairs by `R_a`.

**What it does not state.** The converse, that a weak limit from `I` with first component `T` has the second component `π_I(T)`. This is the step that G3 did with Haag duality.
- For strong limits with adjoints an ideal argument leaves one case to exclude (weak limits need Haag duality of the second representation as well): bounded operators of the arc that tend to 0 where `P = 1` and to 1 where `P = -1`. In other words, no local measurement tells the two sectors apart.
- The lattice operator that exchanges the sectors is `X_j`, and it tends to 0. So one needs lattice versions of the unitaries of step 4, or a uniform estimate between the two vacua on an arc. I see no short proof. I would count it as a goal of its own.

## 4. Reuse

| From | What | For |
|---|---|---|
| `majorana-ring` | pattern of all proofs; site vectors, embedding, space of modes | 1, 5 |
| `majorana-ring-energy` | antiperiodic half as it stands | 4, 5, 6 |
| `majorana-ring-heat` | `exists_heatLimit_of_diagonal` as it stands, used once for both summands | 6 |
| `sampled-fields` | pattern; density of continuous functions, now private | 9 |
| `majorana-ring-net` | the Kaplansky argument, now for pairs of operators | 10 |
| `two-branch-net`, `fock-isometry`, `fock-representation-rules` | as they stand | 5, 10 |
| *sectors*, G12 | `IsRamondCut` (on main), `ramond-one-particle` and `ramond-local-equivalence` (verified on main, merge 9dd6ea5a) | 7, 8 |
| *arcs*, G13 | nothing. `IsFermionModes` with ε = 0 describes one fermion on a space without norm. It would be needed for Virasoro operators on the second summand, which are no part of G16 | – |

## 5. Modules

| # | Module | Content | Rests on | Lean lines, about | Risk |
|---|---|---|---|---|---|
| 1 | `periodic-majorana-ring` | seam, orthonormal sites that span the modes, Fock representation | – | 300 | low |
| 2 | `periodic-ring-energy` | Hamiltonian in modes, `tan(π/8r)`, bounds and limits of the energies | 1 | 250 | low |
| 3 | `ising-chain-majoranas` | relations, pairs, irreducibility, the splitting | – | 250 | low |
| 4 | `ising-chain-vacua` | the two signs, section 2 | 1, 2, 3 | 350 | **medium** |
| 5 | `ising-chain-sectors` | the comparison isometry of one chain | 1, 3, 4 | 250 | low |
| 6 | `critical-ising-chain` | heats and partition functions | 2, 3, 5 | 250 | low |
| 7 | `two-branch-periodic-cut` | `R_a` is orthogonal and onto; sign | G12 | 250 | low |
| 8 | `two-branch-local-equivalence` | section 3, local normality | 7, G12 | 450 | **medium** |
| 9 | `periodic-sampled-fields` | one set of coefficients for both seams | 1, 7 | 350 | medium |
| 10 | `ising-chain-local-limit` | the final theorem of stage 2 | 1, 3, 7, 8, 9 | 450 | medium |
| 11 | `ising-chain-and-net` | the headline theorem, without hypotheses | 6, 10, `two-branch-net` | 60 | none, derived in the statements file |

Stage 1 is 1 to 6, stage 2 is 7 to 11. Three workers: {1, 2}, {3, 4 once 2 is stated}, {7, 9}. Then {5, 6}, {8}, {10, 11}. Nothing waits for another tranche.
Ten new definitions, `db/definitions/ising-chain.toml`. The number of spins is even, `N = 2(k+1)`, only because the rings of G3 have 4r sites.

## 6. Decision points

1. **Statements:** `exists_criticalIsingChain_limit` for stage 1 and the headline `exists_criticalIsingChain_net`. Its limit space is `H ⊕ H`, where `H` is the even part of the Fock space of two branches. The same `H` serves both summands, with two different heats.
2. **Stage 2 in one direction only**, without the converse of section 3. I recommend it as it stands.
3. **Reviews.** There is no upstream row. I propose a normal review for 4, 8, 9 and 10. For 1, 2, 3, 5, 6, 7 and 11, which repeat arguments of G3 or are elementary, I propose a waiver, if each has at most 20 steps.
4. **Left out unless you want it:** the shift of the chain by one spin and its limit, the rotation; that the second representation is not equivalent to the first; Virasoro operators on the second summand; that the heat of the second summand moves the operators `π_I(T)` in time as that of the first moves `T`.

## 7. Words

"The critical Ising spin chain", "its heat converges to that of the even part of two antiperiodic and the even part of two periodic Majorana branches", "a representation of the net on the second summand". Not said: "the Ising conformal field theory", "the spin field", "minimal model", "central charge", and no covariance.

## Appendix: the headline theorem from modules 6, 10 and 12

This proof term was checked by Lean on 2026-12-23 with the other statements as `sorry` (the file `lean/scratch/IsingChainStatements.lean` in commit b11a9ff7 of the branch `t3/ising-chain-statements`). The type is the output of `ising-chain-and-net`.

```lean
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep TwoBranchL2
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  obtain ⟨B, hB, hΩ, hD, -⟩ := exists_twoBranchNet hc hj
  obtain ⟨b, X, X', Y, V, hb, hX, hX', hY, -, -, -, hV, hheat⟩ :=
    exists_criticalIsingChain_limit hc hj
  obtain ⟨π, hπ, hpair, hirr, hlim⟩ := exists_isingChain_localLimit hc hj hB hV
  exact ⟨F, H, _, _, _, _, _, _, c, Ω, j, B, b, X, X', Y, V, π, hc, hj, hV, hX, hX', hY,
    fun t ht ↦ (hheat t ht).1, hB, hΩ, hD, hπ, hirr, hlim,
    fun I J s hIJ T hT ↦ timeTranslate_isingRepresentation hc hj hB hb hX hX' hπ hpair I J s hIJ hT,
    isingRepresentation_not_equivalent hc hj hB hπ hpair⟩
```
