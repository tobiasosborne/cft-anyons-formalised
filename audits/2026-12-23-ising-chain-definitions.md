# G16, Ising chain: independent reading of the nine definitions and ten statements

Reader: Claude Opus 5.6, 2026-12-23, at commit f5f99c12. The definitions and statements were judged before the plan was read.
Files: `S` = `lean/scratch/IsingChainStatements.lean`, `D` = `db/definitions/ising-chain.toml`, `P` = `audits/2026-12-23-ising-chain-plan.md`.

## Result

- **Module 10, `exists_isingChain_localLimit`, is false as stated.** Its hypotheses on `V` do not fix `V`. One more hypothesis repairs it.
- I found no error in the other nine statements. Modules 5 and 9 are true but do not give what 6 and 10 need.
- The nine definitions agree with their words and with their Lean form. None is superfluous.
- Section 2 of the plan is correct up to one unstated choice. In section 3 one step fails at the edge of an arc.

## Findings

### Blocker

**B1. Module 10 is false (S:187-215).** `hV` and `hVγ` speak only about the spin flip symmetry and about products of two Jordan–Wigner operators. They do not say where the vacuum goes.
- Let `V k` be the intended isometry, with `r = k + 1`. Let `h`, `h'` be the basis vectors `(0, r)` and `(1, r)` of the two branches. They lie above all modes of the ring.
- `c h` and `c h'` anticommute with every `c (majoranaRingEmbedding r f)`. So `c h * c h'` commutes with all products of two such fields. It is unitary and maps the even part onto itself.
- Let `V' k` be `V k` followed by `c h * c h'` in both summands. Then `V'` satisfies `hV` and `hVγ`.
- Let `j ω = Ω`. The range of `V' k` is orthogonal to `(ω, 0)`, because `c h' (c h Ω)` has two particles above the ring. So `(V' k)† (ω, 0) = 0` for every `k`.
- Take `T = 1`. The last clause but one asks for `V' k (A k ((V' k)† (ω, 0))) → (ω, 0)`. The left side is 0 for every `A`. Contradiction.
- Repair: add the hypothesis `hVΩ : ∀ k, ∃ ξ₀ ξ₁, j (V k ξ₀).fst = Ω ∧ (V k ξ₀).snd = 0 ∧ (V k ξ₁).fst = 0 ∧ j (V k ξ₁).snd = Ω`. With `hV` and `hVγ` it fixes `V k` up to one phase in each summand. The phases cancel, because each `A k` commutes with the symmetry. I know no counterexample to the repaired statement.

### Major

**M1. Module 5 does not say that the vacua go to the vacua (S:94-104).** The statement is true, but `V'` of B1 satisfies it too. So the energies of module 6 do not follow from it, and module 10 cannot use it.
- Repair: add the clause of B1 to the conclusion of module 5. Add it for all `k` to the conclusion of module 6 (S:121-129), so that the `V` of module 6 can be put into module 10. It would be good to say also that `ξ₀` is the ground state: `isingChainGenerator _ ξ₀ = 0`.
- Module 6 itself is true. There the convergence of the heats with `P.emb = V` forces the vacuum overlap to tend to 1.

**M2. Module 9 does not place the spins in the arc (S:176-177).** It puts the point `x / 4r` of a Majorana site in `I`. The spin of the site is `x / 2`, and its point is `2⌊x/2⌋ / 4r`. For odd `x` this can lie outside `I`.
- Example: 4 spins, arc from 0.26 to 0.65 turns. The Majorana sites are 3, 4, 5, and the only spin is 2. The pair `iγ₃γ₄ = X₁X₂` needs spin 1, at 0.25. It is not in `isingEvenAlgebra`.
- So module 10 cannot use the coefficients of module 9 as they are.
- Repair: add `circleTurnPoint (((x / 2 : ℕ) : ℝ) / (2 * r)) ∈ I` to the support clause. It is true, because one can sample functions with compact support in `I` and take `s r = 0` for small `r`. A detour through a smaller arc and inner continuity would also work.

### Minor

1. **Module 3 has no output for the three pair relations (S:53-69).** Module 10 needs `i γ_{2i} γ_{2i+1} = Z_i`, `i γ_{2i+1} γ_{2i+2} = X_i X_{i+1}` for `i + 1 < n`, and `i γ_{2n-1} γ_0 = -P X_{n-1} X_0`. They are only in a note (D:67). Repair: add them as an output.
2. **Module 1 does not say that the periodic sites span the modes (S:22-34).** Modules 5 and 10 need it. The ring with the seam has `span_majoranaSite`. Repair: add `Submodule.span ℝ (majoranaPeriodicSite r '' Set.Iio (4 * r)) = ⊤`.
3. **Module 2 has no bounds for the periodic mode energies (S:47-49).** `majoranaRingEnergy_bounds` treats only `m + 1/2`. Module 6 needs, for `m ≤ r`, `2/π * m ≤ r/π * 2 sin (2π m / 4r) ≤ m` and the limit `m`. Repair: add this output.
4. **"Spin flip" has two meanings.** `pauli-x` has the term "spin flip at a site" (D:5). The "spin flip" of `ising-even-algebra` (D:77) and `spin-string` (D:30-31) is the product of the `Z_j`. A reader can take "commutes with the spin flip" for "commutes with X_j". Repair: call `pauli-x` "first Pauli operator at a site", or call the symmetry "parity of the chain".
5. **The two main docstrings promise too much (S:108, S:185).** Module 6 treats only even numbers of spins, `N = 2(k+1)`, and does not say so. Module 10 is headed "the local algebras of the chain", but gives one direction only. Repair: say both in the docstrings.
6. **Plan, section 2 (P:48).** "`P` fixes the result" needs a lowest vector that is an eigenvector of `P`. For other vectors the absolute values are not fixed. Repair: choose it so, which is possible because `H` commutes with `P`.

### Nits

1. `Defs/PeriodicMajoranaRing.lean:26-27` says that the momentum π is the imaginary part of the mode `(0, 0)`. The formula and D:92 say minus the imaginary part. The sign decides the parity of the vacuum.
2. `X_{#1}` is already the form of `\RealLin` in `db/notation/haag-duality.toml:7`.
3. The note of `chain-majorana` could say that the odd operators are `-S_j Y_j`. The literature often has `+S_j Y_j`, and so has the older note of `majorana-ring-hamiltonian`.
4. `hr` is superfluous in `majoranaPeriodicSite_add` and in `majoranaRingHamiltonian_periodic_eq`: both hold for `r = 0`.
5. `ramond-local-equivalence` (P:65, P:87) is accepted on the branch `t3/ramond-local`. On `main` its status is still `open`.

## 1. Definitions

| Definition | Verdict |
|---|---|
| `pauli-x` | agree, except the term (minor 4) |
| `pauli-z` | agree |
| `spin-string` | agree. For `m > n` it is the full product |
| `ising-chain-hamiltonian` | agree. For `n = 1` the bond is the scalar 1, for `n = 2` it counts twice, as the note says |
| `ising-chain-generator` | agree. The factor is `r/π` for `n = 2r`. The scalar is the lowest energy, tested for `n ≤ 6` |
| `chain-majorana` | agree. The division is in ℕ and the cast to `ZMod n` comes after it |
| `ising-even-algebra` | agree. Without sites in `S` it is the scalars. The remark "all operators that commute" is right for 4 spins and up to 3 sites |
| `majorana-periodic-site` | agree, except nit 1. For `r = 0` there is no mode |
| `two-branch-periodic-cut` | agree. It is the limit of the periodic site vectors |

## 2. Statements

| # | Statement | Verdict |
|---|---|---|
| 1 | `majoranaPeriodicSite_add`, `re_inner_…`, `exists_isFockRep_…` | true, also for `r = 0`. Minor 2 |
| 2 | `majoranaRingHamiltonian_periodic_eq`, `periodicGroundEnergy_bounds` | true. Minor 3 |
| 3 | `chainMajorana_relations`, `isingChainHamiltonian_apply_eq` | true for every `n ≥ 1`, also odd. Minor 1 |
| 4 | `spinString_vacuum`, `spinString_periodicVacuum` | true |
| 5 | `exists_isingChainEmbedding` | true, too weak: M1 |
| 6 | `exists_criticalIsingChain_limit` | true. Export the vacuum clause: M1 |
| 7 | `exists_isTwoBranchPeriodicCut_iff`, `….exists_eq_smul` | true. Both branches have the same sign, because the one-branch sign depends only on the arc and the cuts |
| 8 | `….exists_twoBranch_periodic_localisation` | true by the argument below, not tested |
| 9 | `exists_tendsto_periodic_sample` | true, too weak: M2. `0 ≤ a` is needed, because sites are natural numbers |
| 10 | `exists_isingChain_localLimit` | **false: B1** |

Lean reads the partition function in S:142-144 as the sum of two series, as intended.

## 3. What the two final statements do not say

- `N` is even.
- A single `X_j` is not treated. So nothing is said about the spin field.
- Module 10 says that every operator of the net is a limit from the chain. It does not say that bounded local operators of the chain have limits. It does not say that a weak limit from `I` with first component `T` has the second component `π I T`. The plan says the latter openly (P:73-75).
- `π` is not said to be inequivalent to the first summand.
- The heat `X'` of the second summand is not connected with `π`: nothing says that it moves the operators `π I T` in time.
- Nothing is said about momentum, rotations or covariance.
- `c`, `Ω`, `j` and `B` are hypotheses. A reader has to combine 6, 10 and two existence theorems. I propose one last corollary with one `V`, like `exists_criticalIsingRing_limit`.

## 4. Interfaces

- 1 to 5 do not suffice for 6. Missing: the vacuum clause (M1), the span (minor 2), the energy bounds (minor 3).
- 5, 7, 8, 9 do not suffice for 10. Missing: the vacuum clause (B1), the spins of the sites (M2), the pair relations of module 3 (minor 1), the span (minor 2).

## 5. The paper arguments of the plan

- **Section 2.** Correct, with minor 6. I checked each step by hand. For the periodic vacuum, `i a_0 a_π G = G` follows from the bonds, and `ψ` has the eigenvalue -1. No new idea is missing.
- **Section 3, seams.** The operators of `I` are products of pairs. The converse, which module 10 uses, fails at the edge (M2).
- **Section 3, local normality.** Correct. The summand `ℂ` is absorbed by applying the absorption, a unitary `h ⊕ ℂ ≅ h`, and the inverse of the absorption. The pairs may be taken in the second branch only. "A larger arc" in step 3 must be an arc that contains the pairs and avoids `a`.
- **Section 3, the converse.** The "ideal argument" works for strong limits with adjoints. For weak limits one also needs Haag duality in the second representation. The plan does not use this.

## Tests

Scripts in `scratch/star/chain/reader/` of the main checkout, written without reading those of the author. `lean_defs.py` copies the Lean definitions literally.

- `test_modules.py`: module 1 for `r ≤ 6`, module 3 for `n = 1..6`, modules 2 and 4 for 2, 4, 6 spins. Errors below 1e-13. The antiperiodic vacuum has the parity +1, the periodic one -1.
- `test_embedding.py`: module 5 for 2 and 4 spins. `V'` satisfies the same relations to 1e-15, and `(V')†` of both vacua is exactly 0. The Fock space is cut to one more mode in each branch.
- `test_heat.py`: spectrum of the chain up to 8 spins against the modes, and the limit trace 5.00498 at `t = 1`. The trace-norm distances, in states of at most 6 particles in the modes `m < 8`, fall to 0.011 in each summand at `r = 32`.
- `test_cut.py`: `IsTwoBranchPeriodicCut` against sampled fields for four arcs, two of them with the point 0, and 19 cuts in all. The errors fall below 3e-5 at `r = 64`. Two cuts differ by exactly ±1.
- `test_window.py`, `test_pairs.py`, `test_even_algebra.py`, `test_signs.py`: pairs across the end of the chain, the pair relations, M2, and the steps of section 2.
- Lean: `S` type-checks. `lean/scratch/ReaderCounterexample.lean` proves without `sorry` that `hV` and `hVγ` survive the change from `V` to `V'` on the full Fock space. It also type-checks the proposed clauses of B1, M2 and minor 1. Git ignores new files in `lean/scratch`. `lean/scratch/ReaderChecks.lean` prints the casts.

## Not checked

- That `(V')†` of the vacuum is 0 is proved here on paper and tested in the cut Fock space, not in Lean.
- Module 8, the irreducibility and the bound `2‖T‖` in module 10 were judged by argument only.
- The repaired statements were not proved. No literature was consulted. `db.py check` was not run.
