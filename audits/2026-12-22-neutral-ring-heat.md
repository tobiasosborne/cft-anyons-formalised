ACCEPT WITH CHANGES

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the design. Object: `modules/neutral-ring-heat/proposal.md` and
`scratch/unit-code/NeutralRingHeat.lean` (the "draft"). Source: cft-anyons `a19ec78`, L41 §§1-2 (`net-vector-lattice.md`),
L57 §4 (`physical-time.md`), and their reviews.

I found no false statement, no contradictory hypotheses and no vacuous output. The equality the proposal calls open holds
exactly in ten small cases and has a short proof sketch (question 3). It is **not proved**. The changes are about use: the
draft defines H only on the neutral ring, over blocks, and gives no band output, while the next modules need the other
punctures, the sites and the band. B1, B3, B4 and B5 change statements and should be settled before interfaces are written.
B2 is a separate module and blocks only its consumers.

All evidence is in [scratch/review-neutral-ring-heat](/home/tobiasosborne/Projects/cft-anyons-formalised/scratch/review-neutral-ring-heat).
None of the draft's 14 statements is proved here.

# Findings

## A

None found.

## B

**B1. H exists only at the neutral puncture.** `unusedAt`, `ringSelector`, `ringHopping`, `ringReturn`, `remainder` and
`hamiltonian` are typed on `RingSpace (𝟙_ (Center C)) (𝟙_ C)`. L42 (4), `lattice-vacuum-limit` and the observable tower need
the same local expression at every puncture. The ruling recorded in `all-puncture-lower-bound` leaves its application to H_k
to this group. *Repair:* define H once, for every half-braiding z, as a sum of one-block and two-block arc operators, and make
the neutral H its value at the unit:

```lean
def siteTerm b K j : tensorPow B 1 ⟶ tensorPow B 1 :=        -- N = n * R
  s^54 • (𝟙 _ - wordGate b 1 1)
    + s^20 • (wordGate b 1 markSite - ((2 * (1 - Z⁻¹) - δ) / N) • 𝟙 _) + wordGate b 1 (programSite K j)
def bondTerm b : tensorPow B 2 ⟶ tensorPow B 2 :=
  s^54 • wordGate b 2 (selectorPair δ) + s^20 • wordGate b 2 hoppingPair
def hamiltonianAt z a' B B' b h K : RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R) :=
  ∑ j, (ringOp a' (arcOp z B B' _ j (siteTerm b K j)) + ringOp a' (arcOp z B B' _ j (bondTerm b)))
```

`hamiltonian_eq_at` in `CheckB.lean` proves in Lean, without `sorry`, that the draft's `hamiltonian` is `hamiltonianAt` at the
unit. So the change costs nothing. The outputs to add are listed under question 2.

**B2. Block ring against site ring.** Everything in the draft lives on N cells of B = Y^{⊗m}. `bank-embedding`, the arc
subalgebras and `angular-collars` live on N·m sites of Y, and m changes with k. The proposed `reassociate` says only that
the regrouping is unitary. *Repair:* one separate module, for every unitary z: conjugation by `blockPowerIso` is a unitary of
ring spaces, carries the block rotation to the m-th power of the site rotation, and carries `arcOp` at block j of S to `arcOp`
at site j·m of the regrouped S. The library has only private lemmas in this direction (`blockBend…` in
`Results/Fusion/RingRotation.lean`).

**B3. The cast in δ and s.** `δ[n * R]` elaborates to `((↑n * ↑R)^2)⁻¹`. `sparse-selector-limit` uses `(↑(n * R)^2)⁻¹`. The type
of `ClockPathChart` depends on δ, so `idle_bridge` rejects the chart that the limit theorem supplies (`CheckA2.lean` fails with
this mismatch). *Repair:* use `((N : ℕ) : ℝ)` in both notations. `CheckA3.lean` passes with it.

**B4. No band output.** L57 §4 (6), hence `lattice-time-width`, needs the low-energy isometry on the ring. The draft has only
heat and evolution, and leaves the band to the consumer, who would repeat the whole plug-in and the unused-sector estimate.
*Repair:* prove the plug-in into `sparse-selector-limit` once on words, and add this output. It elaborates in `CheckD.lean`:

> For ε > 0 there is N₀ such that, for N = nR ≥ N₀, n, R ≥ 2, dⁿ ≤ N, unit copies b and K = K* with ‖K‖ < N, there is an
> isometry W from X = T_N to the ring space with: ran W invariant under H; ‖W P_X E₀ − C‖ ≤ ε; matrix elements of W*HW within
> ε of those of K' on X; and ⟨x, Hx⟩ ≥ (N³⁶/4)‖x‖² on (ran W)^⊥.

**B5. The open equality is hidden in the largest statement.** `transport` packs the isometry, its range, the unused projections,
self-adjointness, commutation, the lower bound and HJ = JH_word into one output. *Repair:* make the matrix-element equality its
own module, purely about finite words with no category: `selector_matrix` below, and its analogues for `markHopping` and for
`blockDiag program`. `transport` then follows from it and `neutral-chart-bridge`.

## C

- **C1.** `clockNorm`, `NeutralSpace`, `idleLetter`, `wordHamiltonian` and `localSpinEntry` are private but occur in public
  definitions or statements. Make them database entries or inline them. `wordHamiltonian` must be public.
- **C2.** Write the unused projection as the library does, `𝟙 − (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C`. The draft's `wordGate b 1 1` carries a
  choice of decidability instance that blocks rewriting. The two are equal (`wordGate_one`, proved in `CheckB.lean`).
- **C3.** Delete the pending copy of the sparse-clock definitions and import the landed ones. The draft still elaborates.
- **C4.** `blockPowerIso`, `letter_count`, `exists_schedule` and `spin_heat_bound` are superseded by the landed interfaces
  `neutral-ring-schedule` and `neutral-spin-heat-bound`. Use their form.
- **C5.** State C_k also in group words, through `flatten` of `neutral-ring-schedule`. `refinement-step` needs it to compare
  C_{k+1} with C_k, and `spin_lift` proves it on the way.

# Answers

## 1. Definitions against L41 §§1-2

All agree. By reading, and by a literal transcription in `clock.py` where marked (c).

| Item | Result |
|---|---|
| δ, s, Z, b₀ | δ = N⁻², s = N², Z = 1 + (2N−1)δ², b₀ = 2(1−Z⁻¹), as in L41. Only the cast is unhelpful (B3). |
| Mark cost and bias | `markSite` carries 2 − N⁻² and `remainder` subtracts b₀ − N⁻². Together this is the diagonal 2c − (c−1)/N² of `mark-hopping` minus b₀, for c marks (c). |
| Hop sign | Minus the idle hop and its adjoint, phase one. On the one-mark kernel G compresses to 2 − (T+T*)/Z (c). |
| Penalty | K' = E₀KE₀* + N(P_X − E₀E₀*) on X, zero off X (c). |
| Matrix index | The first index p is the input and q the output, in `wordGate`, `programSite`, `localSpinEntry` (c, with complex non-symmetric entries). `selectorPair` has the opposite reading, which is harmless because it is real symmetric. |
| Readout | The entry at site t from x to y is (Z/δ²)⟨S^j y, K' S^j x⟩, j = t+1. On the kernel, B compresses to 1 ⊗ K' in **physical** order for non-cyclic complex K, error below 10⁻¹⁵ (c). The sign of the shift is right. |
| Shift | S and `IsBinShift` move letter i to i+1. `ZMod.finEquiv` preserves this. U^R C = C S (c). |
| Zero extension | All three clock gates vanish off the letter code. Only the scalars and the unused projections act there. |
| Unused sector | One projection per block, coefficient one inside C, so weight s⁵⁴. C ≥ ΣP_j at N = 2 (c). |

## 2. Locality of `hamiltonian`

Not in a usable form. The locality is visible in the definition, but only at the neutral puncture and split over four sums.
Missing, after `hamiltonianAt` of B1:

1. `hamiltonian_eq_at` (proved in `CheckB.lean`).
2. For every unitary z: `hamiltonianAt z` is self-adjoint, commutes with every P_j, satisfies C ≥ ΣP_j, and has remainder norm
   at most 8N s²⁰ + 4N⁶.
3. The family z ↦ `hamiltonianAt z` is a self-adjoint element of `naturalFamilyAlgebra`.
4. The word matrix on code vectors does not depend on z, so `all-puncture-lower-bound` applies. State the resulting lower
   bound for H_k uniformly in z and k. Its exact constant is open here: I did not carry out this application.

A period-one form on groups of R blocks is not needed. `period` at the neutral ring, and its analogue at z, suffices.

## 3. The local selector equals the word-space selector

**True in every case computed, in general sketched, not proved.** With J the word map, C_ring J = J C_word, G_ring J = J G_word
and B_ring J = J B_word hold to within 9·10⁻¹⁶ on *all* decorated words, for
(n,R,d) = (2,1,1), (1,2,1), (2,1,2), (1,2,2) at N = 2; (3,1,1), (1,3,1), (3,1,2), (1,3,2) at N = 3; (2,2,1), (2,2,2) at N = 4.
The site space has extra unused copies. K is complex and also non-cyclic. In the largest case 2,310,925 of 2,313,441 words are
illegal. Seam pairs are included: leaving out the bond (N−1, 0) changes the result by 1, so the test sees it. At N = 2 the bonds
(0,1) and (1,0) are different and both are needed.

**The missing lemma.** It elaborates in `CheckC.lean` with `sorry`. `u` is the input.

```lean
open Classical in
theorem selector_matrix {n R : ℕ} {V : Type*} [Fintype V] (h : 2 ≤ n * R) (δ : ℝ)
    (u w : Fin (n * R) → Letter n R V) :
    ⟪(PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1) : Words n R V),
      clockSelector δ (F := UnitChart.Fibre n R V) (M := fun e ↦ UnitChart.Fibre n R V e.src)
        (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ UnitChart.pairMap e.1.2.1)
        (PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1))⟫_ℂ =
    ∑ j, if ∀ i, i ≠ j → i ≠ finRotate (n * R) j → u i = w i then
      selectorPair δ ![u j, u (finRotate (n * R) j)] ![w j, w (finRotate (n * R) j)] else 0
```

*Sketch.*
1. The violation count of a word is the sum over j of the indicator that (w_j, w_{j+1}) is not adjacent. This is the
   diagonal part of `selectorPair`, summed over bonds.
2. A move edge is a triple (v, j, b) with a move of the pair (v_j, v_{j+1}) to b. Expand the inner product of the two move rows
   in the basis x of the fibre of the source. The coordinate at x of the row on a decorated word y is 1 if y has the target
   letters, the payloads of x outside {j, j+1} and the same concatenated pair data, minus the source weight if y = x.
3. The pair (edge, x) is the same as (j, decorated letters outside the pair, decorated source pair, b). Source and target agree
   outside {j, j+1}. The sum over the outside letters therefore keeps one term, the common outside of u and w, and gives the
   indicator.
4. What remains is the sum over source pairs and b in `selectorPair`. The coefficients are real, so the order of the indices and
   the star do not matter. The step needs j ≠ j+1, that is N ≥ 2.
5. `neutral-chart-bridge` (gate clause with c = 0), summed over j, carries the equality to the ring.

The hopping (`HopEdge`) and the program (`blockDiag`) follow the same pattern. Both analogues are also required.

## 4. The 14 statements

The hypotheses come from the source: N > ‖K‖ from L41, N > c_k from L57, dⁿ ≤ N and R ≥ 2 from the clock and the code, the
logarithmic block bound only for heat, `NetDynamics` only for heat. "Fits" means: by reading, follows the source and I see no obstruction.

| Statement | Judgement |
|---|---|
| `blockPowerIso_isUnitary` | Fits. Too weak for the site ring (B2). |
| `letter_count` | Fits. 39 ≤ 256 at n = R = d = 2. |
| `exists_schedule` | Fits. Needs 2 ≤ n₀; see question 5. |
| `transport` | Agrees with the computations. Split (B5), and state the parts without J at every z (B1). |
| `period` | Agrees with the computations. It fails for non-cyclic K, and U alone does not commute, so both hypotheses matter. |
| `idle_bridge` | Applies to the output of verified `sparse_chart` (`CheckA.lean`), but not to the limit's δ (B3). |
| `idle_rotation` | Agrees with the computations. |
| `unused_heat` | Fits. At N = 4, ‖X‖ = 9.5·10²⁴ against the bound 3.9·10²⁵. State the first two clauses at every z. |
| `unused_tail` | Fits: log dim grows like N log N, against N¹⁰⁸. |
| `spin_heat_bound` | Fits. Superseded (C4). |
| `spin_arc_of_support` | Fits, including r = 0. |
| `spin_lift` | Intertwining exact for A and A*, all r < n, all j, wrapped windows included, in the cases run. The norm bound covers every unitary puncture. |
| `heat` | Fits L41 (2). The threshold N + log(2 + dim) ≤ N² holds eventually because N_k ≥ n_k → ∞. |
| `evolution` | Fits L41 (2), sign included. For T₀ < 0 it is trivially true. |

- `lattice-vacuum-limit`: heat, evolution, period and spin lift are strong enough at the neutral ring. It also needs B1, and B2
  where it meets site algebras.
- `lattice-time-width`: not strong enough without B4. With the band output what remains is L57's own work: the repadded tower
  with c' ≥ n², and the last polar step.
- Unproved plug-in: that every hypothesis of `sparse-selector-limit` follows from the draft's hypotheses was checked by reading only.

## 5. One instance of all hypotheses

- **Category.** Hilb, trivial braiding, standard solutions of finite-dimensional spaces, site 1 ⊕ 1.
- **Net side.** H = ℂ², all local algebras scalar, trivial rotations, vacuum e₀, X = diag(1, e⁻¹). Scalar lifts, no layers.
- **Tower.** n_k = 2^{k+1}, d_k = 2, c_k = 4^k, P_k = 1, T e₀ = |0…0⟩, T e₁ = |1…1⟩, K_k = T diag(0,1) T* + c_k(1 − TT*), pair
  isometry a ↦ (a,a).
- **Smallest stage.** n = 2, R = 2, N = 4 = dⁿ, ‖K‖ = 1 < 4, c₀ = 1 < 4. There are 39 decorated letters, so m = 6 gives 64 ≥ 39 copies.

K₀ has spectrum {0, 1} and X is not scalar. The matrix fields hold with error 0 for k = 0, 1, 2 (`instance.txt`). The complement
term dⁿe^{−tc} tends to 0 (at t = 0.1 it first rises to about 109, then falls below 10⁻²⁵ at k = 5). I checked the net-side fields by
reading. "Smallest" is within the constraints n, R ≥ 2 and dⁿ ≤ N with d = 2; I did not prove minimality. The instance is **not built
in Lean**. The library's own example tower has n₀ = 1 and violates `2 ≤ T.n 0` unless shifted by one stage.

## 6. Split

The proposed order is acyclic. `neutral-ring-clock` is too large for one sitting, and so is `neutral-ring-heat` with the band. Proposed:

| Module | Content | Rests on |
|---|---|---|
| `neutral-ring-schedule`, `neutral-spin-heat-bound` | As landed | – |
| 1. `clock-word-matrix` | Selector, hopping and program matrices (question 3). No category. | landed definitions |
| 2. `ring-clock-local` | `hamiltonianAt`; clauses 1 and 2 of question 2 | landed ring modules |
| 3. `ring-clock-transport` | J isometry, range, HJ = JH_word, `period` | 1, 2 |
| 4. `neutral-ring-idle` | `idle_bridge`, `idle_rotation`, group words | landed; not on 1-3 |
| 5. `neutral-ring-unused` | Lower bound, heat inequality, tail | 2, 3, schedule |
| 6. `sparse-word-limit` | One plug-in into `sparse-selector-limit`: heat, evolution, band on words | schedule, spin-heat-bound |
| 7. `neutral-ring-heat` | Heat, evolution, band on the ring | 3-6 |
| 8. `neutral-ring-spin-action` | `spin_arc_of_support`, `spin_lift` | 4 |
| 9. `ring-clock-family` | Clauses 3 and 4 of question 2 | 1, 2 |
| 10. `block-site-ring` | B2 | landed ring modules |

Modules 1, 2, 4, 6 and 10 can start in parallel. Modules 1 and 6 carry the most work. If 6 is too long, split off the threshold arithmetic.

## 7. Conventions a later module must respect

1. Composition is diagrammatic. In a gate matrix the first index is the input.
2. The first tensor factor is cell 0. Bond j joins cells j and j+1, and bond N−1 is the seam. N ≥ 2 always.
3. U is the right shift by one **block**. S moves letter i to i+1. The matching relation is U^R C = C S.
4. A final head at site t belongs to the mark t+1. Its data are read in physical order.
5. The spin word sits at offset zero: bin i at block iR, blanks elsewhere. The mark is B₁⁰ and every other idle letter is R, also when
   the mark sits on a group's first block.
6. Clock gates are zero off the letter code. The unused penalty is separate, one per block, with weight s⁵⁴.
7. K enters only as `programOnData`: zero off X, energy N on X off the code. Padding inside the spin space is c_k, a different number.
8. δ and s contain the cast of the natural number n·R.
9. Energies are not shifted: b₀ is already subtracted, and H is the operator of L41.
10. `blockPowerIso` ends in Y^{⊗(N·m)}, in this order. Site positions are block positions times m.
11. At other punctures H means the sum of arc operators, never a transported neutral operator.
12. L57 uses a repadded tower, c' ≥ n². It is not the tower of the heat statement.

# What was checked

- **Lean, no `sorry` in the item:** `hamiltonian_eq_at`, `wordGate_one` (`CheckB.lean`, standard axioms only); the trace form of the unit
  is 1, so J is an instance of `neutral-chart-bridge` (`CheckC.lean`); `idle_bridge` accepts the verified chart (`CheckA.lean`,
  `CheckA3.lean`) and rejects the other cast (`CheckA2.lean`). `idle_bridge` itself is assumed there.
- **Lean, elaboration only:** the draft; the draft on the landed definitions; `selector_matrix`; `band`.
- **Computation, in Hilb, floating point:** question 3; commutation, self-adjointness and period; C ≥ ΣP_j at N = 2 only; ‖X‖ at N = 4; the kernel
  compressions; the spin lift; the matrix fields of the instance. Hilb has trivial half-braidings, so nontrivial punctures were not computed.
- **Reading only:** agreement with L41 and L57, traceability, plug-in hypotheses, asymptotics, acyclicity, net-side fields of the instance.
- **Not checked:** proofs of the 14 statements; heat convergence numerically (s⁵⁴ is out of range for doubles); the lower bound for H_k
  at nontrivial punctures; the instance in Lean; the texts of L7, L8 and L10.
- `ker_2_2_1.txt`, `ker_2_3_2.txt` and `ker_3_1_2.txt` contain a line on the smallest norm over non-sparse data. That line came from a faulty check.
  Ignore it; `test_nullity.py` replaces it.
