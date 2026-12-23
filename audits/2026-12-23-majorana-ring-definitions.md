# Definitions of the critical Ising ring (G3): independent reading

Reader: Claude Opus 5.6, 2026-12-23, without the author's context. I read definitions and statements, not proofs (they are `sorry` on purpose).

- **Read.** Branch `t3/majorana-ring` at 9e6c2239: `Defs/MajoranaRing.lean`, `Defs/TwoBranchSpace.lean`, `scratch/RingStatements.lean`; `db/definitions/majorana-ring.toml`, `db/notation/majorana-ring.toml` and the eight interfaces at 157a4889;
  upstream `research/ising-limit.md` (F5) with its review; G3 in the study and in the brief of the goals. Some interfaces were edited while I read (proofs, inputs, status). I compared them again: no output type changed.
- **"Lean"** below means: elaborated or proved in a scratch file on that branch (since removed). **"Numbers"** means my own floating-point scripts; they prove nothing. Everything else is a paper argument.

## Verdict

**All 10 definitions and 10 macros: accept** (the file has ten entries, the task said 11). Phases, normalisations, seam, second branch, conjugation, orientation, the factor n/4π and the junk values are right, and sites in an arc converge to fields in the same arc.

**All 19 outputs of the eight interfaces: accept.** I found none that is false or vacuous. One has a quantifier order that differs from its text (finding 2).

**The derived theorem `exists_criticalIsingRing_limit`: change** (finding 1, major). It is true if the lemmas are, but it does not say what the limit heat is, nor how the ring is embedded. The missing clauses follow from the statements that are already there. No blocker.

| Entry / declaration | Verdict |
|---|---|
| `two-branch-one-particle`, `TwoBranchL2` | accept |
| `two-branch-space`, `twoBranchSpace` | accept; nit 5b |
| `two-branch-basis`, `twoBranchBasisVector` | accept; nit 5d |
| `majorana-ring-modes`, `MajoranaRingModes` | accept |
| `majorana-ring-site`, `majoranaSite` | accept; nit 5a |
| `majorana-ring-sites-in`, `majoranaSitesIn` | accept |
| `majorana-ring-hamiltonian`, `majoranaRingHamiltonian` | accept; nit 5c |
| `majorana-ring-ground-energy`, `majoranaRingGroundEnergy` | accept |
| `majorana-ring-embedding`, `majoranaRingEmbedding` | accept |
| `majorana-ring-generator`, `majoranaRingGenerator` | accept |
| `two-branch-space.{mono, arc_compl, standard}` | accept |
| `two-branch-net.net` | accept |
| `majorana-ring.{seam, orthonormal, span, rotation, fock}` | accept |
| `fock-isometry.{isometry, even, finite, basis}` | accept |
| `majorana-ring-energy.{hamiltonian, bounds}` | accept |
| `majorana-ring-heat.heat` | accept; order of quantifiers, finding 2 |
| `sampled-fields.dense` | accept |
| `majorana-ring-net.{limits, weak}` | accept |
| `exists_criticalIsingRing_limit` (scratch) | **change**, findings 1, 3, 4 |

## Findings

**1. Major. `lean/scratch/RingStatements.lean`, `exists_criticalIsingRing_limit`: the limit is not identified.** The proof throws away what the lemmas give (`obtain ⟨X, -, -, -, -, -, -, hX⟩`, `⟨B, hB, -, hD, -, -, hN⟩`, `.2` of `hX`). What is left says less than G3:

- *The heat.* `X : H →L[ℂ] H` occurs only in `P.limitHeat = X ^ t`. Nothing says that it is the heat of the two branches, with the energies m + 1/2 and the vacuum as its only fixed vector. G3 (b) says "to the heat of the even Fock space over a right- and a left-moving branch".
- *The embedding.* `V r` is just some isometry. That it is the second quantisation of `majoranaRingEmbedding r` is not said, so the convergence of the lattice fields to the fields c(f) is invisible. The clauses that remain do not change if every `V r` is followed by a unitary W with W B(I) W* = B(I) for all I, and X by W X W*.
- *The ground state.* `B.vacuum` is not tied to Ω, and nothing says that `V r` maps the vacuum of the ring to it.
- *Whole parts.* The spectrum (a), the uniform bound on the heat traces (first half of b) and "every bounded weak limit from I lies in B(I)" (second half of c) are missing. The last two can be derived from the clauses that are there, but a reader has to do it.

*Repair.* Add the clauses below. **Lean:** the theorem with all of them follows from the same `sorry` statements by the same proof, with the discarded parts kept and `majoranaRingHamiltonian_eq` and `mem_twoBranch_of_weakLimit` applied at the end. No new lemma is needed.

```lean
-- U : ∀ r, F' r →ₗᵢ[ℂ] F joins the existential data
(∀ r, U r (Ω' r) = Ω) ∧ (∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x)) ∧
(∀ r x, j (V r x) = U r (j' r x)) ∧
(∀ r, 0 < r → majoranaRingHamiltonian (4 * r) (γ r) = (majoranaRingGroundEnergy (4 * r) : ℂ) • 1 +
  ∑ p : Fin 2 × Fin r, (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ) •
    (fieldCreation (c' r) (EuclideanSpace.single p 1) *
      fieldAnnihilation (c' r) (EuclideanSpace.single p 1))) ∧
j B.vacuum = Ω ∧ B.HasCyclicSeparatingVacuum ∧ B.IsInnerContinuous ∧
0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X ∧ (∀ ξ, X ξ = ξ ↔ ∃ z : ℂ, j ξ = z • Ω) ∧
(∀ s : ℝ, …the clause on stripUnitary X s of exists_majoranaRingHeat…) ∧
(∀ t, 0 < t → (∃ C : NNReal, ∀ r, extendedTraceNorm (…) ≤ C) ∧ ∃ P : HeatLimit …) ∧
…the statement of mem_twoBranch_of_weakLimit with B.algebras I…
```

If this is too long for one theorem, bundle the data (c', Ω', j', c, Ω, j, U, V) in one structure of the module. The clauses on X, U and `B.vacuum` must stay visible in any case.

**2. Minor. `modules/majorana-ring-heat/module.toml`, output `heat`: X may depend on the rings in Lean, not in the text.** The text says "there is X such that … (iii) for every r let (c_r, Ω_r) be …". In Lean `F' K c' Ω' j'` are arguments of the theorem, outside `∃ X`; only `hc' hj' U V` stand inside.
Nothing false follows: 0 ≤ X, injectivity and clause (ii) fix X, because `stripUnitary X s` = X^{-is} for all s determines X. *Repair,* before Lean rests on it: move `∀ {F' K : ℕ → Type _} … {c'} {Ω'} {j'}` inside the existential, as `fock-isometry.basis` does with `H`; or say in the notes that (i) and (ii) determine X.

**3. Minor. The same theorem, hypothesis `hseam : ∀ r, γ r (4 * r) = -γ r 0`: a condition at r = 0 that nobody wants.** There it reads γ_0 = −γ_0, so `γ 0 0 = 0` (Lean), although the ring with r = 0 has no site and nothing else restricts `γ 0 0`. The hypothesis can be satisfied, so the theorem is not vacuous, but a natural family, say one with γ_x² = 1 for all x, is excluded.
*Repair:* `∀ r, 0 < r → γ r (4 * r) = -γ r 0`. `sum_seam` and the theorem go through with it (Lean).

**4. Minor. Words.** The docstring of the theorem is "headline". It should say: the limit is *the even part of the vacuum sector of two Majorana branches*; no spin field, no Ramond sector, no covariance, no maps between rings of different size.
It should also say what the lattice side is: the ring with γ_n = −γ_0 on its even part, which is the periodic Ising chain on the sector where the product of all Z_j is 1. The odd sector has the other seam and is not treated.
The title of `majorana-ring-heat` ("to the heat of two Majorana branches") should read "to the heat of the even part of two Majorana branches": with the odd states the trace would be another number.
All other titles and notes are honest; `two-branch-net` says in so many words that it is not the Ising conformal field theory.

**5. Nits.**
- (a) `majorana-ring-site`, notes: the formula γ_x = √(2/n) Σ_k e^{ikx} c_k stands in §3 (proof of F5.1) of the source, not in §1.
- (b) `two-branch-space`, statement: `\bar x` where the database has the macro `\conj`. The checker forbids `\bar` in the proofs of the modules.
- (c) `majorana-ring-hamiltonian`, notes: the chain −½ Σ(2 − Z_j − X_jX_{j+1}) has the signs of Z and XX opposite to the usual ones. Add: the number of spins 2r is even, so a product of one-site rotations gives −½ Σ(2 + Z_j + X_jX_{j+1}) and keeps the sector (numbers: same spectrum on the even sector for n = 4, 8, 12).
- (d) `two-branch-basis` says "orthonormal basis"; the Lean file proves orthonormality only. Density is needed for `majorana-ring-heat` and can be proved there.
- (e) There is no interface yet for the derived theorem. It needs one with the clauses of finding 1 before the statement check.

## 1. Definitions against the database and the source

**Text against Lean.** The Lean text agrees with `lean_form` for all entries, and the conclusions of the 19 outputs agree with the scratch file (compared by script). With all coercions printed (Lean): `x / (4 * r)` in `majoranaSitesIn`, `n / 2` and `π / n` in the ground energy and all exponents are divisions in ℝ or ℂ, not in ℕ, and `p.2 : Fin r` enters by its value.

**The site vector.** The source has γ_x = √(2/n) Σ_k e^{ikx} c_k over all k with e^{ikn} = −1, c_{−k} = c_k*, and c_k kills the vacuum for 0 < k < π. So the creation part is √(2/n) Σ_{0<k<π} e^{−ikx} c_k*.
With c(f) = a*(f) + a(f), a* linear, the vector of γ_x has the entry √(2/n) e^{−ikx}. For k = π − 2π(m+½)/n that is (−1)^x e^{+2πi(m+½)x/n}. Both agree with the definition.

| Checked with matrices, n = 4, 8, 12 | Error |
|---|---|
| Re⟨v_x, v_y⟩ = δ_xy, v_{x+n} = −v_x (also beyond one turn), real rank 4r | 4·10⁻¹⁵ |
| ρ v_x = v_{x+1} with the eigenvalues of `rotation` | 3·10⁻¹⁵ |
| c defined by c(v_x) = γ_x (Jordan–Wigner): c(f)² = ‖f‖², exactly one vacuum | 2·10⁻¹⁵ |
| H_n = E_n + Σ 2 sin k a*a on all 2^{n/2} states; the vacuum is the ground state, E_n = −n/2 − 1/sin(π/n) | 2·10⁻¹⁵ |
| Vacuum in the sector Z_0…Z_{n/2−1} = 1; there H_n is the periodic Ising chain, on the odd sector it is not | exact |
| Control, γ_n = +γ_0: lowest energy −n/2 − cot(π/n), twice degenerate | 10⁻¹⁴ |
| Control, conjugated site vectors: the "vacuum" has the **highest** energy | as expected |

So the sign in the exponent is the one that gives positive energy, and the seam is the one of the even sector.

**The two branches.** With F = e^{πit} f real and antiperiodic, the vector of `majorana-vector` is x_m = √2 ∫ e^{+2πi(m+½)t} F(t) dt. The lattice vector n^{−1/2} Σ_x (g_0(x/n) + (−1)^x g_1(x/n)) v_x has

- at (0,m): √2 times a Riemann sum of e^{−2πi(m+½)t} g_0, plus an alternating sum that vanishes in the limit. This is the **conjugate** of the vector of g_0;
- at (1,m): √2 times a Riemann sum of e^{+2πi(m+½)t} g_1, plus an alternating sum. This is the vector of g_1 itself.

That is `twoBranchSpace`: conjugate in branch 0, none in branch 1, with the factor √2 right. It also agrees with the basis projection Π of F5.6 (creators at positive frequencies on branch 0 and at negative ones on branch π).
Multiplying the entries m by e^{is(m+½)} moves g_1 by +s/2π and g_0 by −s/2π, as the note says; the lattice shift ρ moves both by +1/n.

**The same arc.** `majoranaSitesIn` uses `circleTurnPoint (x/n)` and `majoranaSpace` uses `circleTurnPoint` lifted to ℝ/ℤ, so it is one coordinate and no orientation can enter. Proper arcs are open and `I.compl` is the interior of the complement, so the sites of the two are disjoint; a site on an end point belongs to neither.
Representatives 0 ≤ x < n mean that g is taken on [0,1); for an arc through the turn 0 its sign change there is the seam. Numbers for `dense` with smooth functions, distance of w_r g_r from the limit in the whole norm:

| Arc in turns | n = 64 | n = 256 | n = 1024 | x not conjugated | branches exchanged |
|---|---|---|---|---|---|
| (0.1, 0.4) | 1.2·10⁻² | 7.3·10⁻⁵ | 1.5·10⁻⁸ | 0.38 | 0.54 |
| (−0.2, 0.15), through the seam | 9.3·10⁻³ | 3.9·10⁻⁵ | 4.4·10⁻⁹ | 0.53 | 0.43 |
| (0.3, 1.2) | 5.1·10⁻⁴ | 2.6·10⁻⁷ | 2·10⁻¹³ | 0.58 | 0.97 |

The last two columns are controls; they do not tend to zero. In the other direction (paper): limits of lattice vectors of I are really orthogonal to the limits of those of I′, so they lie in 𝒱(I′)^⊥ = 𝒱(I).

**The factor.** r/π = n/4π, and (n/4π)·2 sin(2π(m+½)/n) → m + ½. With L = 2π the spacing is 2π/n and the velocity 2.

**Junk values.** r = 0: no mode, no site, `majoranaSitesIn 0 S = ∅`, ground energy 0 and `majoranaRingGenerator 0 c j = 0` (Lean), so the heat is 1 on a space of dimension one. This is a harmless first stage. x ≥ n: v_x = ±v_{x mod n} with the right sign. The ground energy at n = 1 is −1/2 and is never used.

## 2. The statements, one by one

- **`two-branch-space`.** Conjugation is a real-linear isometry, the real part of the inner product adds over the branches, and conj maps iK to iK. So duality and standardness pass from one branch to two.
- **`two-branch-net.net`.** True: `even-duality` for the standard subspace of I; three really orthonormal vectors for noncommutativity; a common arc for two compactly inside for inner continuity. Finite analogue (numbers, n = 8, one arc of each length from 1 to 7 sites, six of them through the seam): on the even part the commutant of the even algebra of the arc has the dimension of the even algebra of the other sites.
  It contains that algebra, so the two are equal. This includes arcs with an even number of sites, where the lattice algebra has a centre.
- **`majorana-ring.fock`.** True for r ≥ 1: the 4r generators give a full matrix algebra, so an irreducible family lives on dimension 2^{2r}. For r = 0 irreducibility makes F one-dimensional, and c = 0 with any unit vector is a Fock representation. `Nontrivial F` is needed there.
- **`fock-isometry`.** True, also when h is not complete. The words of creators of the ring n = 4 go to those of n = 8 by an isometry that intertwines the fields (numbers, 2·10⁻¹⁵). `even` needs no Fock hypothesis, and asks for none.
- **`majorana-ring-energy.bounds`.** With θ = π(m+½)/2r ∈ (0, π/2) these are 2θ/π ≤ sin θ ≤ θ and θ − sin θ ≤ θ³/6. π²/24r² is 2π²/3n² of the source. Numbers for all m < r < 200.
- **`majorana-ring-heat.heat`.** True. All operators are diagonal in the words of occupied modes. The trace norm of the difference is Σ|e^{−tE_r} − e^{−tE}| over the labels of the ring plus Σ e^{−tE} outside. Clause (ii) has the right sign, since `stripUnitary X s` = e^{isE} for X = e^{−E}.

  | t | n = 64 | n = 256 | n = 1024 | n = 4096 | limit trace | bound for all n |
  |---|---|---|---|---|---|---|
  | 1 | 5.1·10⁻² | 2.8·10⁻³ | 1.7·10⁻⁴ | 1.1·10⁻⁵ | 2.52036 | 6.456 |
  | 0.5 | 2.8 | 0.12 | 7.5·10⁻³ | 4.7·10⁻⁴ | 13.144 | 86.60 |

  The columns n = … are the trace norms of the difference. The numbers in the notes of the module are right.
- **`sampled-fields.dense`.** True, see §1. If I contains no site at a small r, then g_r = 0 is allowed and nothing is lost.
- **`majorana-ring-net.limits`.** True in both directions. The factor 2 suffices (T = T₁ + iT₂, Kaplansky for each), and the bound can hold for *all* r, since A_r = 0 is allowed at the first stages. T = 0 is no exception. From right to left only commutation with the lattice algebra of I′ and Haag duality are used.
- **`majorana-ring-net.weak`.** True for every filter `l ≤ atTop`: V_r P_r V_r* → P strongly with adjoints for the even words of I′, because V_r V_r* → 1, so the weak limit commutes with P. Boundedness is needed and is assumed.

**Not vacuous.** Fock representations and even parts exist for every Hilbert space (`fock-representation-exists`), irreducible families γ exist for every r, and U and V exist by `fock-isometry`. The hypotheses of all conditional statements can be met at once, and the derived theorem does so.

## 3. The derived theorem against G3

| G3 | In the theorem now | With the repair |
|---|---|---|
| hypotheses on the γ_x, 4 ∣ n, seam | yes; irreducibility in place of "on the Fock space", which is more general | r = 0 left out of the seam |
| (a) spectrum, label by label | no | formula for H_n; the bounds for one mode are `majorana-ring-energy.bounds` |
| (b) sup Tr e^{−tK_n} < ∞ | no | yes |
| (b) trace norm, all t > 0, all n ∈ 4ℕ | yes | yes |
| (b) the limit is the heat of two branches | **no** | yes |
| (c) B(I) = limits of the lattice algebras | yes | yes, with the embedding named |
| (c) bounded weak limits from I lie in B(I) | no | yes |
| (d) Haag dual, not commutative | yes | yes |
| ground state goes to the vacuum | no | yes |

**Still not said after the repair,** and not asked for by G3: rotations of the limit and the momentum of the two branches (F5.5 item 3), real time on the lattice, the convergence of the single eigenvalues, products of arcs, the odd sector, the Ramond sector, the comparison with the Temperley–Lieb ring, and the hypotheses of L83 for the ring (the joining module).
The words "right- and left-moving" rest on the clause for `stripUnitary` together with `two-branch-space`; a docstring should point to both.

## 4. How I checked

- Matrices for n = 4, 8, 12: Jordan–Wigner operators, the field c built from the Lean formula of the site vectors, the vacuum as the kernel of the number operator, H_n on all states, both seams, spin chain on both sectors.
- One-particle vectors on a grid of 2¹⁴ points with 400 modes, three arcs, n = 16 to 1024, with controls for the conjugation and the exchange of the branches.
- Commutants on the even part for n = 8 by linear algebra. Traces and trace norms from the product formula with 4000 modes for each branch.
- Lean: coercions printed; junk values; `majoranaRingEmbedding 3` maps the mode (1,2) to the basis vector (1,2); axioms of the two constructed objects are `propext, Classical.choice, Quot.sound`; the stronger theorem of finding 1 with the hypothesis of finding 3 compiles from the same `sorry` statements.
- Not checked: any proof, prose or Lamport file of the eight modules.
