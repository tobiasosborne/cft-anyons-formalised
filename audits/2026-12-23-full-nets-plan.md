# G22. Full conformal field theories in the usual definition: plan

Orchestrator *law*, Claude Opus 5.6, 2026-12-23. A study with a proof on paper. Nothing is verified in Lean, no interface is written and no prover has started.

Read by the advisor, who recomputed steps 1 to 9, found no error and approved the plan on 2026-12-23. The definitions are approved subject to the fresh reader
(Claude Opus 5.6, xhigh), whose report is `audits/2026-12-23-full-nets-review.md`. The reader found
no blocker and no major. Their three minors and the nits are entered below; the finding numbers in brackets refer to that report.

**Verdict.** The full case can be brought to the form of the chiral one, by a direct proof with bounded operators. Finite two-interval
index is the only clause on the time-zero net that has to be assumed. Given it, all others follow from the definition of a full net, unique vacuum, diffeomorphism covariance and trace-class heat.

> **Target.** Let A be a local conformal net on the cylinder (Möbius covariance for both light rays, positive energy, unique vacuum, diffeomorphism
> covariance) with trace-class e^{−β(L₀+L̄₀)} for all β > 0, whose time-zero net has finite index for one pair of arcs. Then A has the lattice
> clauses on every unit site, and the time translates of the time-zero algebras generate all double-cone algebras.

No assumption on the chiral parts is made: not that they are rational, and not that A is a finite extension of their product.
The proof does not use parity. The sectors of A are not compared with Z(C), as before.

**The one point that differs from G15.** For the wedge W = {a_L > 0, a_R < 0} use the *Lorentz boosts*, not the dilations of the time-zero circle. Under the boosts the
translations of both light rays extend into the same strip. Under the dilations the two rays extend into opposite strips, and the argument of G15 fails.

## 1. The usual definition (question 1)

Read: Kawahigashi and Longo, arXiv:math-ph/0304022v1 (`refs/full-cft/`), §2, pp. 5–10. Brunetti, Guido and Longo, arXiv:funct-an/9302008v1
(`refs/brunetti-guido-longo/`), §§1–2, pp. 11–16. Rehren's papers, their references [47] to [49], were not read.

| Clause | Kawahigashi and Longo | Here (`MobiusCylinderNet`) |
|---|---|---|
| Regions | double cones I₊ × I₋ of Minkowski space M, light-ray coordinates t ± x (p. 5) | double cones of the cylinder, `cylinder-net` |
| Isotony, locality | p. 6 | the same, on the cylinder |
| Group | the product of two covers of PSL(2,ℝ), acting locally on M (p. 6) | pairs of lifted Möbius maps, acting on the cylinder |
| Spatial 2π rotation | acts trivially, Proposition 2.1 (p. 6), "a particular case of the conformal spin-statistics theorem" | a field, `deck` |
| Extension to the cylinder | "the net A extends uniquely to a G-covariant net of E" (p. 7), with reference to Brunetti, Guido, Longo, Prop. 1.10, p. 13 | the definition starts there |
| Energy | the time translations of M have a positive generator (p. 6) | the same, as a contractive extension (`upper-extension`) |
| Vacuum | invariant and cyclic (p. 6). Unique if and only if A is irreducible, Prop. 2.2 (v), p. 7; from there on nets are irreducible | cyclic is a field, `HasUniqueVacuum` a predicate |
| Conformal | U extends to a projective representation of Conf(E), and U(g) commutes with A(O) if g is the identity on O (p. 8) | `IsDiffeomorphismCovariant`, with continuity along smooth families, as for chiral nets |

*What differs.* (a) Our nets live on the cylinder from the start. The step from M to the cylinder is cited, not proved. (b) `deck` is a hypothesis for us and
a proposition for them. (c) Strong continuity is written out. (d) They ask triviality only for g in Diff(ℝ) × Diff(ℝ); we ask it for all pairs of lifts.
On paper (d) is no extra assumption: a conjugation with shifts puts the points ±π into the cone, and the source's condition gives ours (reader's remark).

*A remark on the source.* Haag duality on the cylinder is Prop. 2.2 (ii), p. 7, with reference to Brunetti, Guido, Longo. There, Theorem 2.3 is proved in two
dimensions under "the further assumption that parity is implemented" (p. 14). A full net need not have parity. The proof below does not use it.
Kawahigashi and Longo give a second reference, Guido and Longo, gr-qc/0212025, which nobody here has read [8].

## 2. The time-zero net (question 2)

C(I) = A(O_I), the algebra of the double cone with basis I. This is a definition (`time-zero-net`), the one of Kawahigashi and Longo, p. 10. Nothing has
to be assumed: no field restricted to t = 0 occurs, and C(I) contains all observables of the diamond, also those at t ≠ 0. That the diamonds give back
all double cones is `cylinder-generation`, which needs strong additivity and inner continuity of C.

C is covariant under the diagonal U₀(m) = U(r m̃ r, m̃), with r(θ) = −θ and m̃ any lift of m. The choice of m̃ does not matter because of `deck`. The rotations of C
have the generator L₀ − L̄₀, of either sign. The source says it on p. 10: "C is local but not conformal (positivity of energy does not hold). However C
inherits all properties from a) to e) from A." It gives no proof of the inheritance. So C is no `LocalMobiusNet`, and G14, G15 and G18 do not apply to it as they stand.

## 3. What follows and what does not (question 3)

| Clause for C | Follows from | How |
|---|---|---|
| Vacuum cyclic and separating | the definition | step 2 |
| Haag duality C(I)′ = C(I^c) | the definition; no unique vacuum, no parity | step 3 |
| Factors | + unique vacuum | step 4 |
| Spatial split, split | + trace-class heat | steps 5 and 6 |
| X = e^{−(L₀+L̄₀)} is a heat for C (`net-dynamics`) | + unique vacuum, trace-class heat | step 7 |
| Implementers for C | diffeomorphism covariance, Haag duality | step 8 |
| Strong additivity | + finite index for one pair, all the above | step 9, G18 without positive energy |
| Finite index for one pair of arcs | **an assumption** | see below |

**If A is a finite extension of the product of its chiral parts A_L ⊗ A_R** (the advisor's question): only two clauses can use this, and in our formulation
they are the two hypotheses on A.
- *Finite index.* If A_L and A_R are completely rational and A_L ⊗ A_R ⊂ A has finite index λ, then μ(A_L)μ(A_R) = λ²μ(A), Kawahigashi, Longo and Müger,
  math/9903104v2, Prop. 24, p. 19, if A too is completely rational. For the special case of the LR net B ⊃ A ⊗ A^opp they prove that B is completely rational,
  Prop. 25, p. 20: "Therefore µB < ∞ follows by a diagram similar to the one in (5)". Before it stands "The following Proposition may be generalized to the case of a finite-index inclusion A ⊂ B as above", without proof [3].
  It would be a separate module, not needed for the target.
- *Heat.* H is a finite sum of products of sectors of A_L and A_R. Trace-class heat on H needs it in each sector that occurs, not only in the vacuum sectors. I know no
  proof that it follows from the vacuum sectors. So it stays an assumption on H, as in L94 §1 ("including its extension fields in the full case").
- *Diffeomorphisms.* For an extension by sectors that are covariant under the diffeomorphisms it should follow. Not examined; it is part of the definition here.

**Counterexamples looked for.**
- *Haag duality.* None on the cylinder: step 3 proves it for every net of the definition. What fails for nets with sectors is duality for *two* arcs, measured by the index μ. On Minkowski
  space duality for a double cone and its complement *in M* is more: it is clause (a) of complete rationality of the source, p. 9, and it is strong additivity in disguise. We do not use it.
- *Uniqueness of the vacuum* is needed for factors and split: the constant net of the diagonal matrices on ℂ², U = 1, vacuum (1,1)/√2.
- *Cyclicity* is needed for Haag duality: A(O) = ℂ on ℂ².
- *Strong additivity* fails without finite index: A_L ⊗ A_R with A_L the Virasoro net of c > 1. For the chiral net this is the truth `virasoro-duality-failure-above-one` [4].
- *The fermions* ψ_L, ψ_R together are no example against anything: the net they generate is not local. Its even part is local (`two-branch-net`), and Haag dual.

## 4. The proof on paper

Coordinates: a_L = t + x and a_R = t − x on the cylinder; ξ = tan(a/2) on each ray. W is the cone ξ_L > 0, ξ_R < 0, which is O_I for I = (0,∞).
On each ray: translations T_L, T_R, dilations δ_L, δ_R, and T′ the conjugate of T by the rotation by π. The boosts are Λ(t) = δ_L(t)δ_R(−t). They preserve W.

**Step 1. Four positive one-parameter groups.** *Lemma.* If families F_n have contractive extensions to the upper half-plane (`upper-extension`) and F_n(a) → F(a) strongly for every real a,
with a ↦ F(a) strongly continuous, then F has one. (Averages with the Poisson kernel; the method of `positive-translations`.) Now
δ_R(−s) T_L(a)T_R(a) δ_R(s) = T_L(a) T_R(e^{−s}a) → T_L(a) as s → ∞. So T_L has a contractive extension, and T_R in the same way. T′_L and T′_R are conjugates of these.
No rotation energy is used, so its weights need not be integers.

**Step 2. Reeh–Schlieder.** For a ≥ 0 the maps T_L(a), T_R(−a), T′_L(−a), T′_R(a) carry W into itself. As in G14, step 5: if η ⊥ A(W)Ω then ⟨η, T_L(a)bΩ⟩ vanishes for a ≥ 0,
hence for all a. So the closure of A(W)Ω is invariant under the four groups. They generate the group of all pairs, which is transitive on double cones. So the closure contains all A(O)Ω and,
being invariant under all A(O), it is H. Separating follows by locality.

**Step 3. Haag duality.** K(O) is the closure of A(O)_sa Ω, a standard subspace. Let D(t) be the modular unitaries of K(W) (`modular unitary` of G14). `one-particle-borchers`, for K(W) with T_L(a) and for T_R(−a) (this family has
its extension in the lower half-plane, so use a ↦ T_R(a) on K(W)′), gives D(t)T_L(a)D(−t) = T_L(e^{−2πt}a) and D(t)T_R(a)D(−t) = T_R(e^{2πt}a), and the same for the T′ with the other sign. These are the relations of
Λ(−2πt). So z(t) = D(t)Λ(2πt) commutes with the four groups, hence with all U(g). Let w be the spatial rotation by π, so wW = W′. As in G14, step 7, D(t)K(W′) = K(W′). By
`invariant-standard-subspace` K(W′) is the symplectic complement of K(W), and `commutant-from-real-vectors` gives A(W)′ = A(W′). Other cones by covariance. At time zero (O_I)′ = O_{I^c}.

**Step 4. Factors.** As in `arc-algebra-factor`: for z = z* in the centre of A(W) the numbers ⟨zΩ, T_L(a)zΩ⟩ are real for all real a, so constant, and T_L fixes zΩ. The same for the other three groups. So zΩ is invariant, a multiple of Ω, and z is a scalar.

**Step 5. The strip.** Let k = (k_L, k_R) with k_L = h(c₁,ℓ₁)h(c₂,ℓ₂), h(c,ℓ) = T(c)T′(−1/ℓ), and k_R its reflection. So kW is a time-zero cone compactly inside W, and every one arises, as in the chiral case.
Conjugation by Λ(t) turns T_L(c) into T_L(ce^t) and T_R(−c) into T_R(−ce^{−t}). At t + iθ the exponents are i·ce^{t}e^{iθ}P_L and −i·ce^{−t}e^{−iθ}P_R, both with real part −ce^{±t}sin θ·P ≤ 0 for 0 ≤ θ ≤ π. The same for T′. So
S(t) = U(Λ(t)kΛ(−t)) extends to contractions S(z) for 0 ≤ Im z ≤ π/2, and S(t + iπ/2) = U(Λ(t))X₁X₂U(Λ(−t)), where X_j is the product of T_L(ic_j)T′_L(i/ℓ_j) and T_R(ic_j)T′_R(i/ℓ_j) (up to the order of commuting factors). Left and right factors commute at imaginary parameters too.

*Hilbert–Schmidt.* On each ray ρ(2r) = T(tan(r/2))T′(sin r)T(tan(r/2)). Multiply the two: the left side is the cylinder time by 2r, and it extends to the heat X^{2σ} at r = iσ. By uniqueness on a half disc, for 0 < σ < 1,
X^{2σ} = YY* with Y the product over both rays of T(i tanh(σ/2))T′(i sinh(σ)/2). X^{2σ} has finite trace, so Y is Hilbert–Schmidt. For small σ, X_j is Y with contractions multiplied on both sides, since each T(i·) and T′(i·) is a semigroup.
The heat for L₀ + L̄₀ is enough; no condition on L₀ or L̄₀ alone.

**Step 6. Split.** The rest of G15 does not see the difference: ⟨Ω, bU(k)aΩ⟩ is the average over the two boundary lines (`two-sided-strip`), with locality in the form Λ(t)kΛ(−t)W ⊂ W. So `split-of-commuting-factors`
gives the unitary and the type I factor. Here M = A(kW), N = A(W)′. Its hypotheses are steps 2 and 4.

**Step 7. Heat.** Let Xξ = ξ. Then YY*ξ = ξ for the Y of step 5, a product of contractions. So each contraction preserves the norm of what it is applied to. T_R(is) and the others are positive contractions, and ‖Tη‖ = ‖η‖ for a positive contraction T gives Tη = η. One after
the other fixes ξ, so ξ is invariant under the four groups, and a multiple of Ω. Two more clauses of `net-dynamics` need a line [5]. First XΩ = Ω: z ↦ ⟨Ω, X^{−iz}Ω⟩ is bounded and holomorphic for Im z > 0 and is 1 on the real line,
so ⟨Ω, XΩ⟩ = 1, and X ≤ 1 gives the claim. Second, the rotations commute with X: the same uniqueness for matrix elements.

**Step 8. Diffeomorphisms.** For g a diffeomorphism of the circle with lift f put V₀(g) = V(rfr, f). Covariance and the projective law are clear; another lift changes V₀(g) by a phase, because V agrees with U up to a phase on `deck`. If g is the identity outside a compact part of I, a lift is the identity on a lift of I^c, so
V₀(g) commutes with A(O_{I^c}), and lies in C(I) by step 3.

**Step 9. Strong additivity.** G18 for a net on the circle without positive energy (section 5).

*Numerical test* (`scratch/law/G22/strip.py`, not tracked). For 900 random parameters the complexified Möbius maps of step 5 map the upper half-plane into itself on both rays with the boosts: no failure. With the dilations of the time-zero circle in place of the boosts all 900 fail.
The rotation identity holds at r = 0.37i to machine precision. This tests signs and geometry, not the operator statements.

## 5. G18 without positive energy: where positivity enters

Read: the Lean proofs, by their references to the net, not line by line. All four modules of G18 are verified on main since 055a4b9f. The fresh reader replaced `LocalMobiusNet` in the four files by a structure without energy, with the hypotheses
listed at the end of this section: all four compile unchanged, up to facts that are proved in another of the files. So module 11 is a renaming.

| Module | What it uses of the net A | Positivity |
|---|---|---|
| `point-dilation` | the four clauses of `diffeomorphism-covariant-net`; U only for the dilation by 1/2, through clause (iv) | none |
| `two-arc-gap-index` | locality, covariance, `index-from-one-pair` (already for a `CircleNet`) | none |
| `point-charge-trivial` | covariance, continuity of U, invariance of Ω, cyclic vacuum, Haag duality | only through the last two |
| `strong-additivity-from-finite-index` | locality, factors, Haag duality, non-scalar arc algebras | only through these three |
| `fixed-arc-implementers` | not needed: clause (iii) for C is the fourth clause of the definition for the pair (rfr, f) [7] | none |

- *Reeh–Schlieder* enters as "Ω is cyclic for C(I)" (step 2) and as `reeh-schlieder.nonscalar`. The second follows from the first: if C(I) = ℂ then H is a line. That case is treated apart.
- *Uniqueness of the vacuum for the dilations* is not used. The state φ is invariant because U₀ fixes Ω, and it detects by cyclicity.
- *Factoriality* enters by `arc-algebra-factor`; for C it is step 4.
- *Covering.* U₀ is a representation of PSL(2,ℝ) itself, because of `deck`. So no proof has to change its group.

**The general structure.** No new structure and no change of `LocalMobiusNet`: two predicates on a pair (A, U) of a `CircleNet` and a representation, in the style of `circle-net-rotations`. `LocalMobiusNet` maps to them; the first is one line and the second holds by `Iff.rfl`
(both compiled). The general theorems take `(hU : A.IsMobiusCovariant U) (hA : A.IsDiffeomorphismCovariant U)` and Haag duality, cyclic vacuum, factors and spatial split as hypotheses. The verified statements for `LocalMobiusNet` stay and become corollaries.

## 6. The example (question 4)

**The two-branch Majorana net** (`two-branch-net`) is one. It is no product: H = H₀⊗H₀ ⊕ H_{1/2}⊗H_{1/2}, and the second summand, with ψ_Lψ_R, is not reached by the chiral parts. The rotation by 2π of one ray alone acts as −1 there, while on a product of two chiral nets it acts as 1.
But only its time-zero algebras are in Lean. Missing: the net on the cylinder, a representation of the cover on one-particle space, the implementers for pairs, and the finite index.

**Recommended instead: fixed points of a product.** Let A₁, A₂ be chiral nets with symmetries u₁, u₂ of order 2, not trivial, and B the fixed points of u₁⊗u₂ in A₁⊗A₂. B contains a₁⊗a₂ with both factors odd, for instance the product of a left and a right current. Take A₁ = A₂ the even net of two real fermions
and u the change of sign of one of them (`orthogonal-fixed-points`).
- *It is not a product.* B acts on the fixed space K = H₁⁺⊗H₂⁺ ⊕ H₁⁻⊗H₂⁻, since its vacuum is not cyclic on H₁⊗H₂ [2]. Let x be in the left part for I, on K. For each right arc J it is the restriction of one x_J in the fixed points of A₁(I)⊗A₂(J), because Ω ∈ K separates.
  If J₀ ⊂ J then x_{J₀} = x_J, and any two arcs are joined by a chain of inclusions. So all x_J are one operator x̂ on H₁⊗H₂. It commutes with 1⊗A₂(J^c) for all J, so with 1⊗B(H₂), as the vacuum of A₂ is unique. So x̂ = a⊗1, and invariance gives a even.
  In the same way on the other ray. So both chiral parts commute with the restriction of u₁⊗1 to K, and a₁⊗a₂ with both factors odd does not.
- *What it does not show.* The rotation by 2π of one ray alone acts as 1, as both odd parts have integer weights. That the group is a cover matters only for the two-branch net [10].
- The representation, the vacuum and the heat are restrictions. The implementers restrict up to a phase (`tensor-implementers`, `fixed-point-diffeos`).
- *Finite index* is the work: `fixed-point-additive` and `fixed-point-index` are stated for `LocalMobiusNet`. In their Lean files the word `positiveEnergy` does not occur; only `fixed-point-net-exists` uses it, to give the net its positivity. They need the change of variables of section 5.

## 7. The first theorem and the modules

**Smallest first theorem worth having:** `MobiusCylinderNet.isHaagDual`, Haag duality at time zero for every full net, without parity. It is modules 1 to 4. Next the split property (5 to 8). After 9 and 10 the headline holds with strong additivity as a hypothesis; module 11 removes it.

| # | Module | Content | Reuses | Lean lines, a guess |
|---|---|---|---|---|
| 1 | `lifted-mobius-pairs` | the group, its topology, the four groups generate, transitive on cones, W and W′, the diagonal | `cylinder-geometry`, `mobius-generators` | 450 |
| 2 | `light-ray-translations` | step 1 | Poisson average of `positive-translations` | 200 |
| 3 | `cylinder-reeh-schlieder` | step 2 | – | 200 |
| 4 | `cylinder-haag-duality` | step 3 | `one-particle-borchers`, `invariant-standard-subspace`, `commutant-from-real-vectors` | 350 |
| 5 | `cone-algebra-factor` | step 4 | method of `arc-algebra-factor` | 150 |
| 6 | `boosted-squeeze` | step 5 | ForMathlib files of `squeezed-heat` | 450 |
| 7 | `cone-vacuum-pairing` | step 6, the average | `two-sided-strip` | 250 |
| 8 | `cylinder-split-from-heat` | step 6 | `split-of-commuting-factors` | 150 |
| 9 | `time-zero-covariance` | step 8 and U₀ | – | 400 |
| 10 | `full-net-heat` | step 7 | 6 | 150 |
| 11 | general forms of the four modules of G18 | section 5 | their proofs | change of variables |
| 12 | `uniform-inverse-full` | the target | `uniform-inverse-completely-rational.clauses`, `index-from-one-pair` | 100 |
| 13 | `full-net-example` | section 6 | tensor and fixed-point modules, their general forms | 700 |

After 1, the modules 2, 6 and 9 can start from statements. 11 is independent of all others.

## 8. Risks

- *Module 1.* The group of lifted maps with its topology is new in the library, and all others rest on it. If the topology is awkward, continuity can be asked for the one-parameter groups instead.
- *Step 3, signs.* T_R has its extension on the other side of K(W). The reader should check this step and step 5 first.
- *Step 7* assumes X ≤ 1 in the definition of trace-class heat. This is L₀ + L̄₀ ≥ 0. It follows from positivity of the Minkowski time translations (Brunetti, Guido, Longo, (1.7), p. 12), and on paper
  from step 5: on spectral subspaces of X away from 0 and ∞ the rotation identity continues and gives ‖X^{2σ}ξ‖ ≤ ‖ξ‖ for small σ > 0 (reader's remark). The field stays.
- *Finite index for the example* may cost more than the rest of the example.

## 9. Decisions of the advisor, 2026-12-23

1. The definition is on the cylinder, with `deck` as a field. The notes of the database entry must say three things. The step from Minkowski space is cited and not formalised. `deck` is a
   theorem in the source and a hypothesis here. The trivial action of a diffeomorphism that is the identity on a cone is asked for all pairs of lifts.
2. For G18: two predicates on (A, U), to which `LocalMobiusNet` maps. No verified statement changes.
3. The example is the fixed points of a product. Later.
4. Finite index of a finite extension of rational chiral nets is left out for now.

Also: the note of `HasTraceClassHeat` says that X ≤ 1 is L₀ + L̄₀ ≥ 0, which follows from the Minkowski energy condition in the literature and is a hypothesis here. Every docstring names the
order of a pair, (right ray, left ray). One review for each Lamport proof.

*Words.* "The full case for every local conformal net on the cylinder with trace-class heat and finite two-interval index at time zero" only when module 12 is verified. No claim on sectors of the full
net, none on Minkowski space.

## 10. Order of work for the next session

1. Database entries and Lean definitions: `liftedMobiusGroup` with its topology, `liftedShift`, `liftedTranslate`, `MobiusCylinderNet`, and the action below. All need real proofs, since definitions on main have no `sorry`.
   Nothing of this exists on main or on a branch; the sketch in the appendix is all there is.
2. Modules 1, 2, 3 and 4, to main completely: Haag duality at time zero.
3. Modules 5 to 8: the split property.
4. Module 11 by whoever knows G18. G18 is on main, so it can start at any time.
5. Modules 9, 10 and 12, then 13.

*Module 1 is cut in two* (decided by the advisor, 2026-12-23): first one ray, then double cones.

- `lifted-mobius-generators`, on one ray: the lifted group, its topology and the one-parameter groups that generate it. Write T(a) for the lift of the translation that fixes π, D(t) for the lift of the dilation that fixes π, R(s) for the shift by s, and T′(a) = R(π)T(a)R(−π).
  (a) T and D are homomorphisms of ℝ, and T, D, R are continuous. (b) D(t)T(a)D(−t) = T(e^t a), D(t)T′(a)D(−t) = T′(e^{−t}a), R(π)D(t)R(−π) = D(−t). (c) R(2r) = T(tan(r/2))T′(sin r)T(tan(r/2)) for |r| < π; the sign is to be checked on
  matrices. (d) A subgroup with all T(a) and T′(a) is everything: by (c) it contains the shifts, so the kernel of the map to the Möbius group, and `mobius-generators.generate` does the rest.
  The tool: two lifts of the same Möbius map that agree at one point are equal.
- `cone-mobius-action`, on the cylinder. (a) The pairs act on `DoubleCone`, so covariance reads U(g)A(O)U(g)* = A(g•O), without the relational form of `Implements`. (b) The action is transitive (`mobius-lift.interval`).
  (c) The causal complement of O_I is O_{I^c} (`cylinder-geometry.causal_complement`), and complements are carried along (`causal_complement_image`). (d) For W: the boosts (D(−t), D(t)) preserve it; (1, T(a)), (T(−a), 1), (1, T′(−a)) and (T′(a), 1)
  with a ≥ 0 carry it into itself; (R(−π), R(π)) carries it onto its complement. (e) The diagonal: for a lift f of m, with r(θ) = −θ, the pair (rfr, f) carries O_I onto O_{mI}.

*Names* [11]. `CylinderNet.IsMobiusCovariant A` exists and says that implementers exist, so the predicate on (A, U) needs a name that is not confused with it. `leftPart`, `rightPart` and `IsChiralProduct` belong in the namespace `CylinderNet`.

*Files of the reader* in `scratch/law/G22/reader/`, on this machine only and not tracked. All compile, with the `sorry`s named.
- `Chiral.lean`, `ChiralDiffeo.lean`: every `LocalMobiusNet` on the left ray with trivial right part is a `MobiusCylinderNet`, with its heat and its diffeomorphisms. Taken as data: the projections of the groups of lifts, and a few smaller facts. The recommended example for the database entry.
- `Compose.lean`: module 12 from the statements of the appendix, up to step 7 and the continuity of `spaceRotation`.
- `NoPos_*.lean`, `gen.py`: module 11.

*A cheap further output of module 4* (reader's remark, not needed for the target): the boosts are the modular group, D(t) = U(Λ(−2πt)). For z(t) = D(t)U(Λ(2πt)) is a one-parameter group that commutes with w, and conjugation by w turns it into z(−t). So z = 1. Parity is not used.

*Modules 2 and 6, a proposal of fock* (2026-12-23, sound to *law*, not yet ruled on). Each has a part with operators only, which can start before the definitions.

- Module 2: `limit`, the lemma of step 1; and `factors`: if a ↦ T(a)S(a) has a contractive extension and unitaries V_n commute with T and satisfy V_nS(a)V_n* = S(e^{−n}a), then T has one, and the same with the roles exchanged. The corollary for the net goes into module 3.
- Module 6: `boosted-strip` for four one-parameter groups, the left ones commuting with the right ones, with the scalings of the boosts and the rotation identity (c) for small r. Then `boosted-squeeze` applies it to the net.

*Notes of fock on these proofs*, sketches. *law* compared the signs and the formula for X^{2σ} with step 5, nothing more.

- `limit`: for F bounded, continuous on Im z ≥ 0 and holomorphic inside, F(z) is the Poisson average of its boundary values. Integrate (F(ζ) − F(z))/((ζ − z)(ζ − z̄)) over the boundary of [−R,R] × [0,R] (Mathlib's rectangle theorem,
  `dslope`); the three far sides are O(1/R). So the averages of F_n(·)ξ tend to that of F(·)ξ. The rest is in `ForMathlib/PoissonExtension.lean`, in lemmas that are private now (`tendsto_poissonAverage`, `exists_poissonAverage_clm`,
  `differentiableOn_of_tendsto_of_norm_le`). `exists_contractive_extension_of_tendsto` does not apply: it asks for a total set of eigenvectors.
- `factors`: V_nT(a)S(a)V_n* = T(a)S(e^{−n}a) → T(a) strongly, then `limit`. T and S need not commute.
- `boosted-strip`: the model is the Lean file of `squeezed-heat`, with ForMathlib files `ImaginaryTimeSemigroup`, `UpperHalfPlaneUniqueness`, `HilbertSchmidtSum` and `TrigonometricImaginaryPart`. On the strip the factors are T_L(ce^z), T′_L(−e^{−z}/ℓ),
  T_R(−ce^{−z}), T′_R(e^z/ℓ). Two points go beyond `squeezed-heat`: the extensions of left and right commute also at imaginary points (uniqueness), and the Hilbert–Schmidt step uses X^{2σ} = Z*Z with
  Z = T′_L(iβ/2)T_L(iα)T′_R(iβ/2)T_R(iα), α = tanh(σ/2), β = sinh σ, in place of a basis of weight vectors.

With (c) and (d) module 4 gives A(O)′ = A(O′) for all double cones, and the time-zero statement is the case O = O_I. The private lemmas on real vectors in the Lean file of `mobius-net-haag-duality` are about a single
von Neumann algebra and can move to a shared file.

## Appendix. Definitions and statements in Lean

Elaborates against main with `sorry` for the proofs, and for the proof fields of the two groups and of the shift.

```lean
import CftAnyons.Defs.CompletelyRationalNet
import CftAnyons.Defs.CompletelyRationalMobiusNet
import CftAnyons.Defs.DiffeomorphismCovariantNet
import CftAnyons.Defs.CylinderNet
import CftAnyons.Defs.LatticeClauses
import CftAnyons.Defs.PeriodicBank
import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.Defs.SplitProperty
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.UpperExtension
import CftAnyons.Defs.TensorCylinderNet

open Set CategoryTheory MonoidalCategory ExactPairing
open scoped ContDiff
universe v u w

namespace CftAnyons
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## 1. Nets on the circle without positive energy (step 0) -/

/-- `U` is a strongly continuous representation of the Möbius group that fixes the vacuum and acts
covariantly. No sign of the rotation energy, no cyclicity. -/
structure CircleNet.IsMobiusCovariant (A : CircleNet H) (U : PSL →* unitary (H →L[ℂ] H)) : Prop where
  stronglyContinuous : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ
  covariance : ∀ (g : PSL) (I : ProperArc),
    (fun T : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * T * (U g⁻¹ : H →L[ℂ] H)) ''
      (A.algebras I : Set (H →L[ℂ] H)) = (A.algebras (g • I) : Set (H →L[ℂ] H))
  vacuum_invariant : ∀ g, (U g : H →L[ℂ] H) A.vacuum = A.vacuum

theorem LocalMobiusNet.isMobiusCovariant (A : LocalMobiusNet H) :
    A.toCircleNet.IsMobiusCovariant A.U :=
  ⟨A.stronglyContinuous, A.covariance, A.vacuum_invariant⟩

/-- The text of `LocalMobiusNet.IsDiffeomorphismCovariant` for a pair `(A, U₀)`. -/
def CircleNet.IsDiffeomorphismCovariant (A : CircleNet H) (U₀ : PSL →* unitary (H →L[ℂ] H)) : Prop :=
  ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), (∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) →
      (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant) ∧
    ∀ m : PSL, ∃ g : circleDiffeoGroup, (∀ p, g.val p = m • p) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (U g : H →L[ℂ] H) = z • (U₀ m : H →L[ℂ] H)

theorem LocalMobiusNet.isDiffeomorphismCovariant_iff (A : LocalMobiusNet H) :
    A.IsDiffeomorphismCovariant ↔ A.toCircleNet.IsDiffeomorphismCovariant A.U := Iff.rfl

/-- G18 without positive energy. -/
theorem CircleNet.IsDiffeomorphismCovariant.isStronglyAdditive [TopologicalSpace.SeparableSpace H]
    {A : CircleNet H} {U : PSL →* unitary (H →L[ℂ] H)} (hU : A.IsMobiusCovariant U)
    (hA : A.IsDiffeomorphismCovariant U) (hd : A.IsHaagDual) (hc : A.HasCyclicSeparatingVacuum)
    (hf : ∀ (I : ProperArc), ∀ z ∈ A.algebras I, z ∈ (A.algebras I).commutant → ∃ c : ℂ, z = c • 1)
    (hs : A.HasSpatialSplit) (hi : A.HasFiniteIndexPair) : A.IsStronglyAdditive := sorry

/-! ## 2. Full nets -/

/-- The lifts of the Möbius maps of the circle to the line of angles: the universal cover. -/
def liftedMobiusGroup : Subgroup (ℝ ≃ₜ ℝ) where
  carrier := {φ | IsLiftedMobius φ}
  one_mem' := sorry
  mul_mem' := sorry
  inv_mem' := sorry

/-- Uniform convergence on compact sets. -/
instance : TopologicalSpace liftedMobiusGroup :=
  .induced (fun φ ↦ (⟨φ.val, φ.val.continuous⟩ : C(ℝ, ℝ))) inferInstance

/-- The rotation by `s`. -/
def liftedShift (s : ℝ) : liftedMobiusGroup := ⟨Homeomorph.addRight s, sorry⟩

/-- The lift of `x ↦ x + a` that fixes the angle `π`, which is the point at infinity. -/
theorem exists_liftedTranslate (a : ℝ) : ∃ φ : liftedMobiusGroup, φ.val Real.pi = Real.pi ∧
    ∀ θ, Circle.exp (φ.val θ) = netCayley (mobiusTranslate a • netCayley.symm (Circle.exp θ)) := sorry
noncomputable def liftedTranslate (a : ℝ) : liftedMobiusGroup := (exists_liftedTranslate a).choose

/-- A local Möbius-covariant net on the cylinder. A pair is (right light ray, left light ray). -/
structure MobiusCylinderNet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends CylinderNet H where
  U : liftedMobiusGroup × liftedMobiusGroup →* unitary (H →L[ℂ] H)
  stronglyContinuous : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ
  covariance : ∀ g, toCylinderNet.Implements (U g) g.1.val g.2.val
  /-- The spatial rotation by `2π` acts trivially. -/
  deck : U (liftedShift (-(2 * Real.pi)), liftedShift (2 * Real.pi)) = 1
  /-- The time translations of Minkowski space have a positive generator. -/
  positiveEnergy : HasUpperExtension fun a ↦ (U (liftedTranslate a, liftedTranslate a) : H →L[ℂ] H)
  vacuum_invariant : ∀ g, (U g : H →L[ℂ] H) vacuum = vacuum
  vacuum_cyclic : Dense ((fun T : H →L[ℂ] H ↦ T vacuum) ''
    Set.centralizer (Set.centralizer (⋃ O : DoubleCone, (algebras O : Set (H →L[ℂ] H)))))

namespace MobiusCylinderNet

def HasUniqueVacuum (A : MobiusCylinderNet H) : Prop :=
  ∀ ξ : H, (∀ g, (A.U g : H →L[ℂ] H) ξ = ξ) → ∃ z : ℂ, ξ = z • A.vacuum

/-- `X = exp(-(L₀ + L̄₀))` exists and all its positive powers have finite trace. -/
def HasTraceClassHeat (A : MobiusCylinderNet H) : Prop :=
  ∃ X : H →L[ℂ] H, 0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X ∧
    (∀ s : ℝ, (A.U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s) ∧
    ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤

/-- The rotations of the time-zero circle, in turns. -/
noncomputable def spaceRotation (A : MobiusCylinderNet H) (x : ℝ) : unitary (H →L[ℂ] H) :=
  A.U (liftedShift (-(2 * Real.pi * x)), liftedShift (2 * Real.pi * x))

/-- The lifts of the smooth diffeomorphisms of the circle to the line of angles. -/
def _root_.CftAnyons.liftedDiffeoGroup : Subgroup (ℝ ≃ₜ ℝ) where
  carrier := {f | StrictMono f ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
    ∀ θ, f (θ + 2 * Real.pi) = f θ + 2 * Real.pi}
  one_mem' := sorry
  mul_mem' := sorry
  inv_mem' := sorry

/-- The representation extends to a projective one of the pairs of lifted diffeomorphisms, that is
continuous along smooth families, implements them, and is trivial where the pair is trivial. -/
def IsDiffeomorphismCovariant (A : MobiusCylinderNet H) : Prop :=
  ∃ V : liftedDiffeoGroup × liftedDiffeoGroup → unitary (H →L[ℂ] H),
    (∀ g, A.Implements (V g) g.1.val g.2.val) ∧
    (∀ g h, ∃ z : ℂ, ‖z‖ = 1 ∧ (V g : H →L[ℂ] H) * V h = z • (V (g * h) : H →L[ℂ] H)) ∧
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)) (F G : (Fin n → ℝ) → ℝ → ℝ)
        (h : S → liftedDiffeoGroup × liftedDiffeoGroup),
      (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t) ∧
        ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ G p.1 p.2) (s, t)) →
      (∀ (s : S) (t : ℝ), (h s).1.val t = F s t ∧ (h s).2.val t = G s t) →
      ∀ ξ η : H, Continuous fun s : S ↦ ‖inner ℂ η ((V (h s) : H →L[ℂ] H) ξ)‖) ∧
    (∀ (g : liftedDiffeoGroup × liftedDiffeoGroup) (O : DoubleCone),
      (∀ x ∈ (O : Set (ℝ × ℝ)), (g.1.val x.1, g.2.val x.2) = x) →
      (V g : H →L[ℂ] H) ∈ (A.algebras O).commutant) ∧
    ∀ m : liftedMobiusGroup × liftedMobiusGroup, ∃ g : liftedDiffeoGroup × liftedDiffeoGroup,
      g.1.val = m.1.val ∧ g.2.val = m.2.val ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (V g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)

/-! ## 3. Statements -/

/-- Haag duality on the cylinder, seen at time zero. -/
theorem isHaagDual (A : MobiusCylinderNet H) : A.timeZeroNet.IsHaagDual := sorry

theorem hasCyclicSeparatingVacuum (A : MobiusCylinderNet H) :
    A.timeZeroNet.HasCyclicSeparatingVacuum := sorry

theorem HasUniqueVacuum.exists_eq_smul_one {A : MobiusCylinderNet H} (hA : A.HasUniqueVacuum)
    (O : DoubleCone) {z : H →L[ℂ] H} (hz : z ∈ A.algebras O) (hz' : z ∈ (A.algebras O).commutant) :
    ∃ c : ℂ, z = c • 1 := sorry

theorem hasSpatialSplit_of_heat (A : MobiusCylinderNet H) (hA : A.HasUniqueVacuum)
    (hh : A.HasTraceClassHeat) : A.timeZeroNet.HasSpatialSplit := sorry

theorem hasSplitProperty_of_heat (A : MobiusCylinderNet H) (hA : A.HasUniqueVacuum)
    (hh : A.HasTraceClassHeat) : A.timeZeroNet.HasSplitProperty := sorry

/-- The diagonal Möbius group and the diagonal diffeomorphisms at time zero. -/
theorem exists_timeZero_mobius (A : MobiusCylinderNet H) : ∃ U₀ : PSL →* unitary (H →L[ℂ] H),
    A.timeZeroNet.IsMobiusCovariant U₀ ∧ (∀ x : ℝ, U₀ (mobiusRot (2 * Real.pi * x)) = A.spaceRotation x) ∧
    (A.IsDiffeomorphismCovariant → A.timeZeroNet.IsDiffeomorphismCovariant U₀) := sorry

theorem exists_isCompletelyRationalVacuumNet (A : MobiusCylinderNet H) (hA : A.HasUniqueVacuum)
    (hd : A.IsDiffeomorphismCovariant) (hh : A.HasTraceClassHeat)
    (hi : A.timeZeroNet.HasFiniteIndexPair) :
    ∃ X : H →L[ℂ] H, IsCompletelyRationalVacuumNet A.timeZeroNet A.spaceRotation X ∧
      ∀ s : ℝ, (A.U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s := sorry

/-! ## 4. Products -/

/-- The part on the left light ray: the operators in the algebras of all cones with left arc `I`. -/
def leftPart (A : CylinderNet H) (I : ProperArc) : Set (H →L[ℂ] H) :=
  ⋂ (O : DoubleCone) (_ : O.leftArc = I), (A.algebras O : Set (H →L[ℂ] H))
def rightPart (A : CylinderNet H) (I : ProperArc) : Set (H →L[ℂ] H) :=
  ⋂ (O : DoubleCone) (_ : O.rightArc = I), (A.algebras O : Set (H →L[ℂ] H))
/-- The net is generated by its two chiral parts. -/
def IsChiralProduct (A : CylinderNet H) : Prop := ∀ O : DoubleCone,
  (A.algebras O : Set (H →L[ℂ] H)) =
    centralizer (centralizer (leftPart A O.leftArc ∪ rightPart A O.rightArc))

/-- An example that is not a product. -/
theorem exists_not_isChiralProduct : ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (A : MobiusCylinderNet H),
    A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.HasTraceClassHeat ∧
      A.timeZeroNet.HasFiniteIndexPair ∧ ¬ IsChiralProduct A.toCylinderNet := sorry

end MobiusCylinderNet
end CftAnyons

namespace CategoryTheory.Center
open CftAnyons

/-- The full case. -/
theorem uniformInverse_full
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : MobiusCylinderNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.HasTraceClassHeat → A.timeZeroNet.HasFiniteIndexPair →
        ∃ X : H →L[ℂ] H,
          (∀ s : ℝ, (A.U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s) ∧
          HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.timeZeroNet A.spaceRotation X ∧
          ∀ O : DoubleCone, (A.algebras O : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
            (⋃ (s : ℝ) (I : ProperArc)
              (_ : closure ((· + (s, s)) '' (I.timeZeroCone : Set (ℝ × ℝ))) ⊆ O),
              (fun Z : H →L[ℂ] H ↦ stripUnitary X s * Z * star (stripUnitary X s)) ''
                (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)))) := sorry
end CategoryTheory.Center
```
