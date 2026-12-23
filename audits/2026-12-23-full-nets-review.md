# Review of the plan for full nets (G22)

Fresh reader, Claude Opus 5.6, 2026-12-23. Object: `audits/2026-12-23-full-nets-plan.md`, first as landed in eb007b6e, then with the uncommitted sections 9 and 10 of the same day,
and `scratch/law/G22/FullNets.lean`, which is identical to the appendix. My files are in `scratch/law/G22/reader/`, not tracked.

## Verdict

**No blocker and no major.** The definitions say what they should, are not empty, and can go to provers. The paper proof, steps 1 to 9, is right; I recomputed it and found no wrong sign.
Section 5 holds in Lean: the four proofs of G18 compile word for word for a net without a positivity field. There are three minors, all in the text and none in a Lean statement, and some nits.

## Findings

### Minor

**1. The second sentence of the verdict (lines 5–6) is false as written.** "Every clause on the time-zero net follows from the definition of a full net and trace-class heat, except finite two-interval index."
Strong additivity does not follow either. Counterexample, from the plan itself (section 3): A_L ⊗ A_R with A_L the Virasoro net of c > 1. The table and the Lean statements are correct.
*Repair:* "Finite two-interval index is the only clause that has to be assumed. Given it, all others follow from the definition of a full net, unique vacuum, diffeomorphism covariance and trace-class heat."

**2. Section 6, "It is not a product": the argument is written on the wrong space.** The net B acts on the fixed space K = H₁⁺⊗H₂⁺ ⊕ H₁⁻⊗H₂⁻, because on H₁⊗H₂ its vacuum is not cyclic. On K there is no algebra 1⊗A₂(J^c), and "commutes with 1⊗B(H₂)" has no meaning.
The conclusion is right. *Repair:*
- Let x be in the left part on K. For each right arc J, x is the restriction of one x_J in the fixed points of A₁(I)⊗A₂(J). It is unique, because Ω lies in K and is separating for A₁(I)⊗A₂(J).
- If J₀ ⊂ J, then x_{J₀} = x_J. Any two right arcs, on the cover too, are joined by a chain of arcs that contain or are contained in each other. So all x_J are one operator x̂ on H₁⊗H₂.
- Now the plan's argument applies to x̂: x̂ = a⊗1 with a even. So x commutes with the restriction of u₁⊗1 to K, and a₁⊗a₂ with both factors odd does not.

**3. Section 3, finite index of an extension: the source has more than the plan says.** The plan expects finiteness to come out of the diagram for Prop. 24 and says it is not proved. KLM, math/9903104v2, Prop. 25, p. 20 (read), proves it for the LR net B ⊃ A⊗A^opp:
"Therefore µB < ∞ follows by a diagram similar to the one in (5)". The sentence before it reads "The following Proposition may be generalized to the case of a finite-index inclusion A ⊂ B as above." So the special case is proved there and the general case is claimed without proof.
*Repair:* cite Prop. 25 with these two sentences. This matters for decision 4, if that module is ever wanted.

### Nit

4. Section 3, "Known for the chiral net, see the plan of G18": that plan gives no source. The source is the truth `virasoro-duality-failure-above-one` (`db/truths/examples.toml`), and `audits/2026-12-22-hypotheses-on-a-known-net.md`, section 15.
5. Step 7, "The other clauses of `net-dynamics` are in the hypothesis or clear": two need a line, XΩ = Ω and that the rotations commute with X, since the hypothesis speaks only of the unitaries X^{−is}.
   For the first: z ↦ ⟨Ω, X^{−iz}Ω⟩ is bounded and holomorphic for Im z > 0 and equals 1 on the real line, so ⟨Ω, XΩ⟩ = 1, and X ≤ 1 gives XΩ = Ω. The second is the same uniqueness for matrix elements.
6. Step 6, "locality in the form U(Λ(t)kΛ(−t))W ⊂ W": the group element acts on W, not the unitary. Read Λ(t)kΛ(−t)W ⊂ W.
7. Section 5, last row, and module 9: `fixed-arc-implementers` is stated for `LocalMobiusNet` and is not needed. Clause (iii) for C is the fourth clause of `MobiusCylinderNet.IsDiffeomorphismCovariant` applied to the pair (rfr, f).
8. Section 1, remark on the source: Kawahigashi and Longo give two references for Haag duality, [8, 21]. Reference [21] is Guido and Longo, gr-qc/0212025. The plan looked only at [8]. Whether [21] avoids parity is open here; I did not read it.
9. Section 5 names commits of a branch that is gone. All four modules of G18 are verified on main since 055a4b9f.
10. Section 6: in the recommended example the rotation by 2π of one ray alone acts as 1, because both odd parts have integer weights. So the example does not use that the group is a cover. Only the two-branch net would. Worth one sentence in the note of the example.
11. Names. `CircleNet.IsMobiusCovariant A U` is about a given representation, and the existing `CylinderNet.IsMobiusCovariant A` says that implementers exist. For a `MobiusCylinderNet`, `A.IsMobiusCovariant` is the second. `leftPart`, `rightPart` and `IsChiralProduct` are about a `CylinderNet` but stand in the namespace `MobiusCylinderNet`.

### Remarks that cost nothing and may help

- **Difference (d) of section 1 is no extra assumption.** Let the pair g fix the cone O pointwise, and let O₀ be a cone whose closure lies in O. Take a point e of O to the lower left of a box of O₀, and h the pair of shifts by e_R + π and e_L + π. Then h⁻¹gh fixes ±π on both rays, so it is in
  Diff(ℝ) × Diff(ℝ), and it is the identity on h⁻¹O₀, a bounded cone of M. The source's condition gives that V(g) commutes with A(O₀). The A(O₀) generate A(O), by covariance and strong continuity. So our clause follows from the source's.
- **X ≤ 1 follows from step 5 without the literature.** On vectors in a spectral subspace of X away from 0 and ∞, r ↦ X^{−2ir}ξ is entire. For small real r it is the product T(tan(r/2))T′(sin r)T(tan(r/2)) on both rays, which extends by contractions. So ‖X^{2σ}ξ‖ ≤ ‖ξ‖ for small σ > 0, hence X ≤ 1.
  The field can stay; the note may say that it is redundant on paper.
- **The boosts are the modular group, without parity.** After step 3, z(t) = D(t)Λ(2πt) is a one-parameter group that commutes with all U(g). Conjugation by w leaves it fixed. But wW = W′, the modular unitaries of K(W′) are D(−t), and wΛ(s)w⁻¹ = Λ(−s), so the same conjugation gives z(−t).
  Hence z(2t) = 1, and D(t) = U(Λ(−2πt)). This is Theorem 2.3 (ii) of Brunetti, Guido and Longo in two dimensions, for which they assume parity. A cheap further output of module 4, not needed for the target.

## What I checked and found correct

**Steps 1, 3, 5, 6 (asked for first).**
- *Step 1.* δ_R(−s)T_L(a)T_R(a)δ_R(s) = T_L(a)T_R(e^{−s}a), and the limit lemma by Poisson averages.
- *Step 3.* Inclusions for a ≥ 0: T_L(a), T_R(−a), T′_L(−a), T′_R(a) carry W into itself. `one-particle-borchers` for K(W) with T_L and T′_R, and for its symplectic complement with T_R and T′_L, gives D(t)T_L(a)D(−t) = T_L(e^{−2πt}a),
  T_R(e^{2πt}a), T′_L(e^{2πt}a), T′_R(e^{−2πt}a). These are the relations of Λ(−2πt) on all four groups (`check.py`, error 4·10⁻¹⁵). So z(t) commutes with the four groups, which generate everything, and with w. Neither parity nor the unique vacuum is used.
  The verified proof for one ray (`StandardNetDuality.lean`) has the same relations.
- *Step 5.* With boosts all eight factors stay in the closed upper half-plane for 0 ≤ θ ≤ π. In 4000 random cases the boosts never fail and the dilations always do (own code, a different test from `strip.py`; that script also gives what the plan says). The formula at t + iπ/2, the matrix identity for ρ(2r),
  X^{2σ} = YY*, and X_j = contraction · Y · contraction for tanh(σ/2) ≤ c_j, sinh(σ)/2 ≤ 1/ℓ_j. Left and right factors commute also at imaginary parameters. Only the trace of the heat of L₀ + L̄₀ enters.
- *Step 6.* F(z) = ⟨b*Ω, S(z)a₀Ω⟩ and G(z) = ⟨S(z̄)a₀*Ω, bΩ⟩ agree on the real line by locality, which is the hypothesis of `two-sided-strip.average`. The hypotheses of `split-of-commuting-factors` for M = A(kW), N = A(W)′ hold; (M′ ∩ N′)Ω is dense by step 2 for a cone in W spacelike to kW.

**Steps 2, 4, 7, 8, 9.** Correct, with nits 5 and 6. In step 8 the pair (rfr, f) is in the order (right, left), carries O_I to O_{fI}, and another lift of f changes it by a power of `deck`.

**The definitions.**
- *Order and signs.* First component right ray, a_R = t − x; second left, a_L = t + x. This agrees with `cylinderDeck`, `timeZeroCone`, `Implements`, `IsTimeCovariant`, `leftArc`, `rightArc` and `tensorCylinderNet`. W = O_{(0,∞)} is a_R < 0 < a_L (Lean, `Chiral.lean`).
- *The group.* The multiplication of `ℝ ≃ₜ ℝ` is composition, so `U` and `covariance` fit. The three group axioms and the shift are proved in `Chiral.lean`. Mathlib has no other topology on `ℝ ≃ₜ ℝ` that could clash. The induced topology is that of the Lie group: convergence on [0, 2π] gives convergence at
  three points of the circle, which determines the element of PSL(2,ℝ), and of the lift (on paper).
- *Positive energy* has the direction of `HasPositiveRotationEnergy` and excludes a net with one ray of negative energy, by step 1.
- *`HasTraceClassHeat` fixes the normalisation.* X is injective and positive, so its unitaries determine −log X, the generator of (shift s, shift s) with s in radians. It is the X of the chiral theorem, and `spaceRotation` is in turns as the verified theorem asks.
- *Not empty* (Lean). Every `LocalMobiusNet`, put on the left ray with trivial right part, is a `MobiusCylinderNet`: all fields are proved, `deck` and `positiveEnergy` among them. Its heat is the chiral one, and if it is diffeomorphism covariant it satisfies `MobiusCylinderNet.IsDiffeomorphismCovariant`
  with all five clauses (`Chiral.lean`, `ChiralDiffeo.lean`). Assumed as data there: the projections of the two groups of lifts to PSL(2,ℝ), with its continuity, and to `circleDiffeoGroup`, that lifted Möbius maps are smooth, that the action of PSL(2,ℝ) is faithful, and `exists_liftedTranslate`.
  Covariance is proved for the mirror image too. I recommend this construction as the example in the database entry.
- *Real examples of clause (4) of diffeomorphism covariance.* On paper it holds for products and for extensions of them: V(g) lies in the algebra generated by A_L and A_R on the complementary arcs, which commutes with A(O).
- *`IsChiralProduct`.* True for the trivial net, for a net with one trivial part and for a product of two nets with unique vacuum. The intersection over all cones with a given left arc runs over the cover, where a cone is not determined by its two arcs. It gives the same algebra as (4) of the source:
  the intersection over one chart already commutes with the Möbius group of the other ray (Kawahigashi and Longo, p. 9, stated there without proof).

**The Lean statements.** All true as far as I can see, with no unused or contradictory hypothesis. `Compose.lean`: from the statements of the plan, `uniformInverse_full` follows through `uniformInverse_completelyRational`, with every field of `IsCompletelyRationalVacuumNet`,
`index-from-one-pair` with the implementers of step 8, separability from the heat, and covariance under pairs of lifts. My only additional `sorry`s are step 7 and the continuity of `spaceRotation`. So module 12 is about 80 lines, and apart from these two its proof exists.

**Section 5** (`NoPos_*.lean`, made by `gen.py`). I replaced `LocalMobiusNet` by a structure with the data of the first predicate, the cyclic separating vacuum and Haag duality, without energy; the hypothesis of unique vacuum became "the arc algebras are factors". All four files compile unchanged.
The `sorry`s are only the interfaces between them, and each of these is proved in another of the files. `nonscalar` is proved from cyclicity. So the two predicates with the listed hypotheses suffice, and module 11 is a renaming.
The files on `fixed-point-additive` and `fixed-point-index` contain no `positiveEnergy`, as the plan says, but they use Reeh–Schlieder for `LocalMobiusNet`.

**Section 10.** (b) and (c) hold for the lifts, not only for matrices (4000 random points, error 2·10⁻¹², |r| ≤ 3.1), with the sign as written. The inclusions of (d) hold in the order (right, left). So does (e). The notes on `limit`, `factors` and X^{2σ} = Z*Z are correct.

**Sources**, read in the PDF. Kawahigashi and Longo pp. 5–10: all quotations and pages. Brunetti, Guido and Longo pp. 11–16: Prop. 1.10 (p. 13), (1.7) (p. 12), the assumption on parity (p. 14), Theorem 2.3 (p. 15). KLM Prop. 24, p. 19. The quotation from L94 §1.

**The counterexamples of section 3.** The constant diagonal net on ℂ² satisfies the definition with X = 1, is Haag dual, and has neither factors nor the split property. ℂ on ℂ² is not cyclic and not Haag dual.

## What I did not check

- Rehren's papers and [21] of Kawahigashi and Longo: not read. The source for c > 1: I read only the entry in the database.
- That the projection from the lifted group to PSL(2,ℝ) exists and is continuous: on paper only. This is the main work of module 1.
- The finite index of the example, beyond the statements of `tensor-two-interval` and `fixed-point-index`, and the list of what is missing for the two-branch net.
- Whether trace-class heat in the vacuum sectors gives it in the other sectors. I do not know either.
- The estimates of lines, and whether the ForMathlib files of `squeezed-heat` fit module 6 as they are.
