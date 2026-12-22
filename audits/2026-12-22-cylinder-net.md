ACCEPT WITH CHANGES

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the author. No finding of grade A. All nine definitions say what
the source says, and the generation theorem is true as stated. The review file `scratch/review-cylinder-net/Check.lean`
proves every statement of the draft in Lean without `sorry`, including the outputs of `fine-arc-generation` and
`fine-cone-cells`. `#print axioms`, run on the two generation theorems, `exists_image`, `exists_const`, the bridge and
the claims on the chiral net, shows only `propext`, `Classical.choice` and `Quot.sound`.

## Findings

- **B1. `time-zero-cone` cannot be written in `Defs/` as planned.** The planned file `lean/CftAnyons/Defs/DoubleCone.lean`
  must prove that the set of `ProperArc.timeZeroCone` is the lift of a box. That proof needs
  `ProperArc.exists_eq_ofTurnIoo`, which lives in `Results/Nets/ArcLifts.lean`. Imports go downward only
  (`lean/ARCHITECTURE.md`, Layers), and no file in `Defs/` imports `Results/` today. The rule about `rules` files does not
  help, because the proof is part of the definition and not a rule about it. **Change:** move the private lemmas behind
  `exists_eq_ofTurnIoo` (up to `exists_turn_endpoints_of_cut`) from `ArcLifts.lean` to `Defs/CellArc.lean`, with one
  public lemma `turnArc_of_cut` tagged `db: turn-arc`. The outputs `exists_turn_arc` and `nested` of `arc-lifts` stay
  in their file with unchanged statements and use it. The other proofs of the draft that belong in `Defs/` need no
  module: the angle conversion `netCayley_symm_exp` and the lift equation of a translation are one-line consequences of
  `Defs/CellArc.lean` and `Defs/MobiusAction.lean`.
- **B2. The note of `double-cone-left-arc` names the wrong rays.** It says "The projection of a double cone along the
  right-moving rays". The left arc keeps a_L = t + x and forgets a_R = t − x. The lines it collapses have t + x constant,
  so x decreases with t: they are the **left-moving** rays. **Change:** "The projection (a_R, a_L) ↦ a_L, that is, along
  the left-moving rays t + x = const." The statement and the Lean form are right.
- **C1. Say "closed interval" in `time-zero-cone`.** "for every θ between −a_R and a_L" can be read with open ends. With
  open ends every point with t = 0 would lie in every cone, since then −a_R = a_L. The Lean form uses the closed
  interval `uIcc`. **Change:** "for every θ in the closed interval with end points −a_R and a_L (in either order)".
- **C2. State the chiral construction for `CircleNet`.** `toCylinderNet` uses only the algebras, locality and the vacuum.
  **Change:** `def CircleNet.toCylinderNet (B : CircleNet H) : CylinderNet H`, with the rule
  `B.toCylinderNet.timeZeroNet = B`; the covariance and time claims stay for `A.toCircleNet.toCylinderNet` with `A` a
  `LocalMobiusNet`. The example of section "A nonconstant example" then needs no second construction.
- **C3. Three notes are looser than the statements.** `time-zero-net`: the R(x) that implement the spatial rotations
  satisfy "the covariance clause of circle-net-rotations", not the group law, continuity, period or vacuum clause.
  `cylinder-net`: "the generation of double cones uses isotony alone" should read "uses isotony and covariance, not
  locality". `chiral-cylinder-net`: add that for the trivial net all algebras are equal, so this example does not test
  the geometry.
- **C4. Inputs of the module `cylinder-generation`.** The two feeding modules do not say how two lifts of one arc are
  related. The proof below gets this from `cylinder-geometry.subset_deck`. Declare as inputs: `fine-arc-generation.fine`,
  `fine-cone-cells.cells`, `arc-lifts.nested`, `cylinder-geometry.subset_deck`, `cylinder-geometry.lift_image`,
  `mobius-lift.monotone` and `mobius-lift.translate`.

## Definition checks

Coordinates throughout: a_R = t − x, a_L = t + x, δ(a_R, a_L) = (a_R − 2π, a_L + 2π), as in W36 §1.

**double-cone.** W36 Lemma 6: the image in E of a box with both lengths in (0, 2π). The Lean form is the preimage of that
image. Both strict bounds are there, so the empty set and boxes of side 2π are excluded. The order is inclusion of
preimages, which is inclusion in E. The remark that the projected arcs do not determine the cone is right: a deck map
keeps a_R + a_L, the time translate by 2π adds 4π to it, and the values of a_R + a_L on a box fill an interval shorter
than 4π, so the translate is a different cone (`scratch/review-cylinder-net/Rays.lean` checks one instance).

**time-zero-cone.** −a_R = x − t and a_L = x + t, so the closed interval between them is [x − |t|, x + |t|] for either sign
of t. For I = TurnArc(a, b) the preimage of I in ℝ is the disjoint union of the intervals (2πa + 2πk, 2πb + 2πk). The
closed interval is connected, so the condition holds exactly when both ends lie in the same component k, that is, when
(a_R, a_L) ∈ δ^k((−2πb, −2πa) × (2πa, 2πb)). Hence the cone is ⋃_k δ^k Õ_(2πa, 2πb), also for arcs through the seam or
through ∞ and for arcs of length close to one turn. If only the two ends were tested, points whose interval leaves I and
returns on the next sheet would be let in; the condition on the whole interval excludes them.

**cylinder-net.** Isotony, locality for O₁ ⊆ O₂′, a unit vector. This is the bare object, in line with ruling 4. The locality
condition is symmetric, because the relation is symmetric and double cones are open. It covers cones that touch along
a light ray, as in the proof of W36 Theorem 7(2), where O₂ is open and hence lies in O₁′. It is never vacuous: for a box with
sides ℓ_R, ℓ_L in (0, 2π) the complement has sides 2π − ℓ_R and 2π − ℓ_L in (0, 2π) and is again a double cone. A commuting
pair is required for bosonic nets only, which is what L94, L76 and W36 have.

**time-zero-net.** L94 §1: "Write B(I) for its time-zero diamond algebras". Locality holds by a direct argument without
turn coordinates: for x ∈ O_I and y ∈ O_J with I ∩ J = ∅ the closed intervals of x and y are disjoint, so one lies
strictly to the left of the other, and this gives (x_R − y_R)(x_L − y_L) < 0. As O_I is open it lies in the interior.

**cylinder-net-implements.** For every O whose image is a double cone O′, uA(O)u* = A(O′). For lifted Möbius pairs every
image is a double cone (`exists_image`), so nothing is vacuous where the notion is used. For other maps it can be void,
and the notes say so. It asks nothing of u; unitarity comes in with `cylinder-net-covariant`.

**cylinder-net-covariant.** The covers of the Möbius group act on ℝ exactly as the lifts of `IsLiftedMobius`. A projective
representation V with V(g)A(O)V(g)* = A(gO) gives one unitary for each pair, so the source supplies this. It is weaker than
the source: no group law, continuity, positive energy or invariant vacuum. The deck pair (· − 2π, · + 2π) fixes every
cone, and u = 1 implements it, so the hypothesis is consistent at the seam.

**cylinder-net-time.** Time translation by s adds (s, s), and stripUnitary X s = e^{isD} for X = e^{−D}, because
g_s(x) = x e^{−is log x}. The sign agrees with W36 Proposition 8. The hypothesis also fixes the scale of D: one unit of time is
one radian of the circle. `net-dynamics` leaves that scale open.

**double-cone-left-arc.** For a box it is the image of (p_L, q_L), a proper arc since the length is in (0, 2π). For O_I it
is I. See B2 for the note.

**chiral-cylinder-net.** Locality: if two left arcs met, some y ∈ O₂ would have a deck translate with the same a_L as a
point x ∈ O₁, and the product of the differences would be 0, not negative. The deck maps lie in O₂, so this contradicts
O₁ ⊆ O₂′. The four claims hold. The time-zero net is the net itself, because the left arc of O_I is I. For a pair of lifts of
g_R and g_L the left arc of the image is g_L applied to the left arc, so U(g_L) implements the pair. For the pair
(· + s, · + s) the element g_L is mobiusRot s, so s ↦ U(mobiusRot s) implements time. The orientation agrees with the
positive rotation energy of `LocalMobiusNet`: increasing a_L is counterclockwise.

**The constant net.** For a commutative von Neumann algebra M the net A(O) = M is local, and u = 1 implements every pair and
every time. In both predicates of the time-zero net the union is M: every arc has an arc compactly inside it, and M ∪ M = M.

**The bridge to rotations.** The pair (· − 2πx, · + 2πx) moves the closed interval of a point by 2πx, so it maps O_I onto the cone
of mobiusRot(2πx) • I. The conclusion is literally the field `covariant` of `IsRotationCovariant`.

## The feeding modules

`fine-arc-generation.cells`. By induction on N. For N = 1 the family has one arc. In the step, strong additivity at the point
TurnPt(t_N) applies, because turn points are injective on an interval of length at most one turn, so removing that point
from TurnArc(t_0, t_{N+1}) leaves exactly the two arcs. True as stated.

`fine-arc-generation.fine`. For K compactly inside I take ε from the hypothesis and cut K = TurnArc(a, b) into N equal cells with
(b − a)/N < ε. Each cell lies in K, so it is in S, and `cells` puts B(K) in the bicommutant of the union over S. Inner continuity
gives B(I). The other inclusion is isotony. True as stated.

`fine-cone-cells.cells`. The pair comes from `mobius-lift.pair`, and `lift_image` lifts it. `fine_boxes` gives the box, and the
lift, the time translation and the closure of a lifted box (`closure_lift`) commute. The bound β′ − α′ < 2π holds because the
translated diamond lies in P. If α₁ ≥ β₁ there is no cell, which is harmless. True as stated. The order of quantifiers is what
the generation proof needs: one pair for the cone, then a threshold for each inner arc.

Both modules were accepted while this review ran. Their output statements are the ones checked here.

## The generation theorem

**Hypotheses.** Step ⟨1⟩5 uses isotony, covariance by g ("Use inner continuity and covariance by g"), inner continuity, repeated
strong additivity and the implementation of cylinder time ("the supplied covariance of physical cylinder time" in the review of L94).
These are the four hypotheses of the theorem together with isotony of the net.

| Hypothesis | Where the source has it |
|---|---|
| `hcov` | L94 §1, "covariant under the two lifted Möbius groups"; a consequence, since one unitary per pair is enough |
| `hin`, `hsa` | L94 §1 through L76 §1 and L38 §1, for the time-zero net; assumptions |
| `hV` | L94 §1, "D for its generator of cylinder time"; an assumption by ruling 10 |

None is stronger than the source. None hides the conclusion: `hin` and `hsa` speak about arcs at time zero, and `hcov` and `hV`
only say which algebra goes to which. The proof does not use locality (it is needed only for the time-zero net to be a
`CircleNet`), the vacuum, or any property of V(s) beyond `hV`. It uses `hcov` for one pair per cone. I do not claim that the
four hypotheses are independent of each other. They hold together in the constant nets and in the trivial chiral net.

**Proof.** Write D(α, β) for the lifted time-zero diamond and Λ for the union of the deck translates. Let W be the union in the
statement and W″ its bicommutant.

*Shifts.* If Λ D(α′, β′) ⊆ Λ D(α, β) with α′ < β′ and β − α ≤ 2π, then `subset_deck` gives an integer k with
α + 2πk ≤ α′ and β′ ≤ β + 2πk. Also Λ D(α + 2πk, β + 2πk) = Λ D(α, β), since the first diamond is δ^k of the second.

1. *W″ ⊆ A(O).* Let closure(O_J + (s, s)) ⊆ O. By `translate` and `exists_image`, O_J + (s, s) is a double cone, and `hV` gives
   V(s)B(J)V(s)* = A(O_J + (s, s)) ⊆ A(O) by isotony. Since A(O)″ = A(O), the inclusion follows.
2. *Choice of g.* Let O = ΛP with P the box of `double-cone`. Take I = TurnArc(0, 1/2), so O_I = Λ D(0, π). `fine-cone-cells.cells` for
   P and (α, β) = (0, π) gives lifted Möbius maps with g = φ_R × φ_L and gO_I = O. By `hcov` a unitary u implements
   (φ_R, φ_L), so A(O) = uB(I)u*.
3. *The family S.* Let S be the set of arcs K ⊆ I with uB(K)u* ⊆ W″. We check the hypothesis of `fine-arc-generation.fine`. Let K₀ be
   compactly inside I. By `arc-lifts.nested`, I = TurnArc(a₀, b₀) and K₀ = TurnArc(a′, b′) with a₀ < a′ < b′ < b₀ < a₀ + 1. The
   numbers a₀, b₀ need not be 0 and 1/2. As Λ D(2πa₀, 2πb₀) = O_I = Λ D(0, π), there is k with 0 + 2πk ≤ 2πa₀ and 2πb₀ ≤ π + 2πk.
   Put α₁ = 2πa′ − 2πk > 0 and β₁ = 2πb′ − 2πk < π. Let ε be the threshold of `cells` for (α₁, β₁). We show that ε/2π works for K₀.
4. *A short arc.* Let K = TurnArc(c, d) ⊆ K₀ with c < d < c + 1 and d − c < ε/2π. Then O_K ⊆ O_{K₀}, so there is an integer m with
   2πa′ + 2πm ≤ 2πc and 2πd ≤ 2πb′ + 2πm. Put c₁ = 2πc − 2π(m + k) and d₁ = 2πd − 2π(m + k). Then α₁ ≤ c₁ < d₁ ≤ β₁, d₁ − c₁ < ε and
   Λ D(c₁, d₁) = O_K. So `cells` gives α′ < β′ with β′ − α′ < 2π and s such that, for J = TurnArc(α′/2π, β′/2π),
   closure(O_J + (s, s)) ⊆ O and gO_K ⊆ O_J + (s, s).
5. *K ∈ S.* gO_K is a double cone by `exists_image`, so uB(K)u* = A(gO_K) ⊆ A(O_J + (s, s)) = V(s)B(J)V(s)* ⊆ W. As K ⊆ K₀ ⊆ I, K ∈ S.
6. *End.* By `fine`, B(I) = (⋃_{K∈S} B(K))″. Conjugation by u is an automorphism of the bounded operators, so it commutes with taking
   commutants, and A(O) = uB(I)u* = (⋃_{K∈S} uB(K)u*)″ ⊆ W″. ∎

*The version without closure.* Its union contains W, so its bicommutant contains A(O). The other inclusion is step 1, which
uses only O_J + (s, s) ⊆ O. ∎

The first version is W36 Proposition 8 word for word, and the second is the wording of L94 ⟨1⟩5. In Lean the proof from the
feeding statements took about 150 lines.

## The assembly

On top of these definitions the star assumes for a full net `A : CylinderNet H`:

1. `A.IsMobiusCovariant`;
2. for `B = A.timeZeroNet` the hypotheses of L38 and L76 that produce the code, or the code or the tower itself until
   `cyclic-vector-code-exists` is verified; `B.IsInnerContinuous` and `B.IsStronglyAdditive` are needed in any case;
3. `B.IsRotationCovariant R` and `NetDynamics A.vacuum R X`;
4. `A.IsTimeCovariant (stripUnitary X)`.

The conclusion for double cones is `generated_by_time_translates` with B(J) replaced by the recovered J*ℳ(J)J. Nothing awkward is
forced. Three remarks.

- The rotations can stay a hypothesis on B alone. That R(x) also implements the spatial pair on all double cones is true in the
  source but is not used. If it is assumed instead, the bridge gives the covariance clause and the other clauses stay.
- The light translations of L76 §1 are inclusions between M = B((0, ∞)) and M′, so they can be stated on B. They can also be
  stated by `Implements`: U₊(s) for the pair (id, φ_s) and U₋(s) for (φ_s, id), with φ_s the lift of x ↦ x + s that fixes the angle π.
  On the cone (−π, 0) × (0, π) of (0, ∞) the first moves only the a_L interval into itself, and the second does the same
  on the cone (0, π) × (−π, 0) of (−∞, 0). So isotony gives both half-sided inclusions, once M′ = B((−∞, 0)) is known, and
  U₊(s)U₋(−s) implements the spatial translation. Positivity, continuity, commutation and the invariant vacuum are extra.
- A chiral net enters as a `CylinderNet` through `chiral-cylinder-net`, with V(s) = U(mobiusRot s). One star for both inputs is
  possible. Its fourth hypothesis then reads U(mobiusRot s) = stripUnitary X s, that is, D is the rotation Hamiltonian, as in L94 §1.

## A nonconstant example

**Finite dimension is not enough.** If H is finite dimensional, every covariant net is constant. For double cones O₁ ⊆ O₂ some
lifted pair maps O₁ onto O₂, so A(O₁) and A(O₂) have the same dimension and are equal. Any two double cones are joined by a finite
chain in which neighbours contain a common double cone. So all algebras are one algebra M, and locality makes it commutative.
The nets of `exists_const` are therefore all the finite-dimensional examples. A one-parameter group V(s) that is norm
continuous acts trivially on such an M.

**A cheap example.** Let H = L²(ℝ), with ℝ the circle without ∞. For an arc I let N(I) be the bicommutant of the multiplications by
1_E, with E ⊆ I ∩ ℝ measurable, and put A(O) = N(left arc of O).

- *Net.* Isotony is clear, and all algebras lie in one commutative algebra, so locality holds.
- *Covariance.* For a matrix with rows (a, b), (c, d) put (uf)(x) = |a − cx|⁻¹ f((dx − b)/(a − cx)). This is a unitary by change of
  variables, since the derivative of the inverse map is (a − cx)⁻², and it carries 1_E to 1_{gE}. So N(gI) = uN(I)u*. Time is
  implemented by the u of mobiusRot s, and it moves N(I) to N(mobiusRot s • I).
- *Inner continuity.* 1_E is the strong limit of 1_{E ∩ Jₙ} for arcs Jₙ compactly inside I that exhaust I.
- *Strong additivity.* A point is a null set, so 1_E = 1_{E ∩ I₁} + 1_{E ∩ I₂}.
- *Not constant.* Let F and G be disjoint bounded sets of positive measure off I. The operator f ↦ ⟨1_G, f⟩1_F commutes with every
  generator of N(I), but not with 1_F. So 1_F ∉ N(I), while 1_F ∈ N(I₁) for every arc I₁ ⊇ F.

An example that uses both rays is L²(ℝ²), with the indicators of E × ℝ for E in the right arc and of ℝ × F for F in the left arc.

*Cost, an estimate.* 250 to 400 lines and one session: the unitary of the change of variables, the algebra generated by indicators,
which can start from `ForMathlib/LpIndicatorProjection.lean`, and the two predicates. With C2 nothing about the cylinder is added.
It is no example of a local Möbius-covariant net, since it is commutative and I claim neither positive energy nor a cyclic
vacuum. A noncommutative one, such as a free field, needs second quantisation over an infinite-dimensional space and costs far more.
I recommend the L²(ℝ) example. Its absence does not block the modules, because the constant nets show that the hypotheses can
hold together.

## Not checked

- The scratch proofs are not library files: no docstrings, no `check.sh`, no split into `Defs/` and `Results/`.
- The Lamport proofs of the two feeding modules, beyond the interfaces and the first steps of `fine-cone-cells`.
- The identification of the lifts with the universal cover of the Möbius group in Lean. It is used here only to say that the
  source supplies `hcov`.
- The example on L²(ℝ), the finite-dimensional remark and the remarks on the light translations are paper arguments, not Lean.
- Whether the four hypotheses of the generation theorem are independent.
- The analytic inputs L38 to L42, L57 and L76 beyond their statements of hypotheses. The four source notes are unchanged between
  a19ec78 and the present head of cft-anyons.
