ACCEPT WITH CHANGES

## Findings

- **B — Connect the geometry to the time-zero arc API before assembly.** Use the image of
  `Set.Ioo α β` under `fun x ↦ netCayley.symm (Circle.exp x)` as the underlying set of a
  `ProperArc`, for `0 < β - α < 2 * Real.pi`. Prove that every proper arc has such endpoints,
  and that compactly nested arcs admit nested lifts with the inner closed interval inside the
  outer open interval. The image of the closed interval is the closure of the arc, by
  continuity and compactness. This is the radians version of `circleTurnPoint (x / (2 * Real.pi))`.
  `Defs/CellArc.lean` proves properness of the turn-coordinate image privately for general
  short intervals, and exposes `cellArc` for grid endpoints. L94 ⟨2⟩1 and ⟨2⟩QED need arbitrary
  arcs, including arcs through chart infinity and the arc produced by the equal-box formula.
- **B — Supply the remaining geometry at the assembly interface.** Record
  `closure (cylinderLift P) = cylinderLift (closure P)` for bounded boxes, since their closed
  deck translates are locally finite. It transfers the two lifted inclusions in `fine_boxes`
  to the cylinder, including compact containment. Record finite fine subdivision of any
  nondegenerate inner lifted arc. For each mesh bound ε choose N with
  `(β₁ - α₁) / N < ε` and take the N equal-length cells. Their closed intervals tile the
  inner interval. The interiors omit the cut points, which repeated strong additivity handles.
  The corresponding subdiamonds are used for algebra generation, although their union can
  miss off-diagonal points even for the identity map. A literal pointwise cover of the target
  cone is also available by taking all sufficiently small equal-sided boxes compactly inside
  the target, centering one at each point and applying the box formula and saturation.
- **B — Carry the lift itself into full-net covariance.** Ruling 10 requires the supplied net
  to identify time covariance for the actual pair `(· + s, · + s)` with conjugation by
  `e^{isD}`. Retain the lift when its projective witness is the identity. At s = 2π the
  diagonal pair translates cylinder time by 2π, while the spatial pair is the deck map.
  Assembly still needs isotony of double-cone algebras, covariance under the lifted pairs,
  identification of the algebra at each time-zero diamond with `B(I)`, the inner-continuity
  and strong-additivity hypotheses on `B`, and the recovered `B(I)` and physical dynamics
  from L94 ⟨1⟩4. Isotony gives the join of W36 Prop. 8 with either compact-closure or
  plain containment. Causal-complement covariance is available for the full-net interface.
- **B — Match the registry and Lean assertions.** `mobius-lift.translate` says which projective
  element is lifted. Export the equation with `mobiusRot t` as basic API or put it in the
  output. Likewise `cylinder-geometry.lift_image` states pointwise deck commutation in prose.
  Export that identity as basic API and cite it, or include it in the output. If the registry's
  universal-cover identification is used as a rule of `lifted-mobius-map`, name a `rules` file
  for it under `Results/Nets/` with its module dependencies, as prescribed by
  `lean/ARCHITECTURE.md`. The current outputs give the geometric consequences of the lift
  equation and leave that identification implicit.
- **C — Representation and registration.** `ℝ × ℝ`, `Prod.map`, and deck-saturated sets
  suffice for the geometry. The names fit their types. The five public definitions match
  the five registered declarations. `cylinderLift` saturates any set. Keep the size conditions
  explicit, or register a double-cone predicate to index the full net. `IsLiftedMobius` is a predicate.
  A later bundled group of lifts or public arc constructor would need its own entry.
  Put definitions and basic API in `Defs/` with narrow imports, module outputs in
  `Results/Nets/`, and use the database or module-output docstring tags.

## Definition checks

**cylinder-deck.** With T = 2π the inverse coordinates are t = (a_R + a_L)/2 and
x = (a_L − a_R)/2, so the deck map fixes t and adds kT to x. This is W36 §1.
L76 §1 orders its line-chart wedge coordinates as (t+x,t−x), so its right wedge
has negative R and positive L here. Its positive line translations are in an affine
chart. L94 §1 and ⟨1⟩5 adopt the cylinder geometry through W36.

**cylinder-double-cone.** W36 Lemma 6(1) matches saturation. In `cylinderDeck_disjoint`,
distinct L translates of an open interval of length ≤ T are disjoint, including at equality.
In `exists_subset_cylinderDeck_of_subset_cylinderLift` the nonempty box is connected, and
its intersections with the disjoint open sheets would separate it if it met more than one.
Crossing a chosen angular seam is allowed. Even when the L bound fails, the same arguments
work with a short R side. With both sides > T adjacent sheets can overlap.

**time-zero-diamond.** W36 §1 reflects the R interval, producing equal lengths β−α below T
for a proper arc and hence a double cone. For a time-zero slice point x, the spacelike
condition says x lies outside the closed interval with endpoints −b_R and b_L. Applying
this to each lifted arc gives the same two quadrants per sheet as applying it to its
diamond. The double complement below therefore proves causal completion of the slice.
`equal_box_eq_translate_timeZeroDiamond` is exactly Prop. 8's formula with the actual
lower corners u,v. Substituting s gives endpoints u,u+ℓ and v,v+ℓ, and when ℓ ≤ 0 both
sets are empty. For `exists_fine_equal_boxes` take the positive minimum coordinate clearance D
of the moved closed inner diamond. Uniform continuity makes each moved cell width < D/4.
Enlarge each from its lower corner by a left margin D/8 to a common length D/2.
This proves L94 ⟨2⟩2 with a common length for all cells on the fixed inner interval. These
containing boxes can overlap. An irrational aspect ratio precludes a finite congruent-square tiling.
When α₁ = β₁ the draft's cell condition is vacuous. In the L94 application strict
containment in a short target forces the resulting diamond length below T.

**cylinder-causal-complement.** For a saturated S, fixing one lift of b suffices by deck
invariance. The projection is open and locally a homeomorphism, so interior commutes
with its preimage. For nonempty P, a point spacelike to all of δᵏP lies either weakly
NW or weakly SE of it. The NW indices form a lower ray in ℤ and the SE indices an
upper ray. The last NW index m must be followed by an SE index m+1, giving precisely
the translates of [q_R−T,p_R] × [q_L,p_L+T] before taking interior. Local finiteness
and separation give the open-box formula in `cylinderCausalCompl_cylinderLift`
(W36 Lemma 6(3)). The endpoints in the closed boxes show why interior is needed.
For a diamond the new box is the diamond of (β, α+T). Twice gives δP and hence the
original saturation. For a nonempty box with a side > T the raw set is empty, and
with a side = T the raw set is at most a locally finite union of segments or points.
The open complement is empty in either case. The complement of ∅ is univ by vacuity.
`cylinderCausalCompl_image` generalizes (3) on the cover by preservation of both
coordinate signs and transport of interior by a homeomorphism. The periodicity
assumptions of `cylinderLift_image` give equivariance by integer iteration in both
directions, the extra fact for covariance on the cylinder.

**lifted-mobius-map.** For every g use the covering `Circle.isCoveringMap_exp` and
simple connectedness of ℝ. Two lifts differ by a continuous function into Tℤ, hence
a constant. The library acts by determinant-one fractional linear transformations,
with derivative 1/(cx+d)² in finite charts, and the Cayley angle increases there.
By using rotation charts at poles, lifts are locally increasing and hence strictly
increasing. The shift by T changes a lift by a constant mT with m > 0. If m > 1,
the intermediate value theorem and circle-map injectivity give a repeated circle
point in a single turn, a contradiction. Iteration then gives surjectivity. This
proves `strictMono_and_periodic`. For `exists_isLiftedMobius_image_Ioo`, choose
ordered projective endpoint representatives forming oriented bases, rescale to
equal determinant, and map one basis to the other. The increasing lift takes the
short open interval to the target up to an integer shift, which can be corrected.
Apply this independently to the reflected R interval and the L interval to get
`exists_liftedMobius_pair_image_timeZeroDiamond`, the cover form of W36 Lemma 6(2).
`netCayley_rot_smul` and `Circle.exp_add` prove `isLiftedMobius_add`, with witness
`mobiusRot s`, and the identity follows using g = 1. This agrees with
`IsRotationCovariant` after converting radians to turns. The action is
`(φR a_R, φL a_L)`, and commutes with the deck. Time +s uses the pair (+s,+s)
and spatial rotation +s uses (−s,+s).

## Not checked

Lean elaborated the draft through the wrapper with its 12 existing `sorry` warnings. Formal
proofs, the lift group's universal-cover identification in Lean, and the full-net interface remain open.
