# G9: independent reading of the definitions and statements

Reader: Claude Opus 5.6, 2026-12-23. Read at commit 826e1fb9 of `t3/product-cylinder-net`. The branch moved to
2be147f6 meanwhile: only private imports and the proof of one `sorry` changed, no statement.

**Result: no blocker, no major, one minor, six nits.** All signs agree. No `sorry` statement is false or vacuous.

My Lean files are in the worktree under `scratch/reader/`. "Lean" below means proved there with the three standard axioms;
"paper" means argued by hand only.

| File | What it proves |
|---|---|
| `A_Defs` | r(0,1) = (−1,0); right arc of a box is the image of its first side; Haag duality of A ⊠ B and of the reflected net; rotations of the reflected net; `twoArcDual` without any admissible arc is B(H) |
| `B_Implements` | the statement of `tensorCylinderNet_implements`, in full; the rotation (· − 2πx, · + 2πx) |
| `C_Arcs` | the statement of `arcs_le_of_tensorCylinderNet_algebras_le`, up to one `sorry`: a nonempty open subset of the circle contains a proper arc |
| `D_Chiral` | the even fermion net on one light ray already satisfies the full case (see M1) |
| `E_Reflect` | r g r is in `circleDiffeoGroup`; the two-interval index goes over to the reflected net |

## 1. Definitions against their texts: agree

- `circleReflection`: x ↦ −x, ∞ ↦ ∞. C(x) = (1+ix)/(1−ix), so C(−x) = C(x)⁻¹ and θ ↦ −θ. As in the text.
- `CircleNet.reflect`: A(rI), same vacuum, an involution. As in the text.
- `CircleNet.tensor`: both factors at the same arc, vacuum Ω ⊗ Ω'. As in the text.
- `DoubleCone.rightArc`: the image of the first coordinate a_R, so the mirror image of `leftArc`, which uses `x.2`.
- `CircleNet.tensorCylinderNet`: first net at the left arc, second at the right arc. As in the text.
- The `lean_form` entries are the Lean terms, with proofs elided.
- No duplicate. Searched the library for reflections, `onePointCongr`, `Prod.swap` on cones, first projections of cones and
  uses of `vonNeumannTensor`; Mathlib for reflections or conjugations of `Circle` and `OnePoint`, and for uses of
  `VonNeumannAlgebra` (one file, no tensor product). `CircleDiffeo.lean` has the same inversion in an unnamed example.
  `half-line-reflection` is about antiunitaries and is something else.

## 2. Signs, derived from the definitions

Coordinates a_R = t − x, a_L = t + x. The deck map (a_R − 2πk, a_L + 2πk) fixes t and shifts x by 2πk. Spacelike means
Δa_R Δa_L < 0, that is Δt² < Δx².

| Question | Paper | Lean statement |
|---|---|---|
| Cone of I | all angles between −a_R and a_L over I; at t = 0 it contains (−θ, θ), θ over I | same |
| Left arc | I | `leftArc_timeZeroCone` |
| Right arc | a_R = −θ, so rI | `rightArc_timeZeroCone` |
| Spacelike cones | equal right angles give Δa_R = 0 after a deck map, and the product is not < 0; so the right arcs are disjoint | `rightArc_disjoint` |
| Time-zero net | A(I) ⊗ B(rI) | `A.tensor B.reflect` |
| Pair (φR, φL) over (gR, gL) | O'_L = gL O_L, O'_R = gR O_R, so U_A(gL) ⊗ U_B(gR) | `tensorCylinderNet_implements` |
| Time by s, (· + s, · + s) | U_A(rot s) ⊗ U_B(rot s) | `tensorCylinderNet_isTimeCovariant` |
| Rotation by x turns, (· − 2πx, · + 2πx) | gL = rot(2πx), gR = rot(−2πx), so U_A(rot 2πx) ⊗ U_B(rot(−2πx)) | `hRot` |

- `IsRotationCovariant` wants Ad R(x) to take the algebra of I to that of rot(2πx)I. On B(rI) this needs rot(−2πx), because
  r rot(θ) = rot(−θ) r. So `hRot` and `hB.reflect` (rotations x ↦ Rot(−x)) fit each other.
- `stripUnitary X t` solves U X = X e^{−it log X}. With X = e^{−L₀} it is e^{itL₀}, the sign of positive energy. For X ⊗ Y it
  is e^{it(L₀ + L̄₀)}, and the rotation is e^{2πix(L₀ − L̄₀)}. The left mover φ(t+x) goes to φ(t+x+s) under e^{isL₀}, so time and
  space translation have the usual signs.
- The two arcs cannot be exchanged unnoticed: the time-zero net would then be A(rI) ⊗ B(I), and `hRot` would need the
  opposite sign.

## 3. Locality, duality, isotony, wide cones: hold

- Haag duality: (A(I) ⊗ B(rI))' = A(I)' ⊗ B(rI)' by `commutant_vonNeumannTensor`, = A(Iᶜ) ⊗ B((rI)ᶜ) = A(Iᶜ) ⊗ B(r(Iᶜ)), since r is
  a homeomorphism. It is the same r that comes from a_R = −x.
- Locality: spacelike cones have disjoint left arcs and disjoint right arcs, and tensor products of commuting algebras commute.
- Isotony: both arcs are images of the cone, so they are monotone.
- Wide cones: each side is shorter than 2π, so each arc is proper. Deck maps change a_R and a_L by multiples of 2π, so the arcs
  do not depend on the sheet or on the box that presents the cone. A cone never meets its deck translates.
- O and O + (2π, 0) are different cones with the same algebra. That is right for two chiral halves, since a full turn acts
  trivially, and it does not conflict with locality. The notes of `product-cylinder-net` say so.

## 4. The statements with `sorry`: all true, none vacuous

Every net has a unit vacuum, so H = 0 does not occur for nets. The trivial net and the even fermion net satisfy the hypotheses.

- `IsHaagDual.tensor`: Lean.
- `IsStronglyAdditive.tensor`, `twoArcAlgebra_tensor`: paper. If x ∈ S'' with S closed under adjoints, then x ⊗ 1 ∈ (S ⊗ 1)'', because
  the matrix entries of an operator that commutes with S ⊗ 1 lie in S'. Any arcs, any dimension.
- `twoArcDual_tensor`: paper. Both sides are the commutant of (⋁A(J)) ⊗ (⋁B(J)). With no admissible J both are B(H ⊗ K).
- `IsRotationCovariant.tensor`: paper. Continuity from density and the bound on the norms.
- `IsCompletelyRationalVacuumNet.reflect`: paper, with rotations, duality, index and r g r in Lean. The implementers are U(rgr),
  the lifts −F(s, −t). `NetDynamics` asks only that the rotations commute with X, so the sign is harmless.
- `NetDynamics.exists_hilbertBasis`: paper. X is positive and of trace class, so it is diagonal; injective and X ≤ 1 give E ≥ 0; the
  eigenvalue 1 has multiplicity one, so the vacuum can be a basis vector. A one-dimensional H gives one energy, 0.
- `NetDynamics.tensor`, `stripUnitary_map`: paper. Energies E_i + E'_j. X ⊗ Y has dense range, so the choice in `stripUnitary` is unique.
- `LocalImplementers.tensor`: paper, for any subgroup G.
- `IsProjectivelyContinuous.tensor`: paper. This is not formal, since moduli of sums are not controlled by moduli of the terms. But
  continuity of all moduli gives phases z_s with z_s U(h s) → U(h s₀) strongly, the same for V, and the products converge. H = 0 or K = 0
  is trivial.
- `IsTypeIFactor.tensor`, `HasSplitProperty.tensor`: paper. (B(K₁) ⊗ 1) ⊗ (B(L₁) ⊗ 1) is B(K₁ ⊗ L₁) ⊗ 1 after exchanging the middle
  factors. True for H = 0 as well. One universe for H and K is needed because `IsTypeIFactor` quantifies over it.
- `exists_tensor_right`, `_left`: paper. W(ξ ⊗ e_k) = s_k ξ is unitary and Ad W* ∘ E ∘ Ad W has all the properties; every real c survives.
  The hypothesis on the isometries is needed for the constant: for the normalised trace M_n → ℂ, c = 1/n, the maximally entangled
  projection p has (E ⊗ id)(p) = n⁻², so the constant fails for n ≥ 2. If K is a line, s = 1. If K = 0, `hsum` forces H = 0.
- `exists_tensor`: paper. `0 ≤ c₂` suffices, with E₁ ⊗ id first and id ⊗ E₂ second. No sign of c₁ is needed.
- `hasFiniteTwoIntervalIndex_tensor`: paper. If no arc algebra is scalar, `split-arc-algebras.isometries` gives the isometries. If one is,
  all are, and Haag duality makes the space a line, where the two algebras agree. No case is missing.
- `tensorCylinderNet_implements`: Lean. φR and φL need not be continuous.
- `arcs_le_of_tensorCylinderNet_algebras_le`: Lean up to the one geometric step above. A proper arc is regular open, so O_L ⊄ O'_L leaves an
  arc L ⊆ O_L that misses O'_L; two elements of A(L) that do not commute give the contradiction.

## 5. The headline theorem: no hypothesis lost or strengthened

- Part (full) asks for `IsCompletelyRationalVacuumNet A.timeZeroNet Rot X`, `A.IsMobiusCovariant` and
  `A.IsTimeCovariant (stripUnitary X)`. `tensorCylinderNet_hypotheses` gives exactly these three for
  X ⊗ Y, and `exists_hasLatticeClauses_majorana_tensor` passes them on unchanged.
- hA, hX (and hB, hY) are the two hypotheses of part (chiral), unchanged. `Rot` is determined by `hRot` and always exists.
- The statement fixes B and Rot by equations, so the existential is not weaker than its docstring.
- The new docstrings do not overclaim. They exclude the diagonal theory, the critical Ising model and claims on sectors.

## Findings

- **M1, minor.** `Results/Fusion/UniformInverseCompletelyRational.lean:33`: "In the full case only the trivial net on `ℂ` is known in Lean to
  satisfy all hypotheses." This is false once the branch is merged, and it is already too strong: `D_Chiral` derives a non-commutative example
  with trivial right light ray from lemmas on `main`. Repair with the merge: name `CftAnyons.exists_full_example`.
- **N1, nit.** Notes of `reflected-net`: "have negative energy" should be "have energy ≤ 0", and "not a local-mobius-net with the
  reflected representation" is wrong when the rotations act trivially, as on the trivial net. Add "unless the rotations act trivially".
- **N2, nit.** Notes of `double-cone-left-arc` (`db/definitions/cylinder.toml:99`): "Used for the example chiral-cylinder-net only" is out of date.
- **N3, nit.** `exists_full_example`: "The example is the tensor product of two chiral halves" is not in the statement. "The proof takes" would be
  exact, as in `exists_chiral_example`.
- **N4, nit.** `exists_hasLatticeClauses_majorana_tensor` drops the second conclusion of part (full), the generation of the double-cone algebras.
  The module notes say so, the docstring does not.
- **N5, nit.** `vonNeumannTensor_mono` and `commute_of_mem_vonNeumannTensor` are general and belong in `Defs/VonNeumannTensor.lean`.
- **N6, nit.** `python3 scripts/db.py check` reports one error at the time of reading: a raw `\mathcal` in `modules/tensor-net/lamport.tex`.

## Not checked

The interfaces under `modules/` were only skimmed, and the Lamport proofs not read. Facts about the even fermion net were taken from the library.
