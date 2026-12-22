# Review 1 of ultralocal-net-exists
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-22.

Verdict: ACCEPT

No blocker and no major. The two minors are in notes, which say more than is proved. The statements and the proof are right.

The statements of `exponential-vectors`, `exponential-algebra-rules` and `arc-projection-rules` are taken as given.

## Findings

1. **minor**, `db/definitions/examples.toml`, `ultralocal-net`, notes: "An example that the hypotheses of the star are consistent on an infinite-dimensional space". This is the claim on paper of `audits/2026-12-22-ultralocal-net.md`. This module gives Haag duality, strong additivity and the rotations. The heat, the implementers, the split and charge cancellation of `rational-vacuum-net` are not in it.
   *Repair*: "Meant as an example that the hypotheses of the star are consistent on an infinite-dimensional space. In modules so far: Haag duality, strong additivity, irreducibility and the rotations (ultralocal-net-exists). The other fields are proved on paper only." Update it as the modules land.
2. **minor**, `module.toml`, notes: "a net on an infinite-dimensional space". It is true that `H` has infinite dimension, but no output of this module or of its input modules says so. The output `noncommutative` alone gives dimension at least two.
   *Repair*: add "(on paper: the exponential vectors of distinct functions are linearly independent)". If the example is to be quoted in Lean as infinite-dimensional, some module needs the output `¬ FiniteDimensional ℂ H`.
3. **nit**, same notes of `ultralocal-net`: "The net exists and is determined by e (ultralocal-net-exists)". The output `exists` starts from a given exponential map, and uniqueness is no output. *Repair*: "The net is determined by e, by this definition. It exists for every exponential map (ultralocal-net-exists), and exponential maps exist (exponential-vectors.exists)."
4. **nit**, same notes: "one Bose mode for each square integrable function on the circle". The modes belong to the vectors of an orthonormal basis. *Repair*: "one Bose mode for each vector of an orthonormal basis of `L²(ℝ/ℤ)`".
5. **nit**, module docstring of `Defs/UltralocalNet.lean`: "consists of all operators on the Fock space of the functions supported in the arc". These act on the first tensor factor of `H`. *Repair*: add "acting on the first factor of the space".
6. **nit**, for the Lean prover. In <2>2 of <1>5, `star_sub` and `IsSelfAdjoint.sub` do not apply directly to operators on `TurnL2`: the `star` instances are not matched. State the step for projections on an abstract Hilbert space and apply it. That compiles. In <1>6 take `ProperArc.positiveHalfLine` for `I`.

## The definition ultralocal-net, text against Lean

- The three fields are the three conditions of the text: `e` is exponential, the algebra of every arc is the exponential algebra of its projection, and the vacuum is `e 0`.
- `IsUltralocalNet e A` determines `A` for given `e`. I proved in Lean that two such nets are equal. The other two fields of `CircleNet` are propositions.
- It is a proposition about a given net and carries no existence claim. Isotony and locality come from `CircleNet` and are proved in <1>2.
- `turn-space`, `arc-projection` and `turn-translation` are read in `modules/arc-projection-rules/review-1.md`: text and Lean agree, with total mass one and the sign of `mobiusRot`.
- *Claims.* The definition, the module docstring and the notes all say that this is not a conformal field theory. The three reasons given are right: type I arc algebras, a vacuum that is not cyclic for them, rotations with both signs. No output claims positive energy or cyclicity.

## Checked

- *Outputs in Lean.* With the input statements taken as `sorry`, I proved all six outputs in Lean from their types, along the steps of the proof, with no other gap. So the types fit together, and no hypothesis is missing. This covers `exists` (isotony, locality, norm of the vacuum), `haag`, `additive`, `irreducible`, `noncommutative` and `rotations`.
- *Types against statements.* Each of the six says what its `statement` says. `rotations` is for any `u` with `IsTurnTranslation u`, which is the unique family of `arc-projection-rules.translations`. The text of `rotations` in `lamport.tex` is the same.
- *Locality*, <1>2 <2>3: the disjointness is used for the pair `J, I`, and `(1 - P_J)P_I = P_I` is the hypothesis `Q * P = P` of `mono` with `Q = 1 - P_J`.
- *Strong additivity*, <1>5: commutation of `P₁` and `P₂` follows from the formula for `P`. `Q = (1 - P₁)P₂` is a projection with `P₁Q = 0`, which is the hypothesis `P * Q = 0` of `add` in the right order. `P₂Q = Q` is the one of `mono`. `p = ∞` needs no separate case.
- *Rotations*, <1>8: `Γ` is chosen once, before `u`, and is a group homomorphism, so the group law, the period and the continuity hold for the same `R`. The covariance has the sign of `circle-net-rotations`. No sign of the generator is claimed.
- *Remark.* `circle-net-consequences.inner` is verified and has exactly the hypotheses strong additivity and rotation covariance.
- *Inputs.* The cited modules and definitions and the declared inputs are the same list.
