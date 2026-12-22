# What the bridges need and our nets do not carry

**Status, 2026-12-22, evening: both bridges are verified in Lean, and the light translations are not needed.** The bridge `rigid` is `rigidity-from-finite-index`. It takes finite two-interval index and fields of the star, for the chiral and for the
time-zero net alike: no modular PCT, no positive energy, no light translations and no literature truth. The star for nets with finite two-interval index is `uniform-inverse-completely-rational`. The proof is route D of `modules/bridge-rigid/design.md`.
§§1, 3 and 4 below are the record of the route through Kawahigashi, Longo and Müger, which was not taken. What they say on a missing notion of index and on light translations is out of date. §2 stands.

By the orchestrator of the star (Claude Opus 5.6), 2026-12-22, for the advisor. Nobody has reviewed this. It rests on the report of the tranche hypotheses, `audits/2026-12-22-net-hypotheses.md` (cited as NH, unreviewed), on
`audits/2026-12-22-hypotheses-on-a-known-net.md` (reviewed by Sol), on the blessed truths named below, and on L94 §1 and L76 §§1–2 at `a19ec78`. Bridge: "a net of L94 §1 has the property that the star assumes".

## 1. Short answer (`rigid`: superseded)

| Bridge | Chiral case | Full case |
|---|---|---|
| `split` | no input on the net beyond the star. One truth stays visible: `trace-class-implies-split` | **the split property itself**, which is a hypothesis of L94 |
| `rigid` | **finite two-interval index**, nothing else on the net | **finite two-interval index** and **the two light translations** of §3 |

- `spatial` is no longer a property of the star (advisor, 2026-12-22).
- The full case needs positive energy only in the form of the two light translations, and only for `rigid`. Our `CylinderNet` with `IsMobiusCovariant` does not give them: it says that each single pair of lifted maps is implemented by some unitary, with
  no group law, no continuity, no invariance of the vacuum and no spectral condition.
- The index is the harder gap. The library has no notion of index, and no truth lets us replace it.
- Without any index theory, `rigid` can be stated in the shorter equivalent form of NH §3 (charge cancellation). That is the form in the star; it stays a hypothesis.

## 2. `split`

Wanted: a unitary `W` with `W ab W* = a ⊗ b` for `a ∈ A(I₁)`, `b ∈ A(I₂)`, closures disjoint. Modules `split-arc-algebras` and `spatial-split-from-split-property`, both verified. They prove:

> A rotation covariant, strongly additive, Haag dual net on a separable space with the split property (type I factors between nested arc algebras, the definition of D'Antoni, Longo and Rădulescu) is spatially split.

- This is the same for the chiral net and for the time-zero net. It uses no modular theory, no type III, no Haagerup theorem, no finite propagation and no property of the vacuum, so none of the truths that the first version of this file listed.
- Idea. If one arc algebra is scalar, all are, and Haag duality makes `H` one-dimensional. Otherwise a type I factor `F` with `A(J₀) ⊆ F ⊆ A(J)` contains infinitely many commuting non-scalar type I factors, so it is infinite, and `A(J)` contains
  isometries `s_n` with orthogonal ranges and `∑ s_n s_n* = 1`. Take `L₁ ⊇ I₁ ∪ J₁`, `L₂ ⊇ I₂ ∪ J₂` and `F` between `A(L₁)` and `A(L₂')`. Then `H = K₁ ⊗ K₂` with `a = α(a) ⊗ 1` and `b = 1 ⊗ β(b)`. The isometries of `A(J₁)` commute with `A(I₁)` and give a unitary `K₁ ⊗ K₂ → K₁` that carries `α(a) ⊗ 1` to `α(a)`.
  So `α` is unitarily equivalent to the identity representation on `H`, and `β` likewise.
- Chiral: the split property comes from the truth `trace-class-implies-split` (Buchholz, D'Antoni and Longo, arXiv:math-ph/0603083v2, Corollary 6.4, p. 20), because `dynamics` and `U(rot t) = stripUnitary X t` give `L₀ = -log X`. The
  source demands irreducibility, and it is needed: the constant net of the diagonal matrices on `ℂ²` has `L₀ = 0` and finite trace and is not split. For our net irreducibility follows from the uniqueness of the fixed direction in
  `dynamics`. The first version of this file cited Theorem 3.2 of D'Antoni, Longo and Rădulescu, whose definition of a net does not demand irreducibility; read that way the statement fails for the same net.
- Full: `HasSplitProperty` of the time-zero net is a hypothesis of L94 §1. No theorem that starts from our fields gives it (NH §4).
- The field `split` of `rational-vacuum-net` is therefore `HasSplitProperty`. The star assumes the split property as the literature defines it, and only `rigid` is left in conclusion form.

## 3. `rigid` (superseded, the route that was not taken)

By NH §3 it is enough that every transportable localised `ρ` has a transportable localised `η` and an isometry `T` with `ρ(η(a))T = Ta`. That comes from `klm-sector-decomposition` (some irreducible summand of finite dimension) and
`klm-pct-sector-conjugates` (its conjugate). Both assume a completely rational line net with modular PCT. NH derives the localisation and the transport from the fields.

| Hypothesis of KLM | From | Carried? |
|---|---|---|
| duality, strong additivity, irreducibility on the line | `haag`, `additive`, `circle-net-consequences` | yes |
| split on the line | §2 | chiral yes, full by the input of §2 |
| **(d) finite index of `A(E) ⊂ Â(E)`**, `E` two bounded intervals with disjoint closures | a hypothesis of L94 | **no.** No definition of index in the library. The truth uses the minimal index |
| **modular PCT** | below | see below |
| separable `H` | `heat-separability` | yes |
| properly infinite arc algebras (KLM Appendix B, truth `klm-dhr-line-restriction`) | `split-arc-algebras.isometries`, if the net is not the trivial one | yes, once that module is verified |

**Modular PCT** (truth `klm-modular-pct`), chiral case. The truth `mobius-net-modular-structure` gives it for an irreducible local Möbius net: the modular conjugation of an arc algebra acts as the reflection of the circle. Irreducibility, as uniqueness of the
invariant vector, follows from `dynamics`: a vector that `U` fixes is fixed by every `stripUnitary X t`, so by `X`, so it is a multiple of `Ω`. No translations are needed. So the chiral `rigid` lacks only the index.

**Modular PCT**, full case. It follows as in L76 §2 from `borchers-half-sided-translations`, `tomita-modular-commutant-covariance` and the verified `half-line-reflection`, with `M = A((0,∞))` and `Ω` cyclic and separating for `M`
(NH §5, on paper, from the fields and finite propagation), from two one-parameter groups:

1. `U₊, U₋ : ℝ → unitary`, strongly continuous homomorphisms, commuting, with `U_±(s)Ω = Ω`;
2. **generators `≥ 0`** for both;
3. `T(s) = U₊(s)U₋(-s)` moves the arcs of the line by `s`: `T(s)A(I)T(s)* = A(I+s)`;
4. for `s ≥ 0`: `U₊(s)MU₊(-s) ⊆ M` and `U₋(s)M'U₋(-s) ⊆ M'`.

- For a chiral net `U₋ = 1` and `U₊(s) = A.U(translation by s)` would do too. That positive rotation energy gives 2 is now the truth `mobius-positive-energy-equivalence` (Longo, Lectures on Conformal Nets, Part I, Prop. 1.4.1, p. 8).
- For a full net nothing of 1 and 2 is carried. The minimal form as a hypothesis on `A : CylinderNet H`: a structure with `U_R, U_L : ℝ → unitary (H →L[ℂ] H)`, each a strongly continuous homomorphism, commuting with each other, fixing `A.vacuum`, with
  `A.Implements (U_R s) (τ s) id` and `A.Implements (U_L s) id (τ s)`, where `τ s` is the lift of the translation `x ↦ x + s` that fixes the odd multiples of `π`, and with positive generators.
  Then 3 and 4 follow from the geometry of double cones, isotony, `haag` and inner continuity. The sign of `s` on the first ray has to be checked against `a_R = t - x` when the entry is written.
- `stripUnitary X` is no substitute. It is the cylinder time, a rotation of both rays, and not a translation of the line. In a representation of the two lifted Möbius groups its positivity would give that of the light translations, but the star has no such representation.

## 4. Proposal (points 2 and 3 superseded)

1. The field `split` as in §2 (done).
2. Entry `cylinder-net-light-translations` (structure of §3) as a hypothesis of a bridge module only. The star itself does not change.
3. `rigid` is charge cancellation in the star (done). No bridge from the index for now.
4. The reading of the star: a theorem on nets with the split property and charge cancellation.

The advisor approved all four points on 2026-12-22.

Two examples for the docstrings. The two-dimensional constant diagonal net with constant words as code satisfies the hypotheses of `uniform-inverse-of-code` (`audits/2026-12-22-uniform-inverse-design.md` §3), so the conditional
theorem has an example with local algebras that are not scalar. It is reducible and not spatially split, so it is no example for the star.
