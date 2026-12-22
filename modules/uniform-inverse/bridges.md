# What the bridges need and our nets do not carry

By the orchestrator of the star (Claude Opus 5.6), 2026-12-22, for the advisor. Nobody has reviewed this. It rests on the report of the tranche hypotheses, `audits/2026-12-22-net-hypotheses.md` (cited as NH, unreviewed), on
`audits/2026-12-22-hypotheses-on-a-known-net.md` (reviewed by Sol), on the blessed truths named below, and on L94 §1 and L76 §§1–2 at `a19ec78`. Bridge: "a net of L94 §1 has the property that the star assumes".

## 1. Short answer

| Bridge | Chiral case | Full case |
|---|---|---|
| `spatial` | nothing | nothing |
| `split` | no input on the net beyond the star. Haagerup's theorem and one or two more truths stay visible | **the split property itself** (a hypothesis of L94) |
| `rigid` | **finite two-interval index**; translations with positive generator can be derived | **finite two-interval index** and **the two light translations** of §3 |

- The full case needs positive energy only in the form of the two light translations, and only for `rigid`. Our `CylinderNet` with `IsMobiusCovariant` does not give them: it says that each single pair of lifted maps is implemented by some unitary, with
  no group law, no continuity, no invariance of the vacuum and no spectral condition.
- The index is the harder gap. The library has no notion of index, and no truth lets us replace it.
- Without any index theory, `rigid` can be stated in the shorter equivalent form of NH §3 (charge cancellation). It stays a hypothesis then.

## 2. `split`

Wanted: a unitary `W` with `W ab W* = a ⊗ b` for `a ∈ A(I₁)`, `b ∈ A(I₂)`, closures disjoint.

| Step | From | Carried by the star? |
|---|---|---|
| intermediate type I factor for `closure I₁ ⊆ I₂` | chiral: truth `trace-class-implies-split`. Needs `Tr e^{-βL₀} < ∞` for all `β > 0` | **yes**: `dynamics` and `U(rot t) = stripUnitary X t` give `L₀ = -log X`. To check: that "local conformal net" in the source is no more than `LocalMobiusNet` with a unique vacuum |
| | full: no theorem that starts from our fields (NH §4) | **no**: input `HasSplitProperty` on `A₀`, as in L94 |
| `A(I₁) ∨ A(I₂) ≅ A(I₁) ⊗̄ A(I₂)` | truth `split-tensor-product` with `haag` | yes |
| `Ω` cyclic and separating for the arc algebras | NH §5: from `dynamics`, `rotation`, `additive`, inner continuity, irreducibility and finite propagation of `stripUnitary X`. The chiral hypothesis or `IsTimeCovariant` gives finite propagation | yes in both cases, on paper. Module `finite-propagation-vacuum` |
| the isomorphism is implemented by a unitary | truth `haagerup-standard-form-spatiality`; `Ω` and `Ω ⊗ Ω` are cyclic and separating | yes; the truth stays a visible input |

`LocalMobiusNet` asks only that `Ω` is cyclic for the global algebra, so the third step is needed in the chiral case too. The light translations are not needed for it.

## 3. `rigid`

By NH §3 it is enough that every transportable localised `ρ` has a transportable localised `η` and an isometry `T` with `ρ(η(a))T = Ta`. That comes from `klm-sector-decomposition` (some irreducible summand of finite dimension) and
`klm-pct-sector-conjugates` (its conjugate). Both assume a completely rational line net with modular PCT. NH derives the localisation and the transport from the fields.

| Hypothesis of KLM | From | Carried? |
|---|---|---|
| duality, strong additivity, irreducibility on the line | `haag`, `additive`, `circle-net-consequences` | yes |
| split on the line | §2 | chiral yes, full by the input of §2 |
| **(d) finite index of `A(E) ⊂ Â(E)`**, `E` two bounded intervals with disjoint closures | a hypothesis of L94 | **no.** No definition of index in the library. The truth uses the minimal index |
| **modular PCT** | below | see below |
| separable `H` | `heat-separability` | yes |
| properly infinite arc algebras (KLM Appendix B, truth `klm-dhr-line-restriction`) | type III from positive energy | **no.** Chiral: a theorem on Möbius nets (read by NH: Longo, Lecture notes II, Prop. 6.2.9; no truth). Full: from the light translations, source to be found. The net must not be the trivial one |

**Modular PCT** (truth `klm-modular-pct`) follows as in L76 §2 from `borchers-half-sided-translations`, `tomita-modular-commutant-covariance` and the verified `half-line-reflection`, with `M = A((0,∞))` and `Ω` cyclic and separating for `M` (§2), from
two one-parameter groups:

1. `U₊, U₋ : ℝ → unitary`, strongly continuous homomorphisms, commuting, with `U_±(s)Ω = Ω`;
2. **generators `≥ 0`** for both;
3. `T(s) = U₊(s)U₋(-s)` moves the arcs of the line by `s`: `T(s)A(I)T(s)* = A(I+s)`;
4. for `s ≥ 0`: `U₊(s)MU₊(-s) ⊆ M` and `U₋(s)M'U₋(-s) ⊆ M'`.

- *Chiral.* `U₋ = 1`, `U₊(s) = A.U(translation by s)`. Carried: 1, 3, 4. For 2 we have positive **rotation** energy in the form "no negative character"; that this gives a positive translation generator is a standard fact on representations of PSL(2,ℝ), but it is not in the
  library, no truth states it, and L94 gives no reference for it. So one lemma or one truth is missing, and no input on the net.
- *Full.* Nothing of 1 and 2 is carried. The minimal form as a hypothesis on `A : CylinderNet H`: a structure with `U_R, U_L : ℝ → unitary (H →L[ℂ] H)`, each a strongly continuous homomorphism, commuting with each other, fixing `A.vacuum`, with
  `A.Implements (U_R s) (τ s) id` and `A.Implements (U_L s) id (τ s)`, where `τ s` is the lift of the translation `x ↦ x + s` that fixes the odd multiples of `π`, and with positive generators.
  Then 3 and 4 follow from the geometry of double cones, isotony, `haag` and inner continuity. The sign of `s` on the first ray has to be checked against `a_R = t - x` when the entry is written.
- `stripUnitary X` is no substitute. It is the cylinder time, a rotation of both rays, and not a translation of the line. In a representation of the two lifted Möbius groups its positivity would give that of the light translations, but the star has no such representation.

## 4. Proposal

1. Entry `cylinder-net-light-translations` (structure of §3) and entry `split-property`, both as hypotheses of the bridge modules only. The star itself does not change.
2. Order: `spatial` (written by the tranche hypotheses in Lean), `finite-propagation-vacuum`, `split` chiral, `split` full.
3. `rigid` in the form of charge cancellation in the star. A bridge from the index is worth a module only if the index can enter through a definition that a truth supports word for word.
4. Until then the honest reading of the star is: a theorem on nets that are spatially split and in which every charge can be cancelled.

Two examples for the docstrings. The two-dimensional constant diagonal net with constant words as code satisfies the hypotheses of `uniform-inverse-of-code` (`audits/2026-12-22-uniform-inverse-design.md` §3), so the conditional
theorem has an example with local algebras that are not scalar. It is reducible and not spatially split, so it is no example for the star.
