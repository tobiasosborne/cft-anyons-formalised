# Definitions of the limit of a local lattice model (L83): independent reading

Reader: Claude Opus 5.6, 2026-12-23, without the author's context. I read the definitions and statements, not proofs (they are `sorry` on purpose).

- **Read.** `origin/t3/lattice-limit` at 1d6a2fd2: `Defs/LocalInteraction`, `Defs/LimitNet`, `Results/Limits/{LiebRobinson, HeatSelection, CollarRepresentatives, WeakLimitSelection, LatticeLimitNet}`;
  `db/definitions/lattice-net.toml`; the five interfaces; upstream `research/local-time-limit.md` (L83) and its review. Paths are relative to `lean/CftAnyons/` unless they start with `db/` or `modules/`.
- **Afterwards** I compared with b3828f10 (09:27), which appeared while I was reading. The definitions are the same. Two statements changed; finding 1 says how.
- **Checked in Lean**, in scratch files outside the repository, against the oleans of the branch. "Lean" below means: proved there, with `propext, Classical.choice, Quot.sound` only. Everything else is a paper argument, and says so.

## Verdict

**All definitions: accept**, one of them (`IsBoundedBy`) with a small change. **The final statement `exists_lattice_limit_net`: accept.** It is as strong as L83.3 with (5) and (6), and I found no false case.

**One auxiliary statement was false as written at 1d6a2fd2:** `HeatLimit.exists_fullOutput_of_average` (module `collar-representatives`). Its prover found the same gap independently (note in the interface), and it is repaired at b3828f10. I accept the repaired statement. No blocker and no major finding is open.

| Declaration | Verdict |
|---|---|
| `LocalInteraction` | accept |
| `LocalInteraction.hamiltonian` | accept |
| `LocalInteraction.evolution` | accept |
| `LocalInteraction.IsBoundedBy` | **change** (finding 2, minor) |
| `LocalInteraction.IsUniformlyLocal` | accept; database note to be reworded (finding 3) |
| `HeatLimit.comap` | accept |
| `HeatLimit.localLimits` | accept |
| `HeatLimit.limitNet` | accept |
| `HeatLimit.CapturesWeakLimits` | accept |
| `lieb-robinson.*`, `heat-selection.*`, `weak-limit-selection.*` | statements accepted |
| `collar-representatives.representatives` | **rejected at 1d6a2fd2** (finding 1, blocker); accept at b3828f10 |
| `lattice-limit-net.{isotone, local, inner, propagation, collar}` | accept; one unused hypothesis (finding 4) |
| `lattice-limit-net.main` | accept |

## Findings

**1. Blocker at 1d6a2fd2, repaired at b3828f10. `Results/Limits/CollarRepresentatives.lean`, `HeatLimit.exists_fullOutput_of_average`, and `modules/collar-representatives/module.toml`: false for a countably generated filter that does not leave every index.** (Lean: the statement at universe level 0 implies `False`.)

- *Counterexample.* l = `pure 0` on ℕ, K_i = 𝓗 = G = ℂ², all isometries the identity, all heats X = diag(1, e⁻¹). B = b = the swap of the two basis vectors, S_i = {C : C ≠ B}, s₀ = 1.
  The average of B over [−s, s] is (sin s / s)·B ≠ B, a contraction in S_i, so the hypothesis holds with C_i = the average and error 0. Full output along `pure 0` forces C₀ = B, and B ∉ S₀.
- *Why.* The proof lets the width go to zero along the filter. That needs a decreasing sequence of sets of l with empty intersection. For sequences, as in L83.1, it exists.
- *Repair at b3828f10.* The sets S_i are closed, and the filter is arbitrary. True (paper): the contractions in S_i form a compact set, nonempty by the hypothesis at s = s₀/2.
  Take C_i there with the least weighted sum of the errors for b and b† on a dense sequence of 𝓗. Compare with the C_i^s: along l the least error is at most the error of b_s against b, up to o(1), and that tends to 0 with s.
  Uniform boundedness gives all vectors. No countability of the filter is used, and `smeared-convergence.convergence` asks for none. The counterexample fails now, because {C : C ≠ B} is not closed.
- *Application.* `lattice-limit-net.collar` lost `[l.IsCountablyGenerated]` in the same commit. That is right: subalgebras of a finite-dimensional B(K_i) are closed. Its old statement was true as well, since the mesh forces every index out of the filter. `main` was never affected.

**2. Minor. `Defs/LocalInteraction.lean`, `IsBoundedBy.card_le`: junk value for infinitely many labels.** `[Fintype T]` is not an argument of `IsBoundedBy` (`#check`), and `Nat.card` of an infinite set is 0.
So for T = ℕ, all supports equal to one point and all terms 0, the interaction has overlap g = 0 (Lean). The database says "with finitely many labels".
Every theorem here has `[Fintype T]`, so nothing is wrong today. *Repair:* `{y | (Φ.supp y ∩ Φ.supp z).Nonempty}.encard ≤ g`, or add `[Finite T]` to the structure.

**3. Minor. A negative claim that the source does not make.** `db/definitions/lattice-net.toml`, note of `uniformly-local-family`: "The models of the uniform inverse theorem (L94) are not uniformly local; the source says so". The docstring of `exists_lattice_limit_net` (`LatticeLimitNet.lean:125`) and the notes of `modules/lattice-limit-net/module.toml` say the same.
L83 says only: "The support and coupling estimates of the sparse constructions **alone do not meet (2)**." That the models fail (2) for every choice of mesh and constants is not proved.
*Repair:* "The estimates for the models of the uniform inverse theorem do not give these bounds, so the theorem is not claimed for them."

**4. Nit. `Results/Limits/LatticeLimitNet.lean`, `coe_limitNet_eq_iUnion`: the hypothesis `h𝓐` (monotone stage algebras) is not needed.** If closure O ⊆ U is compact, put V between them; the same O and the same B_i show that b is a local limit of V (Lean). Remove it, also from the interface `inner`.

**5. Nit. `Defs/LimitNet.lean`, docstring of `localLimits`:** the tag is `db: limit-net`; the entry is `local-limits`.

**6. Nit. `exists_lattice_limit_net` drops `J' (ell2Basis S k) = ell2Basis ℕ k`,** which `heat-selection` proves and the source has ("J its inclusion"). One more conjunct costs nothing.

**7. Nit. The second equality of (5) is not stated as an equality.** It follows from `CapturesWeakLimits` (section 3). A short lemma, "`limitNet U` is the bicommutant of the weak limit points from regions compactly inside U", would make (5) visible to a reader.

**8. Nit. `db/definitions/lattice-net.toml`, note of `local-interaction`:** "nothing is lost" needs sites at distinct points of X. Two sites at one point become one, and terms on them then overlap and count in g.

## 1. Definitions, unfolded

- **`LocalInteraction`.** `alg` is isotone (order homomorphism), unital (star subalgebra), commuting on disjoint sets. `commute` with S = ∅ says that `alg ∅` commutes with every `alg S`, itself included. The source has the same consequence. Terms with empty support are allowed (the source has Z ≠ ∅); they commute with everything local, so they do no harm.
- **`hamiltonian`.** Terms with support *contained* in U, as in L83.2. For U = X it is the sum of all terms.
- **`evolution`.** e^{itH} A e^{−itH}, the sign of the source. For the finite heats X = e^{−θ(H−e)} the library has `stripUnitary (exp (-H)) t = exp (i t H)`, so `timeTranslate X (t/θ)` is `evolution univ t`; the scalar e drops out. The factor t/θ in `propagation` is right, and so is `timeTranslate Q t` with Q = e^{−D} in `main`.
- **`IsUniformlyLocal`.** (2) of the source. The bounds hold at every index, as in the source. a_i > 0 is a field, so r·a_i > 0 and J/a_i is no junk value. No monotone mesh is asked, which is more general.
- **`comap`.** All fields are carried along; the convergence is composed with φ → l. Nothing about φ beyond that is needed.
- **`localLimits`.** Quantifiers in the right order: one O for the whole family. The bound is uniform over all indices (field `bound` of `FullOutput`). O = ∅ is allowed, so the scalars always belong to it. For l = ⊥ every operator is a local limit; `local` therefore needs `[l.NeBot]`, and has it. `isotone`, `inner` and `propagation` remain true for l = ⊥.
- **`limitNet`.** `StarSubalgebra.centralizer` adds the adjoints, and `localLimits` is closed under adjoints already, so this is the plain bicommutant, as `coe_limitNet` says.
- **`CapturesWeakLimits`.** `l'` is proper and finer than l; without `NeBot` it would ask that every operator be a full output limit, but it is there. The inner-product slot of `HasWeakLimit` is right: ⟪Jη, j B j† J ξ⟫ → ⟪η, b ξ⟫.
  A subsequence ψ is the filter `map ψ atTop`; the family is extended by 0 outside it. So the definition covers all subsequential weak limits. For l = ⊥ it is void, which is harmless.

## 2. The theorem statements

**Lieb–Robinson, `commutator`.** Re-derived on paper by Grönwall. Let F_z(t) be the supremum of ‖[τ_t(B), A]‖ over contractions B in `alg (supp z)`, and D_z = dist(supp z, O).

- F_z(t) ≤ F_z(0) + 2 Σ_y ‖h_y‖ ∫ F_y, over the at most g labels y inside U that meet z. F_z(0) ≤ 2‖A‖, and F_z(0) = 0 if supp z ∩ O = ∅.
- If y meets z then D_z ≤ D_y + R. So G = sup_z e^{D_z/R} F_z satisfies G(t) ≤ 2‖A‖ + 2e·g·b ∫ G, hence F_z(t) ≤ 2‖A‖ e^{2e g b|t| − D_z/R}. This is the stated constant.

**`collar`.** Only terms with a point outside U contribute. Such a support has distance ≥ ℓ − R from O. Duhamel gives 2|t| Σ‖h_z‖ ‖A‖ e^{1 − ℓ/R + 2e g b|t|}, as stated.

**`uniform`.** With R = r a, b = J/a the exponent is 1 − (ℓ − v|t|)/(r a), v = 2e r g J. For |t| ≤ S and vS < ℓ the bound tends to 0, because a·log(1 + Σ‖h‖) → 0.

Degenerate cases, all true:

| Case | Reason |
|---|---|
| t < 0 | reverse all signs; only \|t\| enters |
| d or ℓ negative | d ≤ D_z holds, the bound gets weaker |
| O empty, d or ℓ arbitrarily large | A ∈ `alg ∅` commutes with everything; the left side is 0 |
| supp z empty | B ∈ `alg ∅`; the left side is 0. Here g = 0 is possible |
| U = X, or X ∖ U empty | the two evolutions agree |
| R tiny | forces supports of tiny diameter; if all diameters are 0, a chain of overlaps stays at distance 0, and the commutator vanishes for d > 0 |
| T empty (then b < 0 is possible) | no z in `commutator`; both sides are 0 in `collar` |
| S < 0 in `uniform` | no t to test |

Numerical test on a ring of 7 qubits with random terms, five sets U, six times of both signs: largest ratio of left to right side 0.64 for `commutator`, 0.12 for `collar`. This is a sanity check, not a proof.

**`heat-selection`.** True (paper). The k-th eigenvalue satisfies e^{−βE_k} ≤ Z/(k+1), so the tail at t > β is uniformly small. K_n = 0 is excluded by the ground vector. S is not empty since E_k = 0 for some k. S finite, or one point, is allowed.
S cannot be chosen too small, because trace-norm convergence fixes the limit heat.

**`weak-limit-selection`.** True (paper). 𝓗 is separable since it carries an injective trace-class heat, so the unit ball is compact and metrisable in the weak operator topology. The sets S k n need not be closed, since approximants with error 1/n suffice.

**`lattice-limit-net.collar`.** True (paper). O need not be open. For finding 1 see there.

**`propagation`.** True for every filter (paper). For a generator from O₁ with closure O₁ ⊆ O, compactness gives δ > 0 such that the closed (v|t| + δ)-neighbourhood of O₁ lies in U. The restricted evolution in the open (v|t| + δ)-neighbourhood gives the representative.

**The hypotheses of `main` are consistent.** The empty interaction on a point satisfies `IsUniformlyLocal` (Lean); with e = 0, Z = 1 the others are immediate. Section 4 has a real example.

## 3. The final theorem against L83.3

**Same or stronger.**

- *All open sets instead of a basis: correct.* If closure O is compact and inside U, finitely many basis sets with closures in U cover it, and their union B is in the basis. Then M(O) ⊆ M(B) by isotony. So both families generate the same algebra (paper).
- *All sets, not only open ones,* in isotony, locality and in the source region of (6). Locality asks for disjoint sets, without separation.
- *(6).* For X compact, U open and ρ = v|t| ≥ 0, "closed ρ-neighbourhood of O ⊆ U" is equivalent to "there is ℓ > ρ with dist(x, y) ≥ ℓ for all x ∈ O, y ∉ U", that is ρ < dist(O, X∖U), with distance ∞ if O or X∖U is empty (Lean, for pseudometric X).
  The case v|t| = ℓ is excluded, as the source demands.
- *One comparison for all t > β,* with one 𝓜. `limitNet` does not depend on the temperature, only on the isometries.

**(5), 𝓦 = 𝓡.** `CapturesWeakLimits` gives it. Every weak limit point of contractions from O with closure O ⊆ U is a local limit of U: insert V between O and U (Lean). The other inclusion is rescaling by the bound.
One subsequence serves all pairs of open sets, since a basis set fits between O and U.

**Use for L83.4.** Strong enough (paper). The step needed is 𝓦(M({h<s})) ⊆ 𝓡(M({h<s′})) for s < s′. Both sets are open and closure {h<s} ⊆ {h ≤ s} ⊆ {h<s′}, so this is `CapturesWeakLimits` word for word. The other inputs are L78.3 and a statement on monotone families.
The property also passes to further subsequences, and `limitNet` does not change under them. Because all open sets are treated at once, the level sets of any function are covered without adding them to a basis.

**Losses.** I found these and no others.

1. J′ is an arbitrary isometry; the source has the inclusion (finding 6).
2. (5) is implied, not displayed (finding 7).
3. The energies are not listed in increasing order, S is not said to be an initial segment, and convergence of the individual eigenvalues is not stated. The first two are cosmetic, the last follows from trace-norm convergence.
4. The scalar shift is fixed to the lowest eigenvalue e_n by two hypotheses. The source shifts to minimum zero, which is the same.

What the docstring says it does not claim (scalars possible, one-dimensional space possible, dependence on φ, heat bound assumed) is right and should stay. For the sentence on L94 see finding 3.

## 4. A real example: the Majorana ring

n = 4(k+1) sites at x/n on ℝ/ℤ, K_n the even space, M(S) = the even algebra of the sites in S, h_x = (n/4π)(−½)(1 + iγ_xγ_{x+1}) with γ_n = −γ_0.

| Hypothesis | Holds because |
|---|---|
| isotone, commuting | `even-algebra-rules.mono` and `.commute`: distinct site vectors are orthogonal. The even algebra is essential, odd elements anticommute |
| h_x ∈ M({x/n, (x+1)/n}), self-adjoint | even and self-adjoint; the scalar is in the unital algebra; the seam sign does not matter |
| range | 1/n, so a = 1/n, r = 1 |
| strength | ‖h_x‖ = n/4π, so J = 1/4π |
| overlap | x−1, x, x+1, so g = 3 |
| growth | Σ‖h_x‖ = n²/4π, and (1/n) log(1 + n²/4π) → 0 |
| lowest energy | e_n = (n/4π)(−n/2 − 1/sin(π/n)) |
| heat bound | to be proved in G3 |

Numbers for n = 4, 8, 12, 16 agree with every row: J·4π = 1, g = 3, disjoint terms commute, e_n equal to the formula up to 10⁻¹⁴. The heat trace at β = 1 is 1.41, 2.27, 2.79, 2.97; that is no proof of a bound.
The speed is v = 2e·3/4π ≈ 1.30 turns per unit time, so (6) says something for |t| < 0.38, where v|t| is less than half a turn.

**Nothing is needlessly awkward.** Three remarks for the author of the joining module.

- The index set ℕ with n = 4(k+1) avoids n = 0, where a = 1/0 = 0 violates `mesh_pos`, which is asked at every index.
- `M(S)` can be `(evenAlgebra c j {f_x | x/n ∈ S}).toStarSubalgebra`; the definition takes any set of vectors, so no span is needed.
- The arcs of the library are subsets of `Circle`, whose distance is the chord. There r = 2π works (chord ≤ arc), and v is measured in that distance.

`propagation` and `collar` hold for any given heat limit, so the ring can use its own explicit limit along all n and need not pass through the subsequence of `main`.

## 5. Existing objects

- **Mathlib** has no local interaction, no Lieb–Robinson bound and no "von Neumann algebra generated by a set" (`Mathlib/Analysis/VonNeumannAlgebra/` contains the structure and the commutant only). `db/definitions` has no entry that would replace one of the new ones; the nets there (`CircleNet`, `CylinderNet`) are indexed by arcs and carry a vacuum.
- `evolution` is conjugation by `selfAdjoint.expUnitary (t • H)`. The explicit form is easier to use; keep it.
- `limitNet` repeats the construction "bicommutant as a `VonNeumannAlgebra`", which `evenAlgebra` and other files also write out (15 files of the branch contain a proof of `centralizer_centralizer'`). One constructor in `ForMathlib` would serve them all. A later cleanup, no condition here.
