# The fields `split`, `spatial` and `rigid` of the star: what can be proved, what must be assumed

By a research worker of the tranche hypotheses (Claude Opus 5.6), 2026-12-22. Nobody has reviewed this report. Object: `IsRationalVacuumNet`
in `modules/uniform-inverse/Star.lean`, with the fields `dynamics, rotation, haag, additive, implementers, split, tomita, spatial, rigid`.
`irreducible` and `inner` are used as consequences of them (`circle-net-consequences`, a draft).

**Marks.** **[lean]** proved in Lean in `scratch/net-hypotheses/`, not in the library. **[proved here]** paper proof below. **[read]** read in the source, with
locator. **[open]** not known to me. *Not located*: I found no copy I could read, so nothing is quoted from it.

## 1. Results

| Field | Result | Recommendation |
|---|---|---|
| `spatial` | Not needed. Its only use follows from `split` and `implementers` [lean]. As a statement about nets it does not follow from the other fields [proved here] | drop it |
| `rigid` | Equivalent to "every transportable localised endomorphism has a one-sided conjugate" [lean]. For two-interval index μ = 1 (two-interval duality) it follows from the other fields [proved here]. **L94 has finite μ, in general μ > 1, and is not covered by this**: there `rigid` rests on KLM | keep, in the shorter form |
| `split` | One pair of arcs is enough [proved here]. The algebraic half follows from finite propagation, a cyclic vacuum and a growth bound on the trace [proved here]. The star has no growth bound | keep |

Two facts about the other fields:

- **`dynamics` says nothing about the net** beyond separability of `H` [proved here; also found in `modules/free-field-net/proposal.md` §3.2]. On a separable `H` take an orthonormal basis of
  eigenvectors of the rotations that contains `Ω`, and let `X` have the eigenvalues `e^{-n}` on it, with 1 on `Ω`. So no argument "trace-class heat ⇒ split" can start from the present fields.
- **The vacuum need not be cyclic** under the present fields (§5).

## 2. `spatial`

**Content.** Every normal unital representation of one `A(I)` on `H` is `a ↦ VaV*`. For a net on a separable space this is the type III property in conclusion form.

**Use.** One place, `reference-vacuum-copy.criterion`, for a pasted family (also noted in the free-field proposal §4, which shows that a version for families on all arcs suffices).
`vacuum`, `vacuum_three`, `moving-vacuum-data-exists` and `cyclic-vector-code-exists` only pass it on. The interface of `moving-vacuum-data-exists` already has the split and the implementers, so it needs no new input.

**One arc is enough [lean]** (`spatial_of_one`). *Let `A` have local implementers and let `π` be a locally normal family on all proper arcs. If `π_L(a) = TaT*` on one arc `L`, then for every proper arc `J` there is a unitary `V` with `π_J(a) = VaV*`.*

*Proof.* Choose a diffeomorphism `g` that moves points only inside a proper arc `P ⊇ J` and has `gJ ⊆ L`. By (D2) `U = U(g) ∈ A(P)`. For `a ∈ A(J)`, (D1) gives `UaU* ∈ A(gJ)`, so
`T UaU* T* = π_L(UaU*) = π_P(UaU*) = π_P(U) π_J(a) π_P(U)*`. Put `V = π_P(U)*TU`. ∎

**The criterion without `spatial` [lean]** (`IsPasted.criterion`). In a pasted family with `n ≥ 2` cells take for `L` a short arc in one core. There `π_L(a)` is `a` in one slot of `H^{⊗n}`. The other slots form a copy of `H`
(`exists_equiv_of_square`), and the split with one entry 1 gives a unitary `S` with `S a S* = 1 ⊗ a` on `A(L)`. So `π_L` is equivalent to the identity, and the lemma covers all arcs. ∎

I also compiled a copy of the verified file `ReferenceVacuumCopy.lean` with `HasSpatialSplit` and `LocalImplementers` in place of `HasSpatialArcRepresentations`. All of it goes through, including `vacuum_three`; `#print axioms` shows only the three
standard axioms. No type III, no separability and no literature is used. The free-field proposal §4.3 reaches the same conclusion from Haag duality and the split, with a literature theorem and an estimate of 600–1000 lines. The proof here is about 150 lines and is written.

**Hints checked.**
- *`A(I)` is a factor*: true [proved here]. `T ∈ A(I) ∩ A(I)'` commutes with `A(I)` and, by Haag duality, with `A(I^c)`. Cut any arc at the end points of `I`; by strong additivity `T` commutes with its algebra. So `T` is a scalar.
- *Type III from the fields*: false for the fields without `spatial` (§5). With a vacuum-preserving Möbius group of positive energy it holds [read: Guido–Longo, hep-th/9505059, Prop. 1.2, pp. 5–6; Longo, Lecture notes II, Prop. 6.2.9, p. 91, and Prop. 6.6.5, pp. 106–107].
  From the present fields with a cyclic vacuum: [open]. Driessler 1977: *not located*. The star no longer needs an answer.

## 3. `rigid`

**Content.** Let `π` be locally normal on the bounded arcs with the DHR criterion. Then `π` contains a transportable localised `ρ` by an isometry `S`, and `ρ` has in every bounded arc `C` a transportable `η` and an isometry `R` with `ρ(η(a))R = Ra`.

**Parts.** Hypotheses: `haag`, `additive`, `inner`.
1. *Localisation* [proved here]. Let `V` be the criterion unitary of a bounded arc `I₀` and `ρ = V*π(·)V`. Then `ρ = id` on `A(M)` for bounded `M` disjoint from `I₀`. For bounded `J ⊇ I₀`, `ρ(A(J))` commutes with all such `A(M)`, `M` disjoint from `J`,
   so it lies in `A(J)` by `line_dual`. The unitaries of other arcs transport `ρ`. So `S = V` works, and it is unitary.
2. *Moving `C`* [proved here]. Let `η` with `T` work in one arc, and let `uη(a) = η'(a)u` with `η'` localised in `C`. Then `u` commutes with `A(M)` for `M` disjoint from a bounded arc containing both, so `u` is local by duality. `ρ(u)T` works for `η'`.
3. *What remains* is `HasChargeCancellation`: **every transportable localised `ρ` has some transportable localised `η` and an isometry `T` with `ρ(η(a))T = Ta`.** Parts 1 and 2 give `rigid` from it. Conversely apply `rigid` to `π = ρ` and put `T = SR`.

The equivalence is proved in Lean in `ChargeCancellation.lean` [lean]. From `rigid` to charge cancellation no hypothesis on the net is needed; the converse uses `haag`, `additive` and `inner`, only through `line_dual`. That `ρ` is localised may be dropped from the condition, for every net [lean].

In general part 3 stays a hypothesis. For completely rational nets it comes from finite index and conjugates [read: KLM, math/9903104v2, Def. 8, p. 10; Cor. 39, p. 27]. The way from KLM to arbitrary, reducible `π` is in `audits/2026-12-22-hypotheses-on-a-known-net.md` §11.

**The special case μ = 1: two-interval duality implies `rigid` [proved here]** (idea: KLM Cor. 32, p. 24). *Let `a<b<c<d` and suppose that `(A(b,c) ∪ A((a,d)^c))' = A(a,b) ∨ A(c,d)`. With `split`, `haag`, `additive`, `inner`: `rigid` holds, with `ρ = η = id` and `R = 1`.*

*Proof.* Put `I₁ = (a,b)`, `I₂ = (c,d)`, let `V₁, V₂` be the criterion unitaries, `ρ_i = V_i*π(·)V_i` and `u = V₂*V₁`. Then `uρ₁(x) = ρ₂(x)u`.
- On bounded arcs in the two gaps `ρ₁ = ρ₂ = id`, so `u` commutes with their algebras. These generate the algebras of the gaps, for the gap through ∞ by strong additivity and inner continuity. So `u ∈ A(I₁) ∨ A(I₂)`, and `WuW* ∈ A(I₁) ⊗̄ A(I₂)` for the split unitary `W`.
- Choose a vector slice `v = (1 ⊗ ω)(WuW*) ≠ 0`. It commutes with `A(I₁)'`, so `v ∈ A(I₁)`. For `x ∈ A(I₁)` we have `ρ₁(x) ∈ A(I₁)` and `ρ₂(x) = x`, so `uρ₁(x) = xu`, and slicing gives `vρ₁(x) = xv`.
  The same holds on bounded arcs disjoint from `I₁`, where `ρ₁ = id` and `v` commutes. By strong additivity and local normality it holds on all bounded arcs.
- `vv*` commutes with all bounded-arc algebras, so `vv* = c > 0` by `line_irreducible`. `S = c^{-1/2}V₁v*` is an isometry with `π(x)S = Sx`. The identity is transportable and localised everywhere. ∎

**This does not discharge `rigid` for L94.** Two-interval duality says that the two-interval index μ is 1 [read: KLM Cor. 32 (iii), p. 24]. L94 assumes *finite* index in place of it [read: cft-anyons, `research/uniform-inverse.md` §1, the paragraph after the chiral and the full case].
For a completely rational net with modular PCT, μ = 1 holds only if the net has no non-trivial sector [read: same corollary]. So a chiral net whose sectors realise a non-trivial `Z(𝒞)` has 1 < μ < ∞, the proof above does not apply to it, and its `ρ` and `η` cannot all be the identity.
There `rigid`, or charge cancellation, remains a hypothesis that stands for KLM. The case μ = 1 gives examples of nets with all fields and tests the statement, no more.

Hint "holomorphic ⇒ `rigid`": true. If every representation with the criterion is equivalent to the vacuum it is immediate, and for μ = 1 it is this theorem. For completely rational nets with modular PCT, KLM Cor. 32 says that μ = 1 is the same as having no non-trivial sector.

**Use and weaker form.** Only in `reference-vacuum-copy.vacuum`, for one cell. Enough there: *for every `π` with the criterion and every bounded `C` there are a transportable `η` localised in `C` and an isometry `S` with `π(η(a))S = Sa`.* This merges `S` and `R` and does not
mention `ρ`. A form for the pasted representation only would be weaker still, but it is close to the conclusion of the module and I advise against it.

## 4. `split`

**Content.** For arcs with disjoint closures there is a unitary `W : H → H ⊗̂ H` with `W ab W* = a ⊗ b`.

**Parts.**
1. *One pair is enough* [proved here]. Let `W` work for `(I₁,I₂)`, and let `gJ_i ⊆ I_i`. Then `(U(g)* ⊗ U(g)*) W U(g)` works for `(J₁,J₂)`. Such a `g` exists for all `J₁, J₂` with disjoint closures: first move `J₂` into a small arc in `I₂`, then move the image of `J₁` into `I₁` inside the complement.
2. *Algebraic split* `A(I₁) ∨ A(I₂) ≅ A(I₁) ⊗̄ A(I₂)`: from a new field and a growth bound, below.
3. *From the isomorphism to `W`*: `Ω` and `Ω ⊗ Ω` are cyclic and separating, and the truth `haagerup-standard-form-spatiality` implements the isomorphism. Not in Mathlib.

**The missing field: finite propagation.** `HasFinitePropagation A V`: for `J` compactly inside `I` there is `s₀ > 0` with `V(s)A(J)V(s)* ⊆ A(I)` for `|s| < s₀`, where `V = stripUnitary X`. Both parts of `cases` supply it [proved here].
Chiral: `V(t) = A.U (mobiusRot t)` is a rotation. Full: `IsTimeCovariant` moves the time-zero cone of `J` by `(s,s)`, which lies in the cone of `J` enlarged by `|s|`.

**Algebraic split under a growth bound [proved here]**, for example `Tr e^{-βD} ≤ exp(cβ^{-m})` for small `β`, with finite propagation and a cyclic vacuum. *Proof.* For `a ∈ A(I₁)`, `b ∈ A(I₂)` the functions `⟨Ω, a e^{itD} bΩ⟩` and `⟨Ω, b e^{-itD} aΩ⟩` agree for `|t| < s₀`. Let `h` be the Fourier transform of a distribution supported in `(-s₀,s₀)` with
`1-h(λ)` and `h(-λ)` at most `e^{-w(λ)}` for `λ → +∞`. With the eigenvectors `De_n = λ_n e_n`,

    ⟨Ω,abΩ⟩ = Σ_n (1-h(λ_n)) ⟨a*Ω,e_n⟩⟨e_n,bΩ⟩ + Σ_n h(-λ_n) ⟨b*Ω,e_n⟩⟨e_n,aΩ⟩.

If `Σ e^{-w(λ_n)} < ∞`, the vacuum state extends to a normal state of `A(I₁) ⊗̄ A(I₂)`. As `Ω` is cyclic, its GNS representation is a normal homomorphism of `A(I₁) ⊗̄ A(I₂)` onto `A(I₁) ∨ A(I₂)`, injective because `A(I₁) ⊗̄ A(I₂)` is a factor (§2). The trace bound gives at most `exp(c'λ^γ)` eigenvalues below `λ`, with `γ = m/(m+1) < 1`. Take `h' = const · ∏_k (sin(r_kλ)/(r_kλ))²` with `r_k = εk^{-1/α}`, `γ < α < 1` and `ε` small.
Its Fourier transform is supported in `(-s₀,s₀)` and it decays like `exp(-c''λ^α)`, so the sum is finite. ∎

**Is "finite trace for every `t > 0`" enough?**
- *Chiral: yes.* "If A satisfies the trace class condition, then A is split" [read: D'Antoni–Longo–Rădulescu, math/9810003, Thm 3.2, p. 11], and no growth condition is needed (p. 2). Diffeomorphism covariance with positive energy suffices without any trace condition [read: Morinelli–Tanimoto–Weiner, 1609.02196v2, Thm 5.4, p. 21].
- *Full or general: [open].* The method above needs the growth bound, and the star does not supply it.
- Related, read: Buchholz–D'Antoni–Longo, math-ph/0603083, Prop. 5.2, p. 16 (nuclear map and a factor ⇒ split) and Cor. 6.4, pp. 20–21; Buchholz–D'Antoni, hep-th/9410185, Thm 5.1, p. 30 of the PDF; Jäkel, hep-th/9811227, Thm 3.11, p. 17 (thermal states).
  Buchholz–Wichmann 1986 and Buchholz–D'Antoni–Fredenhagen 1987: *not located*.

**Verdict: hypothesis.** Without finite propagation the trace gives nothing (§1). A warning comes from two dimensions: a diffeomorphism covariant net on a separable space that is not split [read: Morinelli–Tanimoto–Weiner §6, pp. 22–29]. I did not check Haag duality and strong additivity of its time-zero net, so whether `split` is independent of the other fields is [open].

**Use.** One pair in `two-copy-transition`, one pair with `b = 1` in `transition-gate-rules`, `irreducible`, and now the criterion of §2 with one entry 1. The algebraic form would do only with a cyclic vacuum. If `split` is weakened to it, `irreducible` must be proved again.

## 5. Is the vacuum cyclic and separating for arc algebras?

**No, not under the present fields [proved here].** Let `F` be the ultralocal Bose net: `H` the Fock space of `L²(S¹)`, `A(I) = B(Fock(L²I)) ⊗ 1`, `U(g)` and the rotations second quantised, `D = dΓ(1+|p|)`. The proofs of the fields are in the free-field proposal §2; mine agree. `F` has every field except `spatial`,
and it has two-interval duality, so `rigid` also follows from §3. `Ω = Ω_I ⊗ Ω_{I^c}`, so `Ω` is not cyclic for any arc. `A(I)` is of type I, so `spatial` fails.

*With `spatial`.* If `B` is a non-trivial net with all fields and type III arcs, then `F ⊗ B` has all fields, and its vacuum is not cyclic. `spatial` holds because the arcs are of type III. For `rigid`: localise `π` to `ρ` in `I₀`. `ρ(F(I₀) ⊗ 1)` and `F(I₀) ⊗ 1` are type I_∞ subfactors of a type III factor, so a unitary of
`A(I₀)` conjugates them. After that `ρ = id ⊗ σ`, and `rigid` of `B` applies to `σ`. Such a `B` is the net Vir_{1/2}, by the paper check `audits/2026-12-22-hypotheses-on-a-known-net.md`, which an independent review confirms. The trivial net has a cyclic vacuum, so it does not show the problem.

**Yes, with finite propagation [proved here].** *Let `A` have `dynamics`, `rotation`, `additive`, `inner`, `irreducible` and finite propagation for `stripUnitary X`. Then `Ω` is cyclic and separating for every arc.*

*Proof.* Let `K_I` be the closure of `A(I)Ω`, with projection `P_I`, and `X = e^{-D}`.
1. *`P_I` commutes with `X`.* Let `ξ ⊥ K_I`, `J` compactly inside `I`, `a ∈ A(J)`. Then `g(t) = ⟨ξ, e^{itD}aΩ⟩` vanishes for `|t| < s₀`, since `DΩ = 0`. As `D ≥ 0`, `g` is the boundary value of a bounded analytic function on the upper half plane, so `g = 0`. By inner continuity `K_I` is invariant under all `e^{itD}`.
2. *`P_I = P_{I+x}` for all `x`.* The eigenspaces of `X` are finite-dimensional and invariant under the rotations `R`. Let `ψ ⊥ K_I` be an eigenvector and `a ∈ A(J)`. Then `⟨R(-x)ψ, aΩ⟩ = ⟨ψ, R(x)aR(x)*Ω⟩` vanishes for small `x` and is analytic in `x`, so it vanishes for all `x`. Hence `ψ ⊥ K_{I+x}`. By step 1 such `ψ` span `K_I^⊥`.
3. `P_I` commutes with `A(I+x)` for all `x`, so by strong additivity with every arc algebra, so it is a scalar. `P_IΩ = Ω` gives `P_I = 1`. Separating: `Ω` is cyclic for `A(I^c)`, and locality. ∎

No condition `D ≥ |P|` is used, so the full case is covered. The trace enters through finite multiplicities: `F` with `D` = particle number has propagation speed 0 and `ker D = ℂΩ`, and the conclusion fails. For Möbius nets this is the Reeh–Schlieder theorem [read: Longo, Lecture notes II, Thm 6.2.2, pp. 88–89].

## 6. Missing in the library, and cost

| Step | Missing | Modules, rough guess |
|---|---|---|
| `spatial` dropped | nothing; changed interfaces of `reference-vacuum-copy` and the two modules after it | 1 |
| two-interval duality ⇒ `rigid`, only μ = 1 | slices of an element of `A ⊗̄ B` as public lemmas | 1–2 |
| charge cancellation ⇔ `rigid` | nothing | 1 |
| finite propagation, cyclic vacuum | uniqueness for boundary values of bounded analytic functions | 2 |
| `split` from one pair | a diffeomorphism that moves two arcs at once | 1 |
| algebraic split with growth bound | band-limited `h` with decay, normal functionals on `⊗̄` | 3–4 |
| from the isomorphism to `W` | Tomita–Takesaki or Haagerup's theorem; not in Mathlib | 5 or more |
| type III of the arcs, conjugates of KLM | modular theory, index theory; not in Mathlib | do not start |

## 7. Recommendation, ranked

**Ruling of the advisor, 2026-12-22, evening.** 1 and 2 became modules: `pasted-criterion` and `rigidity-from-charge-cancellation`. 3 and 5 are possible later modules and are not started: 3 gives only examples with μ = 1, and 5 needs the local implementers of all diffeomorphisms and changes little. For `split` the route is now `spatial-split-from-split-property`: the star is to assume the split property as the literature defines it.

All statements elaborate in `scratch/net-hypotheses/Statements.lean`; 1 is proved in `PastedCriterion.lean` and `VacuumWithoutSpatial.lean`, 2 in `ChargeCancellation.lean`.

**1. `pasted-criterion`.** Removes the field `spatial`. The ultralocal net then satisfies all fields, so the star has a non-trivial example (on paper).

    theorem CircleNet.IsPasted.criterion (hS : A.HasSpatialSplit) (hU : LocalImplementers A circleDiffeoGroup U)
        (hn : 2 ≤ n) (hx : IsCircleCuts x r) (h : A.IsPasted x r W π)
        (hlam : ∀ I, I.IsBounded → EqOn lam (π I) (A.algebras I)) (I : ProperArc) :
        ∃ V : H ≃ₗᵢ[ℂ] HilbertTensorPow H n, ∀ J, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I →
          ∀ a ∈ A.algebras J, lam a = V ∘L a ∘L V.symm

**2. `rigidity-from-charge-cancellation`.** Replaces `rigid` by a shorter and more natural hypothesis of the same strength.

    theorem hasLocalRigidity_iff_hasChargeCancellation (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
        (hin : A.IsInnerContinuous) : A.HasLocalRigidity ↔ A.HasChargeCancellation

**3. `two-interval-rigidity`.** Only for examples with μ = 1: holomorphic nets, the ultralocal net, and maximal full nets with c < 1 and parity symmetry [read: Kawahigashi–Longo, math-ph/0304022, p. 3 and §6, pp. 35–36, for double cones; the passage to the time-zero net is not checked]. It does not discharge `rigid` for L94, where μ is finite and in general larger than 1.

    theorem HasTwoIntervalDuality.hasLocalRigidity (h : A.HasTwoIntervalDuality) (hS : A.HasSpatialSplit)
        (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) : A.HasLocalRigidity

**4. `finite-propagation-vacuum`.** Ties the heat to the net and gives the cyclic vacuum in both parts of `cases`. The star does not need it now; it is the first step to any proof of `split`.

    theorem hasCyclicSeparatingVacuum_of_finitePropagation (hX : NetDynamics A.vacuum Rot X) (hR : A.IsRotationCovariant Rot)
        (hirr : A.IsIrreducible) (hadd : A.IsStronglyAdditive)
        (hFP : A.HasFinitePropagation (stripUnitary X)) : A.HasCyclicSeparatingVacuum

**5. `split-from-one-pair`.** Weakens the field `split` to one pair of arcs of the user's choice.

    theorem HasSpatialSplitAt.hasSpatialSplit (hU : LocalImplementers A circleDiffeoGroup U)
        (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure I₂)) (h : A.HasSpatialSplitAt I₁ I₂) : A.HasSpatialSplit

After 1 and 2 the star assumes two theorems about the net, `split` and charge cancellation, instead of three. I would not start the algebraic split: without Haagerup's theorem it does not reach `HasSpatialSplit`.
