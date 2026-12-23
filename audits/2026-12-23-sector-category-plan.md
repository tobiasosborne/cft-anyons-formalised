# G19. From a list of sectors to their tensor category: plan

Orchestrator *index*, Claude Opus 5.6, 2026-12-23. A study. No prover has started, and nobody else has read the arguments.

Marks: **[Lean]** compiled by me in `scratch/index/g19/` (untracked). **[library]** verified on `main`. **[paper]** my argument, unreviewed. **[guess]** neither.
Literature carries a page that I read in the source:
**KLM** = Kawahigashi–Longo–Müger, arXiv:math/9903104v2; **GL** = Guido–Longo, arXiv:hep-th/9505059;
**LR** = Longo–Roberts, arXiv:funct-an/9604008. Sizes are Lean lines, estimated.

## 0. In short

1. **The finite sectors of a completely rational, diffeomorphism covariant Möbius net form a unitary braided fusion category, and this looks provable with what we have** (§§2, 3). About 6 modules and 2400 lines.
   No theorem of the literature is needed as a hypothesis.
2. **The step that I expected to be hard is short.** Every irreducible transportable endomorphism has an irreducible conjugate, with both conjugate equations. The only input beyond duality and
   additivity is charge cancellation, which we have from finite index. No PCT, no minimal index, no statistics parameter (§2).
3. **Smallest first theorem worth having:** these conjugates (§4.1). It needs no new definition.
4. **What it would buy.** The common vacuum theorem could then be applied with 𝒞 = the sector category of the net itself. No category would have to be supplied (§5).
5. **Not with today's tools:** the twist equals e^{2πih} (spin and statistics), and the braiding is non-degenerate. So "the sectors realise Z(𝒞)" stays open (§3, rows 11, 12).
6. **Lattice side:** our construction cannot see fusion. A statement that all sectors at composite punctures converge correctly is a cheap corollary of theorem T, but its content is a condition on
   the matching and not on the lattice (§6).

`briefs/l68.md` §1.4 recommends not to define the category, because theorem T would not gain a conclusion from it. That is still right for T. The reason to define it now is §5.

## 1. Setting

A is a `LocalMobiusNet`, completely rational, with unique vacuum, on a separable space. `mobius-net-haag-duality` gives Haag duality. Sectors are the localised transportable endomorphisms of the line
(`IsLocalisedIn`, `IsTransportable`). By `sector-localisation.exists` [library] every family that is locally the vacuum is equivalent to one.

(ρ, σ) is the set of bounded T with Tρ(a) = σ(a)T for a in every A(J), J a bounded arc. Three facts are used all the time. All are in the library, some as private lemmas:

- **Line duality.** If c commutes with A(M) for all bounded M disjoint from the bounded arc J, then c ∈ A(J). So every T ∈ (ρ, σ) is local, and ρ(T) makes sense.
- **Disjoint localisation.** If ρ and σ are localised in disjoint arcs, then ρσ = σρ on local operators.
- **(id, id) = ℂ1**, from `line-interval-duality.line_irreducible`.

## 2. Conjugates from charge cancellation [paper, the algebra in Lean]

**Read by an independent reader on 2026-12-23** (`audits/2026-12-23-sector-conjugates-review.md`): sound with repairs. The text below is the version that was read. The interface of `sector-conjugate` has the repaired form:
one isometry in (id, ρη) for the given ρ is enough, the second use of charge cancellation in step 4 is not needed, step 3 goes the first way, and neither the split property nor separability nor irreducibility of the net is used.

Let ρ be irreducible and localised in I₁. Take arcs I₁ < I₂ < I₃ on the line.

1. Charge cancellation gives η, localised in I₂, and an isometry T ∈ (id, ρη). T is in the algebra of the hull of I₁ and I₂.
2. Let p be the projection onto the closed span of A(I₁)TH. Then p ∈ (η, η) and pT = T. For a in an arc right of I₁, η(a) commutes with A(I₁) and η(a)T = ρη(a)T = Ta. For a in an arc in I₁ or left of it,
   η(a) = a. These arcs generate, by strong additivity.
3. **Subobject.** There is an isometry w with ww* = p such that σ = w*η(·)w is localised in I₂ and transportable. Replace T by w*T ∈ (id, ρσ). Now A(I₁)TH is dense in H.
4. Charge cancellation for σ gives τ, localised in I₃, and an isometry R ∈ (id, στ). R is in the algebra of the hull of I₂ and I₃, so it commutes with A(I₁) and ρ(R) = R.
5. s = T*R is in (ρ, τ). It is not zero: otherwise (xT)*R = T*Rx* = 0 for x ∈ A(I₁), so R = 0 by density. Since ρ is irreducible, s*s = c1 with c > 0.
6. Put R' = c⁻¹σ(s*)R ∈ (id, σρ). Then T*ρ(R') = c⁻¹s*T*R = 1. This is the first conjugate equation.
7. X = R'*σ(T) is in (σ, σ), so X ∈ A(I₂) and ρ(X) = X. By the first equation ρ(X)T = ρ(R')*T·T = T. X commutes with A(I₁), and A(I₁)TH is dense, so X = 1. This is the second equation.
8. For x ∈ (σ, σ), the element T*ρ(xR') of (ρ, ρ) is a scalar z, and the two equations give x = z1. So σ is irreducible.

**Lean.** `Conj.lean` states steps 4 to 8 as `conj_core`, for commuting ⋆-endomorphisms of a ⋆-algebra of operators, with density and locality as hypotheses. It is proved there, without `sorry` and with the
standard axioms only. Steps 1 to 3, and the proof that its hypotheses hold for a net, are on paper.

**Step 3** can be done in two ways.
- For this p alone: transport ρ into the left half of an arc L and η into the right half. The transported T is an isometry into the range of the transported p, and it commutes with A(J) for J disjoint from L. With the inclusion
  of the range as the second isometry, `intertwiner-bernstein.main` [library] gives the unitary. This works for the trivial net too.
- For every nonzero projection e ∈ A(K), with K compactly inside I: e = ww* with w ∈ A(I). Take a type I factor N between A(K) and a slightly larger arc algebra, and infinitely many isometries of an arc algebra in I that is disjoint
  from it (`split-arc-algebras.isometries`). In the type I factor that they generate, e has infinite rank. This needs a net that is not scalar. No type III is used. The core will come from G20 (`IsTypeIFactor.exists_equiv`, planned there and not proved); the
  step to w also uses Haag duality, which we have.

**Comparison.** GL get conjugates from the modular conjugation, ρ̄ = jρj (Theorem 2.11, p. 12), and KLM use the same (Theorem 9, pp. 10–11). `bridge-rigid`, Route D, gave the first isometry without it. The argument above adds the conjugate equations.
I have not found it in the sources that I read. The reader recalls that one-sided cancellation giving finite statistics is standard in the theory of Doplicher, Haag and Roberts; this was not looked up. The Lamport proof gets its own review.

## 3. Verdict per step

| # | Step | Verdict | Size | Basis |
|---|---|---|---|---|
| 1 | Sectors as localised transportable endomorphisms | done | | `sector-localisation` [library] |
| 2 | Composition ρσ is localised and transportable; ρ(T), intertwiners, S⊗T = Sρ(T) | provable now | 300 | §1, bookkeeping |
| 3 | Subobjects: a projection in (ρ, ρ) belongs to a sector | provable now | 300 | §2, step 3 |
| 4 | **Conjugates of irreducibles, both equations** | **provable now** | 400 | §2 |
| 5 | Direct sums | provable now | in 7 | isometries in A(I). Not for the trivial net, see §4.2 |
| 6 | Category with adjoint, strict tensor product, simple unit | provable now | 500 | the prototype elaborates, §4.2 |
| 7 | (ρ, ρ) finite-dimensional ⇔ ρ has a conjugate ⇔ ρ is a finite sum of irreducibles; closed under ⊗ | provable, moderate | 500 | step 4; ⇐ is LR Lemma 3.2, p. 10, closure is LR Theorem 2.4, pp. 6–7, both elementary |
| 8 | Finitely many irreducible classes | done | | `disjoint-endomorphism-bound` [library]; KLM Lemma 13, p. 13 |
| 9 | Braiding by transport: independence of the choices, naturality, hexagons | provable, moderate | 500 | §3.1. The largest piece of bookkeeping |
| 10 | 6 to 9 together: `IsUnitaryFusionCategory` and a unitary braiding | provable, moderate | 200 | assembly |
| 11 | Twist of ρ = e^{2πih} | **not with our tools** | large | GL Theorem 3.13, p. 17, §3.2 |
| 12 | Non-degenerate braiding | **not with our tools** | large | KLM Corollary 37, p. 26, through Theorem 33, p. 24, and PCT |
| 13 | Every sector is a direct sum of irreducibles of finite dimension | open here, not needed | | KLM Corollary 39, p. 27, with disintegration in Appendix B |
| 14 | An irreducible sector is covariant, with trace-class heat | open here, needed for T | not estimated | supplied as data today |

**Warning.** The category of *all* transportable endomorphisms is not a fusion category: it contains infinite multiples of the vacuum. `next-goals` §6 says the same. The finite objects have to be selected, and row 7 says that the selection
"finite-dimensional (ρ, ρ)" is the right one.

### 3.1 The braiding
For ρ, σ choose transporters u ∈ (ρ, ρ₁), v ∈ (σ, σ₁) with ρ₁ localised left of σ₁, and put ε(ρ, σ) = σ(u*)v*uρ(v). Independence: two choices are joined by finitely many moves in which only one of the arcs moves and stays on
its side, and one move changes nothing, because a transporter inside an arc disjoint from σ₁ is fixed by σ₁. The two orders give ε and the inverse of the opposite braiding. Both are visible only on the line, so no
statement about the point at infinity is needed. [paper, standard]

### 3.2 What blocks the twist
GL's proof uses the modular conjugations of two arcs, their geometric action J A(I) J = A(I'), and standard implementations of ρ (pp. 14–17). G14 proved Haag duality **without** the conjugation. The library has modular unitaries of standard
*subspaces* only. Missing are Tomita's theorem for an algebra with a cyclic and separating vector, the geometric action of J, and the natural cone. The same package is what row 12 needs first. A route that avoids it, through the
covariance of products ρσ, would at best give the twist up to a character of the fusion rules **[guess]**. I would not start it.

## 4. The statements in Lean

`scratch/index/g19/G19.lean` elaborates against `main`, with `sorry` for the proofs.

### 4.1 First theorem
`IsIntertwiner ρ σ T` abbreviates `∀ J, J.IsBounded → ∀ a ∈ A.algebras J, T * ρ a = σ a * T`. It can be written out, so no new definition is needed.
```
theorem LocalMobiusNet.IsCompletelyRational.exists_conjugate
    [TopologicalSpace.SeparableSpace H] {A : LocalMobiusNet H} (hv : A.HasUniqueVacuum)
    (hd : A.IsDiffeomorphismCovariant) (hA : A.IsCompletelyRational) {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I : ProperArc}
    (hρ : A.toCircleNet.IsLocalisedIn ρ I) (ht : A.toCircleNet.IsTransportable ρ)
    (hirr : ∀ T, A.toCircleNet.IsIntertwiner ρ ρ T → ∃ c : ℂ, T = c • 1)
    {C : ProperArc} (hC : C.IsBounded) :
    ∃ (σ : (H →L[ℂ] H) → (H →L[ℂ] H)) (R R' : H →L[ℂ] H),
      A.toCircleNet.IsLocalisedIn σ C ∧ A.toCircleNet.IsTransportable σ ∧
      (∀ T, A.toCircleNet.IsIntertwiner σ σ T → ∃ c : ℂ, T = c • 1) ∧
      A.toCircleNet.IsIntertwiner id (σ ∘ ρ) R ∧ A.toCircleNet.IsIntertwiner id (ρ ∘ σ) R' ∧
      star R' * ρ R = 1 ∧ star R * σ R' = 1
```
Corrected on 2026-12-23: diffeomorphism covariance was missing here and in §4.2. Complete rationality is the index of one pair of arcs, and `index-from-one-pair.main`, which carries it to all pairs, needs the diffeomorphisms.
A later module could remove this hypothesis: "one pair gives all pairs without diffeomorphisms", sketched in finding F1 of the reader's report. Only its commutant step would be new in Lean.
The proof goes through a form for a `CircleNet` with Haag duality, strong additivity, inner continuity, irreducibility and charge cancellation. §2 gives σ in an arc I₂ to the right of I. For an arbitrary C transport σ and R, R' at the end.
The interface of `sector-conjugate` is stronger than the statement above: it has a form for one ρ, and `hv` is dropped. It no longer needs `sector-subobject`.
Two modules: `sector-subobject` (row 3) and `sector-conjugate` (row 4, with what it needs of row 2), about 900 lines. Test: the even part of the free fermion with its odd sector, where σ = ρ up to equivalence.

### 4.2 The category
```
structure LineSector (A : CircleNet H) where
  toFun : (H →L[ℂ] H) → (H →L[ℂ] H)
  exists_arc : ∃ I, A.IsLocalisedIn toFun I
  transportable : A.IsTransportable toFun
  proj : H →L[ℂ] H
  isStarProjection : IsStarProjection proj
  intertwines : A.IsIntertwiner toFun toFun proj

theorem LocalMobiusNet.IsCompletelyRational.isUnitaryFusionCategory
    [TopologicalSpace.SeparableSpace H] {A : LocalMobiusNet H} (hv : A.HasUniqueVacuum)
    (hd : A.IsDiffeomorphismCovariant) (hA : A.IsCompletelyRational) (hne : ∃ I, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) :
    haveI := hA.hasLineDuality
    ∃ _ : (isFiniteSector A.toCircleNet).IsMonoidal,
      IsUnitaryFusionCategory (FiniteSector A.toCircleNet)
```
- **Objects are pairs (ρ, p)** with a projection p ∈ (ρ, ρ), that is the subrepresentation on pH. Our `IsFusionCategory` asks for kernels and finite biproducts, so there must be a zero object, and a unital endomorphism is never zero.
  With pairs the zero object is p = 0 and subobjects are formal. By row 3 every nonzero object is equivalent to an honest endomorphism.
- **The tensor product is strict**: (ρ, p) ⊗ (σ, q) = (ρ ∘ σ, pρ(q)), and composition of functions is associative by definition. Two ρ that differ only off the local operators are different but isomorphic objects.
- **The net must not be scalar.** The trivial net has no direct sums in this model. It is the only exception.
- Haag duality on the line is a `Prop` class, so that the tensor product is an instance. The category, the adjoint and the linear structure need no hypothesis on the net. They are proved in the file, not only stated.
- `FiniteSector A` is the full subcategory of the objects with finite-dimensional endomorphisms.
- In the file the braiding is `sorry` as *data*. Only its type has been checked, not a formula.

### 4.3 Modules
| Module | Rows | Lines | After |
|---|---|---|---|
| `sector-subobject` | 3 | 300 | |
| `sector-conjugate` | 2 in part, 4 | 600 | the first |
| `sector-category` (definitions and instances) | 2, 6 | 500 | |
| `sector-braiding` | 9 | 500 | `sector-category` |
| `sector-semisimple` | 5, 7 | 400 | `sector-conjugate`, `sector-category` |
| `sector-fusion-category` | 10 | 100 | all |

`sector-subobject` and `sector-category` can start at once.

## 5. What the category is good for

**Corollary, once row 10 is proved.** `uniformInverse_mobiusNet` holds for every unitary fusion category 𝒞, so it holds for 𝒞 = the finite sectors of A. Every completely rational conformal net with trace-class heat that is not trivial
is then a scaling limit of lattice models on the fusion rings of its *own* sector category. Nothing about a category is supplied. The proof is one line. The gain is a natural choice of 𝒞, and not a stronger conclusion on the lattice.

**With sectors.** A braiding puts every irreducible ρ into the centre of the sector category, at the puncture (ρ, ε(·, ρ)). Inequivalent ρ give punctures without morphisms between them. If the twists agree, theorem T applies to the
complete list of irreducible sectors. Two things are missing: row 11 for the twists, and row 14 for rotations and heats. Row 11 could enter as the hypothesis "ρ has the twist e^{2πih}", with GL Theorem 3.13 as its source.
This is the shortest honest way to the words "whose sectors realise 𝒞" in the chiral case. The words "Z(𝒞)" for the sectors of one chiral net need row 12 and more, and I do not propose them.

## 6. The lattice side: when does fusion of punctures converge to composition?

**What the model does today.** Theorem T matches ρ_s with a puncture ζ_s by the twist only, and the energies are put in by hand (`audits/2026-12-23-theorem-t-statement.md`, sections 3 and 6).

**Composite punctures.** The ring at ζ_i ⊗ ζ_j is Hom(ζ_i ⊗ ζ_j, Y^M). All observables, with the Hamiltonian, are natural in the puncture. So the ring is the direct sum of the rings at the simple ζ_k with multiplicity dim Hom(ζ_k, ζ_i ⊗ ζ_j),
exactly and at every stage. If all these ζ_k are in the list, its limit is the sum of the π_k with these multiplicities. Therefore
> the limit at ζ_i ⊗ ζ_j is ρ_iρ_j **if and only if** the matching ρ_k ↦ ζ_k respects the fusion multiplicities.

This is a corollary of T and semisimplicity [paper], about 200 lines after row 10. It says nothing about the lattice that T does not say.

**Charged operators.** L69 (upstream `research/chiral-endpoints.md`, reviewed) realises every T that intertwines two sectors outside an arc as a limit of local charged maps on the rings. Its strand q is any simple object with a map ζ_Y → qζ_X.
The limit T is prescribed and not computed from q. So L69 does not test fusion either: as far as I can see, it holds for a wrong matching with the right twists. This fits the results of L69. Bare maps with disjoint mark windows can have product zero. The averaged
maps have convergent products, but nothing is claimed on their locality, so their exchange relations are not those of the lattice.

**What a real statement would be.** Two punctures at different places on one ring, lattice operators that carry a *fixed* strand q along an arc, and the claim that their limits are exactly the charge transporters of ρ_q. Products would then give
(ρ_k, ρ_iρ_j), and an exchange of two arcs would give the braiding. Here a wrong matching would fail. It needs a model where energy and position of a charge are not programmed separately for each sector.
**Verdict: not with our construction.** It would be a new construction, and upstream has no row for it.

## 7. Decision points

1. **Start the first theorem** (`sector-subobject`, `sector-conjugate`, about 900 lines)? *I recommend yes.* The argument is new and has no upstream row, so it needs the usual independent review, and §2 should be read by a fresh reader first.
2. **Then the category** (four more modules, about 1500 lines)? *Yes, after the review of 1.* `sector-category` could start in parallel, since it does not depend on §2.
3. **Object model (ρ, p)** as in §4.2? *Yes.* The alternative, honest endomorphisms with a zero object added by hand, makes the tensor product a case distinction.
4. **Rows 11 and 12.** *I recommend not to start them.* The corollary with sectors would take GL Theorem 3.13 as an explicit hypothesis. Tomita's theorem would be a goal of its own.
5. **Lattice side.** *I recommend only the remark in §6* and the sentence "fusion is not seen by the construction" wherever T is described.

## 8. Not checked
- §2, step 3, in detail for the transportability of σ, and everything in §3.1, beyond paper.
- The sizes. They are guesses from modules of similar kind.
- Whether the conjugate argument is known. I read KLM, GL and LR at the pages quoted, and did not search further.

## 9. State on the evening of 2026-12-23, and next steps
No theorem on the category or on conjugates is verified. The files below are enough to go on without the chat threads.

| Module | Paper | Review | Lean |
|---|---|---|---|
| `line-intertwiners` | accepted | waived by `briefs/goals-2026-12-23.md` | proved on branch `t3/line-intertwiners` (4633a4a3), in the merge queue; `module.toml` says `verified` once it is through |
| `sector-subobject` | complete, status `draft` | `review-1.md`: ACCEPT, its minors are repaired | not started. Needs `CftAnyons.IsTypeIFactor.exists_equiv` of G20 |
| `sector-conjugate` | accepted | `review-1.md`: ACCEPT, two nits | not started |
| `sector-category` | accepted | `review-1.md`: ACCEPT; what it asks of the Lean proof is in the module notes | not started |

**Files.** `db/definitions/line-sectors.toml` has the definitions, approved by the advisor. `briefs/g19-types.lean` has the output types of the first three modules. `briefs/g19-category.lean` has the category; the instances Category, Preadditive, Linear and DaggerCategory are
proved there, the monoidal structure is `sorry`. `briefs/g19-conj-core.lean` proves the algebra of the conjugate equations, without `sorry` and with the standard axioms. The reading of §2 is `audits/2026-12-23-sector-conjugates-review.md`.

**What changed against the text above.**
- §2: charge cancellation is used once. With T ∈ (id, ρσ) and a transporter u ∈ (ρ, τ), R = σ(u)T replaces step 4. Step 3 goes the first way, inside `sector-conjugate`. So that module needs neither `sector-subobject` nor the split property, separability or irreducibility of the net.
- §4.1: the first output is `of_isometry`, for one ρ and one isometry in (id, ρη). `main` assumes diffeomorphism covariance and not a unique vacuum.
- `sector-subobject.main` does not exclude nets with scalar arc algebras; only its output `isometry` does.
- §4.3: `line-intertwiners` is a new module that all others use.

**Next steps, in this order.**
1. `line-intertwiners`: if it is not `verified`, merge the branch. It has the definitions in `lean/CftAnyons/Defs/LineIntertwiner.lean`; drop them from the drafts in `briefs/` when you start from those.
2. `sector-conjugate` in Lean, about 600 lines, with `briefs/g19-conj-core.lean`. The names R, R', T there differ from those of the outputs; see the module notes. This is the first theorem worth having. Test: the even part of the free fermion with its odd sector, where σ is equivalent to ρ.
3. `sector-subobject`: accept it as soon as `locally-vacuum-representation` (G20) is accepted, then Lean, about 300 lines.
4. `sector-category` in Lean, about 500 lines, from `briefs/g19-category.lean`. Read the module notes first: `rfl` lemmas for the structure, and the place of `tensor`.
5. Then write the interfaces of `sector-braiding` (§3.1), `sector-semisimple` and `sector-fusion-category`. The last theorem also has to say that the braiding is unitary; its type in §4.2 does not say it yet. Haag duality on the line and a net that is not scalar do not give direct sums (`modules/sector-category/review-1.md`, point 9); `sector-semisimple` has to get them from `sector-subobject`-type arguments, where no arc algebra is scalar. It must not say "modular", and it must say that the twist is not identified with e^{2πih}.
6. Later: one pair of arcs gives all pairs without diffeomorphisms (finding F1 of the reading), which would remove that hypothesis.
