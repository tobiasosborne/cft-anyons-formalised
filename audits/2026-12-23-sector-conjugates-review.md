# Review of "Conjugates from charge cancellation"

Independent reader, Claude Opus 5.6, 2026-12-23. Author of the argument: Claude Opus 5.6 (orchestrator *index*).
Read: `audits/2026-12-23-sector-category-plan.md` (sha256 eb883fa5…), sections 1, 2 and 4.1, with 4.2 as context; `scratch/index/g19/Conj.lean` (6d4c6d12…);
the five definition files of the task; in `Results/Nets/`: `RigidityFromFiniteIndex`, `IndexFromOnePair`, `RigidityFromChargeCancellation`, `LineIntervalDuality`, `IntertwinerBernstein`,
`DecoupledRepresentation`, and parts of `SpatialSplit`, `CircleNetConsequences`, `SplitArcAlgebras`, `TwoIntervalGrowth`, `ExpectationBasis`. No Lean was written or built.
"Plan:n" is line n of the plan in that version.

## Verdict: SOUND WITH REPAIRS

**The argument of section 2 is correct.** I derived steps 1 to 8 again and found no false step and none that needs a new idea. It proves more than it claims: charge cancellation is needed once, and only
for the given ρ (F2). **The Lean statement in 4.1 is the weak point.** It is true on paper, but it does not follow from the library: a hypothesis or a module is missing (F1).

**Repaired meanwhile.** While I was writing, the plan was changed (sha256 aad78606…): 4.1 and 4.2 now assume `hd : A.IsDiffeomorphismCovariant`, which is repair (a) of F1. I read that change: with it, `index-from-one-pair.main` and
`rigidity-from-finite-index.main` give charge cancellation, and nothing else is missing in 4.1. What is left of F1 is the wording of Plan:12–13. F2 to F7 are not affected.

| | Grade | Place | Finding |
|---|---|---|---|
| F1 | **major** | Plan:101–112, also 126–131, 12–13, 15 | One pair of arcs has finite index; charge cancellation is proved from all pairs. The bridge in the library needs diffeomorphism covariance, which 4.1 does not assume |
| F2 | minor | Plan:43, 113 | The second use of charge cancellation is superfluous. The hypothesis can be on ρ alone |
| F3 | minor | Plan:53 | "an isometry into the range of the transported p" is asserted; the reason is missing |
| F4 | minor | Plan:55–56 | Second way: "the type I factor that they generate" is wrong as said, and transportability of σ is not addressed |
| F5 | minor | Plan:40–41 | Step 2: the relation η(a)T = Ta is missing for arcs left of I₁, and so is the passage to all arcs |
| F6 | minor | Plan:102, 113 | `hv` is not used, and the `CircleNet` form lists hypotheses that the argument does not use |
| F7 | nit | Plan:29, 37, 114 | The library lemmas that are needed are private; where the order of the arcs matters is not said |

## Findings and repairs

**F1, major. One pair against all pairs.** `LocalMobiusNet.IsCompletelyRational.index` is `HasFiniteIndexPair`: *some* pair. `HasFiniteTwoIntervalIndex.hasChargeCancellation` (`RigidityFromFiniteIndex.lean:233`) assumes
*every* pair, and really uses many: `DecoupledRepresentation` takes triples for arbitrarily large arcs (`exists_triple`, lines 194, 195, 227, 250, 252). The only bridge is `hasFiniteTwoIntervalIndex_of_pair`
(`IndexFromOnePair.lean`), which assumes `LocalImplementers A circleDiffeoGroup U`. Möbius maps cannot replace the diffeomorphisms, because they preserve the cross ratio of the four end points.
Strong additivity, split, Haag duality and the vacuum are all available. The index is the only gap.

*The statement is not false.* `audits/2026-12-22-klm-without-pct.md:96–107` sketches "one pair suffices" for split, strongly additive, Haag dual nets without diffeomorphisms (KLM Proposition 5 (a)). I derived it again:
- *Down.* The expectation of a larger pair restricts to a smaller one with the same constant (`two-interval-growth.localise`).
- *Commutants.* Let m be a one-element basis of N ⊂ M, M a factor, w = E(m\*). Then mm\* = μ is central, F(y) = μ⁻¹mym\* is a normal expectation N′ → M′, and y = m(wyw\*)m\* ≤ mym\* gives F(y) ≥ μ⁻¹y for 0 ≤ y ∈ N′.
- *Up* is commutants, down for the gaps, commutants. The chain of seven pairs given there joins any two pairs.

*Repair, one of:*
- (a) add `(hdiff : A.IsDiffeomorphismCovariant)` to 4.1, and to the theorem of 4.2. This is what the vacuum theorem does (`ConformalNetHypotheses.lean:90`). It is one line.
- (b) add a module "one pair gives all pairs without diffeomorphisms". Only the commutant step is new in Lean.

I recommend (a). (b) can remove the hypothesis later. Until then Plan:12–13 ("a completely rational Möbius net … provable with what we have") is too strong.

**F2, minor. One use of charge cancellation is enough.** After step 3, T ∈ (id, ρσ), and ρσ = σρ on local operators because the arcs are disjoint. Let u ∈ (ρ, τ) be a unitary transporter to τ localised in I₃.
Then R := σ(u)T satisfies Ra = σ(uρ(a))T = στ(a)R and R\*R = 1. So R ∈ (id, στ) is the isometry of step 4, with τ equivalent to ρ. Steps 5 to 8 and `conj_core` apply unchanged.
A direct check that s = T\*R ≠ 0, even before cutting down (with η for σ): p ∈ (η, η) commutes with η(u), so pR = η(u)pT = R. But T\*R = 0 gives pR = 0, by the computation of step 5.
*Repair.* State the `CircleNet` form for one ρ: if ρ is irreducible, transportable and localised, and **some** transportable localised η has an isometry in (id, ρη), then ρ has an irreducible transportable conjugate.
`HasChargeCancellation` then enters in the corollary only. The per-ρ form also covers nets for which `HasChargeCancellation` fails (see Test cases).

**F3, minor. Step 3, first way.** With u ∈ (ρ, ρ′), v ∈ (η, η′) the transported data are T′ = uρ(v)T and p′ = vpv\*. That p′T′ = T′ needs an argument:
p ∈ (η, η) lies in A(I₂) by line duality, so ρ(p) = p and ρ(p)T = T. Hence ρ′(p′)T′ = uρ(v)ρ(p)T = T′. And p′ ∈ A(right half of L), so ρ′(p′) = p′. ∎ It uses only that the two halves are disjoint.

**F4, minor. Step 3, second way.** Isometries s_j with Σ s_j s_j\* = 1 do not generate a type I factor in general. *Repair, without that factor:* let e₁₁ ≤ e be a minimal projection of N and e_ij matrix units of N with Σ e_jj = 1.
The s_j commute with N. Then V = Σ_j e_{1j}s_j converges strongly, V\*V = Σ_j e_jj = 1 and VV\* ≤ e₁₁ ≤ e. Bernstein for V and the inclusion of eH, applied to A(I′), and Haag duality give w ∈ A(I).
(Taking the infinite type I factor from the split property, instead of the isometries, also works.) *Transportability:* apply the statement in every bounded arc L, to vpv\* ∈ A(K), K compactly inside L. This gives w_L, and w_L\*vw is a unitary from σ to an endomorphism localised in L.
Also, η must first be moved into an arc compactly inside I₂. The first way needs none of this, no split property and no separability. **Use the first way.**

**F5, minor. Step 2.** For a left of I₁ the plan says only η(a) = a. Invariance of A(I₁)TH also needs aT = Ta, which holds because aT = ρη(a)T. The step from generating arcs to all bounded arcs needs normality; the plan says only "by strong additivity".
*Repair, with two cases instead of three.* Let F be the two end points of I₁. A bounded arc K that misses F lies in I₁ or is disjoint from I₁.
- K ⊆ I₁: η(a) = a ∈ A(I₁).
- K ∩ I₁ = ∅: for y ∈ A(I₁), η(a)y = η(ay) = η(ya) = yη(a) by locality. And ρη(a) = ηρ(a) = η(a), so η(a)T = Ta.

For any bounded J, η and (2p−1)η(·)(2p−1) are normal representations of A(J) that agree on the arcs in J that miss F, so they agree on A(J) by `IsStronglyAdditive.eqOn_of_finite`. This is the pattern of `RigidityFromFiniteIndex.lean:95–110`.
The position of J relative to I₁ and I₂ (containing, cutting, touching) plays no role.

**F6, minor. Hypotheses.**
- `hv : A.HasUniqueVacuum` in 4.1 is not used. Haag duality needs no uniqueness (`LocalMobiusNet.isHaagDual`), nor does charge cancellation. Drop it, or the linter will report it. If irreducibility of the net is wanted, it follows from split, strong additivity and Haag duality (`HasSplitProperty.hasSpatialSplit`, `HasSpatialSplit.isIrreducible`).
- The `CircleNet` form needs Haag duality, strong additivity and inner continuity, all through line duality and commuting endomorphisms, and the isometry in (id, ρη). Irreducibility of the net, (id, id) = ℂ1 (Plan:33), split and separability are not used in steps 1 to 8 with the first way.
- Inner continuity for a `LocalMobiusNet` is not mentioned in section 1. It is `IsStronglyAdditive.isInnerContinuous`.

**F7, nit.**
- `exists_cancelling_in`, `mem_algebras_of_line`, `IsTransportable.of_unitary` (`RigidityFromChargeCancellation.lean:33, 72, 111`) and `comp_comm_of_disjoint` (`RigidityFromFiniteIndex.lean:158`) are private. They have to be exposed.
- I₁ < I₂ < I₃ is used once: R lies in the algebra of the hull of I₂ and I₃, which misses I₁, so ρ(R) = R. Everything else needs disjoint arcs only. I₂ and I₃ must lie on the same side of I₁.
- Step 3 should say that w ∈ (σ, η) lies in A(I₂), so ρ(w) = w. This gives w\*T ∈ (id, ρσ) and the density: A(I₁)w\*TH = w\*A(I₁)TH.

## Answers to the questions

**1. Steps 1 to 8.** All correct, with F3 to F5 filled in. In detail:

| Step | What I derived |
|---|---|
| 1 | Moving η: see question 2. T commutes with A(M) for bounded M that misses the hull, so it is local by line duality |
| 2 | p ∈ (η, η) for every bounded arc, by F5. pT = T since 1 ∈ A(I₁); p ≠ 0 |
| 3 | For every bounded L: Bernstein for T′ : H → p′H and the inclusion p′H → H gives a unitary W : H → p′H that intertwines a and a↾p′H for a ∈ A(J), J ∩ L = ∅. So v_L = W\*v : pH → H turns η↾pH into a normal representation that is the identity off L, hence localised in L by line duality. The unitaries v_L v_{L′}\* make all of them equivalent. With L = I₂ and w = v_{I₂}\* this is localisation **and** transportability. One Bernstein unitary serves all J at once, as the quantifiers of `intertwiner-bernstein.main` allow |
| 4 | R ∈ A(hull(I₂, I₃)), so R commutes with A(I₁) and ρ(R) = R |
| 5 | sρ(a) = T\*στρ(a)R = T\*ρσ(τ(a))R = τ(a)s. If s = 0 then ⟨xTξ, Rζ⟩ = ⟨Tξ, Rx\*ζ⟩ = 0 for x ∈ A(I₁), so RH ⊥ A(I₁)TH and R = 0. Density is used correctly |
| 6 | R′a = c⁻¹σ(s\*τ(a))R = c⁻¹σ(ρ(a)s\*)R = σρ(a)R′, and T\*ρσ(s\*) = s\*T\* gives T\*ρ(R′) = 1 |
| 7 | Xσ(a) = R′\*σρσ(a)σ(T) = σ(a)X. So X ∈ A(I₂) by line duality, and ρ is the identity there. ρσ(T)T = T·T is the relation Ta = ρσ(a)T at a = T, so XT = (T\*ρ(R′))\*T = T. The order of the products is right |
| 8 | T\*ρ(xR′) = z ∈ (ρ, ρ). σ(T\*ρ(xR′))R′ = σ(T\*)R′·xR′ = xR′, so xR′ = zR′, and x = σ(T\*)xR′ = z |

**2. Prescribed arcs.** Yes. If η₀ is given in some arc and v ∈ (η₀, η) is a transporter into the prescribed bounded arc, v is local by line duality, and ρ(v)T₀ is an isometry in (id, ρη). This is `exists_cancelling_in`,
for every bounded arc, also one that meets I₁. It uses Haag duality, strong additivity and inner continuity. η stays transportable. With F2, I₃ needs only the transportability of ρ. I₁ is bounded, so there is room to its right.

**3. Test cases.** They agree with what is expected.
- *Trivial net on ℂ.* All localised endomorphisms are the identity on scalars, T and R are phases, p = 1, c = 1. The first way of step 3 works; the second does not apply.
- *ρ = id.* T ∈ (id, η) lies in A(I₂), so A(I₁)TH = TH, p = TT\* and σ ≅ id.
- *ρ an automorphism.* V = ρ⁻¹(T) ∈ (ρ⁻¹, η) and VV\* ∈ A(I₂), so TT\* = ρ(VV\*) = VV\* commutes with A(I₁). Again p = TT\*, and σ ≅ ρ⁻¹.
- *ρ² = id ⊕ ψ.* Here TT\* is **not** in (η, η), and p is strictly larger than TT\*. For η ≅ ρ, p = 1. With the T, R of F2, s = λu with c = |λ|², R′\*R′ = c⁻¹R\*σ(s s\*)R·c⁻¹ = c⁻¹. So (T\*T)(R′\*R′) = c⁻¹, which is d² for |λ| = 1/d, as it should be.
- *ρ reducible*, for example a multiple of the identity: s\*s need not be a scalar. The argument stops in step 5, as it should.
- *Charge cancellation fails for ρ.* Then step 1 fails, and only step 1. By F2, steps 4 to 8 cannot fail once step 1 has succeeded.

*Does it prove something false?* No. Without finite index nothing gives the isometry T, and the conclusion is not claimed. What is proved, for irreducible ρ: a one-sided isometry in (id, ρη) already forces a two-sided conjugate, so finite dimension. For a single
inclusion of factors the analogue is false (an irreducible inclusion can have a normal expectation and infinite index). What saves it here is ρσ = σρ for disjoint arcs, and transport to a third arc. I looked for a net that violates it and found none. The direct computation in F2 leaves no room for one.

*Infinitely many sectors.* `HasChargeCancellation` quantifies over reducible ρ too. In a net with a continuum of automorphism sectors ρ_q (the current algebra), take ρ = ∫⊕ρ_q dq. If id were contained in ρη, then η would contain ρ_q⁻¹ for uncountably many q, which is impossible on a separable space.
So `HasChargeCancellation` fails for the net, although every ρ_q has a conjugate. The present form of the theorem says nothing there; the form of F2 does. (Checked by hand; that ρ is a localised transportable endomorphism was not worked out.)

**4. The statement in 4.1.** The conclusion is right. `IsIntertwiner id (σ ∘ ρ) R` and `IsIntertwiner id (ρ ∘ σ) R'` are R ∈ (id, σρ), R′ ∈ (id, ρσ), and `star R' * ρ R = 1`, `star R * σ R' = 1` are the two conjugate equations, with R, R′ exchanged against section 2.
For arbitrary C: with v ∈ (σ, σ_C) unitary and local, vR and ρ(v)R′ solve both equations for σ_C. I computed it. C may meet I. In the version that I reviewed the hypotheses are not enough for the library: F1, repaired since. One hypothesis is superfluous: F6.
Finite index of one pair *is* enough for charge cancellation without diffeomorphism covariance, on paper, by the argument in F1.

**5. The hypotheses of `conj_core`.** They are the ones that a net delivers, with the right quantifiers.

| Hypothesis | From the net |
|---|---|
| 𝒜, `ρ σ τ : 𝒜 →⋆ₐ 𝒜` | 𝒜 is the union of A(J) over bounded J, directed by `exists_bounded_superarc`. `localised_mapsTo` gives the invariance, `rep` the algebra laws on a common superarc |
| `hρσ`, `hρτ` | `comp_comm_of_disjoint`. στ = τσ is not assumed and not needed |
| `hirr`, for x ∈ 𝒜 | the hypothesis of 4.1 is for all bounded T, so it is stronger |
| `T R : 𝒜`, `hR₁`, `hT`, `hR` | steps 1, 3, 4. Both are local by line duality. T\*T = 1 is not asked and not needed |
| `D`, `hDs` | D = A(I₁), closed under adjoints |
| `hDR`, `hρR` | step 4. This is where the order of the arcs enters |
| `hDσ`, for every x ∈ 𝒜 with `Itw σ σ x` | line duality gives x ∈ A(I₂), then localisation of ρ and locality |
| `hdense`, for every S ∈ 𝒜 | the span of A(I₁)TH is dense, for the T **after** the replacement in step 3 |
| `Nontrivial H` | `vacuum_norm` |

The last conclusion is for x ∈ 𝒜. The statement in 4.1 is for all bounded T. The difference is closed by line duality for (σ, σ), one line that the plan does not mention.

## Not checked

- That `Conj.lean` compiles and which axioms it uses. I read its statement and followed its proof, but did not build it, as the task asks.
- KLM, GL and LR. I did not open them. KLM Proposition 5 (a) is quoted here from the notes in the repository. My derivation in F1 does not rest on it.
- Whether the argument is known. As I remember, the equivalence of one-sided cancellation and finite statistics for irreducible ρ is standard in the theory of Doplicher, Haag and Roberts. I did not look it up.
- Sections 3, 5, 6 and 7 of the plan, the sizes, and section 4.2 beyond the remark in F1.
- The untracked folders `modules/sector-subobject/` and `modules/sector-conjugate/`, which appeared while I was reading. I did not open them. F1, F2 and F6 concern their interfaces.
