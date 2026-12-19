# Review of the definition of a local Möbius-covariant net

- Reviewed commit: `cef89c8` on `t3/mobius-covariant-net-definition`, against `f267ff0`
- Author of the code: GPT-6.2 Sol. Reviewer: Claude Opus 5.5
- Sources, all fetched and read at the places named here:
  - **KL**: Kawahigashi and Longo, arXiv:math-ph/0201015v3, §2.1, pp. 5–7
  - **GL**: Guido and Longo, arXiv:hep-th/9505059v1, §1, pp. 4–6, §2.1, p. 6, and Appendix B, pp. 20–21
  - **LN**: Longo, Lectures on Conformal Nets, Part II, §§6.1–6.3, pp. 87–93, and Part I, §§1.1 and 1.4, pp. 3–4 and 7–8
  - Kowalski, Representation Theory, Corollary 5.4.2, p. 196 (cited by the database)
  - Upstream rows R8, R12, R13, W36, T13, L94 and PR1 in cft-anyons at `c1e7a44`, opening sections only, and R9 to R11 only for their hypotheses on nets

## Summary

There is no A finding. `LocalMobiusNet` is axioms A to E of KL for a local net, and `HasUniqueVacuum` is their axiom F.
Region, group, topology, Cayley map, rotation and the sign of the energy all agree with the sources, recomputed by hand.
There are four B findings. The library has no concrete arc, the structure fits only the chiral rows of upstream, two of
the cited papers print the Bisognano–Wichmann formula with a sign that must not be copied, and some basic lemmas are missing.
None of them changes the structure. Nothing was built for this review, and instance behaviour was checked by reading only.

## B

### B1. There is no concrete arc

**Where.** `lean/CftAnyons/Defs/ProperArc.lean`. The only terms of type `ProperArc` are `map` (line 48) and `compl`
(line 152), and both need an arc to start from. The shape of an arc is known only in the private lemma
`eq_boundedInterval_of_infty` (line 58).

**Evidence.** No declaration says that `ProperArc` is nonempty. `trivialMobiusNet` would compile unchanged if the type
were empty, so it does not test the region type. The type is nonempty: (0, 1) is open and connected, and (2, 3) lies in
the interior of its complement. But no user can write down the upper semicircle, an interval (a, b) or a half-line. The half-line
is the arc from which GL, p. 4, and LN Part I, p. 4, define the dilations of every other arc.

**Smallest repair.** Add to `ProperArc.lean`, with database entries for the definitions:

- `ProperArc.ofIoo (a b : ℝ) (h : a < b)` with underlying set `(↑) '' Set.Ioo a b`, and the half-line with underlying set
  `(↑) '' Set.Ioi 0`,
- a public classification: if ∞ is in the interior of the complement of I, then I = `ofIoo a b h` for some a < b. This is the private lemma,
- in `MobiusAction.lean`, transitivity on arcs (LN Part I, p. 4: "G acts transitively on I"). It can wait for its first user.

### B2. The structure fits only the chiral rows

**Where.** `STRANDS.md`, strand "nets", gives the goal as "a definition that the net rows of upstream (R8 to R13, W36, T13,
L94, PR1) can be stated against". The notes of `local-mobius-net` (`db/definitions/nets.toml:64`) do not limit the scope.

**Evidence.**

- R12 (the Virasoro nets), T13 (the net 𝒞(I)) and the chiral case of L94 fit.
- W36 and the full case of L94 do not. They are nets on the Einstein cylinder, covariant under two lifted groups. Their
  time-zero algebras are indexed by arcs, but the rotations are R(s) = e^{is(L₀ᴸ − L₀ᴿ)} up to a phase (W36, V1). With these
  rotations `positiveEnergy` is **false** as soon as the right sector carries a state of positive energy that the left one does
  not balance. W36 also needs the cover: its algebras return after 4π and its unitaries after 8π.
- The local algebras 𝓜(I) of R8, R9 and R13 carry no Möbius group and no vacuum among their hypotheses. R10 and R11 use no net in
  their stated inputs.
- The sectors of L94 and PR1 do not fit either. GL, §2.1, p. 6, gives a covariant representation "a unitary representation
  U_π of the covering group G". `HasPositiveRotationEnergy` is typed on PSL(2,ℝ) and tests integer weights, so it cannot be reused.
  On the cover it would be wrong: a representation with a single weight −1/2 would pass.

**Smallest repair.** Keep the structure. Correct the sentence in `STRANDS.md`. Add to the notes: "This is a chiral net. The
time-zero algebras of a full two-dimensional net are not an instance, because their rotation generator is L₀ − L̄₀." State R8, R9,
R13 and W36 over the bare type `ProperArc →o VonNeumannAlgebra H`, with locality as a separate predicate.

### B3. The modular flow has opposite signs in the cited sources

**Where.** The notes of `local-mobius-net` (line 64) cite GL, Proposition 1.1, and KL, §2.1. A later ground-truth entry for
Bisognano–Wichmann would come from the same pages.

**Evidence.** GL (1.1), p. 5, prints U(Λ_I(2πt)) = Δ_I^{it}, with Λ fixed on p. 4 by CΛ_{I₁}(s)C⁻¹x = e^s x. KL (1), p. 6,
prints the same formula and does not fix the direction of Λ_I there. LN (6.2.1), p. 89, has Δ_I^{it} = U(δ_I(−2πt)) with δ(s)x = e^s x.
Only LN agrees with positive energy in the present convention:

- Borchers' theorem (LN, Theorem 6.3.1, p. 93) gives Δ^{it}U(τ(s))Δ^{−it} = U(τ(e^{−2πt}s)) for P > 0. Since
  δ(r)τ(s)δ(−r) = τ(e^r s), this forces r = −2πt.
- Direct check for one particle on (0, ∞). Take U(τ(t))f̂(p) = e^{itp}f̂(p) for p > 0, and f̂(p) = ∫e^{ipx}f(x)dx. The formula
  Δ^{it} = U(δ(−2πt)) continues to t = −i/2 as s = iπ, so p runs through e^{iσ}p with 0 ≤ σ ≤ π. There f̂ is analytic, because f
  lives on x > 0. The end value f̂(−p) is the conjugate of f̂(p) for real f, as JΔ^{1/2}f = f requires. The other sign
  passes through the lower half-plane, where f̂ has its singularities, for example at p = −i for f = x²e^{−x}.

With `mobiusDilate` as in the code, the printed formula of GL would be a false hypothesis for every net with a nontrivial U.

**Smallest repair.** One sentence in the notes: "With these conventions the modular group of the half-line (0, ∞) is
Δ^{it} = U(mobiusDilate (−2πt)), as in Longo, Part II, (6.2.1). Guido–Longo (1.1) prints the opposite sign."

### B4. Basic lemmas that the first user needs

**Where.** `MobiusAction.lean` and `LocalMobiusNet.lean`.

**Evidence and repair.** None of the following can be read off from the public interface. All are short.

- **The rotation matrix.** `mobiusRot` is `@[no_expose]` over a private `rotationMatrix` (lines 125–133), and no public theorem gives
  the matrix. The database entry `net-mobius-rotation` says that it is represented by that matrix. Add the theorem.
- **Translations and dilations.** Rotations have addition and continuity lemmas. `mobiusTranslate` and `mobiusDilate` (lines 200–216)
  have neither, so they are not yet one-parameter groups. The relation δ(s)τ(t)δ(−s) = τ(e^s t) is missing too.
- **Joint continuity.** Line 77 proves continuity in the point for fixed g. Reeh–Schlieder arguments need gI₀ ⊂ I for g near 1
  when the closure of I₀ is in I, hence continuity of PSL(2,ℝ) × S¹ → S¹. Add `ContinuousSMul PSL (OnePoint ℝ)`. The definition itself
  does not need it.
- **Covariance for elements.** The field is an equality of images (line 43). Add: T ∈ A(I) if and only if
  U(g)TU(g)* ∈ A(gI), written with `star`, which is the form of the sources.
- **The global algebra.** The bicommutant in `vacuum_cyclic` (line 56) is a bare set. Define it as a `VonNeumannAlgebra H`, with the
  lemmas that it contains every A(I) and is the smallest such algebra. The condition ⋁A(I) = B(H) of KL, p. 6, needs it.

## C

### C1. The private action on the projective line duplicates Mathlib

`MobiusAction.lean:27–43`. Mathlib already has `MulAction (ProjectiveSpecialLinearGroup ι K) (ℙ K (ι → K))`, with
`smul_proj_mk` and faithfulness, in `Mathlib/LinearAlgebra/Projectivization/Action.lean:218–232`. `ProjectiveLine.lean` imports that
file publicly. The `letI` shadows this instance by an equal one. Repair: delete `center_fixes_projective` and `projectivePerm`, and
transport Mathlib's instance. Faithfulness on `OnePoint ℝ` then follows. Also add
`(g : PSL) • p = (g : GL (Fin 2) ℝ) • p`, which links to Mathlib's `OnePoint.instGLAction`.

### C2. The trivial net and vacuum uniqueness are untested

`trivialMobiusNet` is `@[no_expose]` (`TrivialMobiusNet.lean:38`) and has no lemmas, so a later file cannot see its algebras.
`HasUniqueVacuum` has no example. Repair: the theorem `trivialMobiusNet.HasUniqueVacuum`, and simp lemmas for `algebras`, `U` and `vacuum`.

### C3. Database wording

- `net-positive-energy`, line 54. The equivalence holds for representations "of PSL(2,ℝ)", and the statement should say so (see B2).
  "The sign gives the mode shift" is not an implication. Say "is consistent with". The equivalence and its sources belong in `notes`,
  since the Lean definition contains only the first sentence.
- `net-mobius-action`, line 38. The last sentence, on arcs, is the content of `net-mobius-arc-action`. Delete it.
- `local-mobius-net`, line 67. The bicommutant is used, so `commutant` belongs in `uses`.
- `local-mobius-net`, line 64. Add two differences: LN, p. 88, states locality as a separate axiom of a Möbius-covariant net, and KL, p. 6, writes
  I′ ≡ S¹ ∖ I where GL, p. 4, and LN Part I, p. 4, take the interior, as the code does.

## Question 1: the axioms

| Field | Source | Comparison | Changes the class of nets? |
|---|---|---|---|
| `ProperArc` | KL "proper intervals", p. 5. GL p. 4. LN p. 87 | Equal to GL word for word. Equal to LN, since non-dense means that the complement has interior | No |
| `algebras` (monotone) | KL A, GL A, LN 1 | Equal. Every algebra contains the identity of H, as for von Neumann algebras on H | No |
| `locality` | KL B, GL D, LN 5 | Equal. Disjoint arcs may share endpoints in both | No |
| `U` | KL C | Equal | No |
| `U` | GL B | Formally stronger, since GL start on the universal cover. Equivalent by GL Proposition 1.1(d), p. 5, and LN Remark 6.2.1, p. 88 | No |
| `stronglyContinuous` | KL C, LN 2 | Equal. GL do not write the continuity out | No |
| `covariance` | KL C, GL B, LN 2 | Equal, since U(g⁻¹) = U(g)* | No |
| `positiveEnergy` | KL D, GL C, LN 3 | Different in form, equivalent on PSL(2,ℝ) (question 5) | No |
| `vacuum`, `vacuum_norm`, `vacuum_invariant` | KL E, GL E | Equal. The vector is data here and an existence statement there | No. It matters only for when two nets are equal |
| `vacuum_cyclic` | KL E, GL E, LN 4 | Equal | No |
| No uniqueness of Ω | LN 4 | Weaker than LN 4, which has a "unique (up to a phase)" vacuum. Equal to KL A–E and GL A–E | Against LN yes, as the notes say |
| `HasUniqueVacuum` | GL F, p. 5 | Equal | – |
| `HasUniqueVacuum` | KL F, p. 6 (⋁A(I) = B(H)) | Equivalent by KL p. 6 and GL Proposition 1.2, p. 6. Not proved in Lean | No |
| Diffeomorphism covariance absent | KL G, p. 6 | Omitted, as the notes say | Yes: these are Möbius-covariant nets and not KL's "conformal nets" |

## Questions 2 to 9

**2. Regions: correct.** Move a point of the interior of the complement to ∞. Then I is a bounded, open, connected, nonempty subset of ℝ,
so I = (a, b) with a < b. These are exactly the open arcs with two distinct endpoints. The circle minus a point is excluded, because its complement
has empty interior. The interior of the complement of (a, b) is (b, ∞) ∪ {∞} ∪ (−∞, a), which is I′ of GL and LN.

**3. Group, action, topology: correct.** The instance is `QuotientGroup.instTopologicalSpace` over the `TopologicalSpace (SL n R)` of
`Mathlib/Topology/Algebra/Group/Matrix.lean:84`, the subspace topology of the matrices. The centre is {±1}, so this is the
Lie group PSL(2,ℝ), and the topological group instance is available. The action is x ↦ (ax+b)/(cx+d), as in LN Part I (1.1.1), p. 3.
KL take PSL(2,ℝ) from the start. GL take the cover and derive U(2π) = 1. LN do the same in Remark 6.2.1. So PSL(2,ℝ) is right for the vacuum
representation of a local net, and wrong for its charged sectors (B2). For joint continuity see B4.

**4. Conventions: all consistent.**

- *Cayley map.* With z = (1+ix)/(1−ix), GL's coordinate −i(z−1)/(z+1) gives −i(2ix)/2 = x. The map of LN Part I, p. 3, is −(x−i)/(x+i) = (1+ix)/(1−ix).
  Put x = tan(φ/2). Then z = e^{iφ} and dx/dφ = ½(1+x²) > 0. So increasing x is counterclockwise, 0 ↦ 1, 1 ↦ i, and (0, ∞) is the upper semicircle.
- *Rotation.* Let w = y + ix for the column (x, y). The matrix gives x′ = cx + sy and y′ = −sx + cy, with c = cos(θ/2) and s = sin(θ/2).
  So w′ = (c + is)w = e^{iθ/2}w, and z = w/w̄ becomes e^{iθ}z. The matrix is R(ϑ) of GL (B.1), p. 20, and of LN Part I, p. 4. At θ = 2π it is −1,
  so the period in PSL(2,ℝ) is 2π.
- *Translation and dilation.* The matrices (1, t; 0, 1) and diag(e^{s/2}, e^{−s/2}) give x + t and e^s x. They are T and Λ of GL (B.1).
- *Sign of the energy.* U(R_θ) = e^{iθL₀} acts on ker(L₀ − n) by e^{inθ}. The definition removes exactly n < 0.
- *Translations.* With T = (0, 1; 0, 0) and S = (0, 0; −1, 0), R′(0) = ½(T + S) and S = R(π)TR(−π). S generates x ↦ x/(1−tx), with velocity x² ≥ 0.
  So L₀ = ½(P + P₀), where P₀ is conjugate to P by a rotation, and P ≥ 0 gives L₀ ≥ 0. Conversely, conjugation by the dilations gives
  ½(e^sP + e^{−s}P₀) ≥ 0, hence P ≥ 0 as s → ∞. This is LN Part I, Proposition 1.4.1, p. 8, and GL Lemma B.4, p. 21.
- *Virasoro.* `IsVirasoro` with m = 0 gives [L₀, L_n] = −nL_n. So L_{−n}Ω has energy n > 0, and e^{iθL₀}L_n e^{−iθL₀} = e^{−inθ}L_n.
  For T(z) = ΣL_n z^{−n−2} this gives U(R_θ)T(z)U(R_θ)* = e^{2iθ}T(e^{iθ}z). Supports move counterclockwise, as in `covariance`.

**5. Positive energy: equivalent, and the status is stated correctly.** Since R(2π) = 1 in PSL(2,ℝ), θ ↦ U(R_θ) is a strongly continuous representation of the
circle group. Its Fourier projections P_n have sum 1 and L₀ = ΣnP_n, so L₀ ≥ 0 if and only if P_n = 0 for n < 0. This rests on the decomposition for compact
groups, on the period 2π and on strong continuity. The entry calls the equivalence cited and external to Lean, which is right. Kowalski,
Corollary 5.4.2(2), is on printed p. 196, PDF p. 200, as cited.

**6. Covariance, locality, vacuum: correct.** The union of the A(I) is closed under the adjoint and contains 1. Its bicommutant is
therefore the smallest von Neumann algebra containing it, which is ⋁A(I), and a dense orbit is cyclicity. Reeh–Schlieder, Bisognano–Wichmann,
additivity and Haag duality are theorems from these axioms (GL Proposition 1.1, LN §6.2). None is a field, and none is excluded. Strong additivity, the split
property, finite index, trace-class heat, separability of H and diffeomorphism covariance do not follow and must be hypotheses.
L94 names these among its inputs.

**7. Degenerate cases: the same as in the sources.**

- dim H = 0 is excluded by ‖Ω‖ = 1. For dim H = 1 only the trivial net exists, since Ω spans H and is fixed.
  KL, p. 6, admit it ("unless A(I) = ℂ identically").
- A(I) = ℂ on a larger H is excluded by cyclicity.
- If all A(I) equal one algebra M, locality makes M abelian. Then the modular group is trivial, so U is trivial by Bisognano–Wichmann. M = L^∞(X) on L²(X)
  is such a net. It satisfies A–E of KL and GL, and `HasUniqueVacuum` leaves only dim H = 1. LN 4 excludes the others.
- H may be nonseparable. KL allow this in their footnote 2, p. 7.

**8. Lean design: sound, with B4 and C1.** Mathlib has no other action of PSL(2,ℝ) on `OnePoint ℝ`, and the GL action is an action of another type, so there
is no diamond. `ProperArc` is a `def`, so it inherits nothing from the subtype. `locality` states disjointness for the underlying
sets, which is right. One universe for H is enough. `@[no_expose]` does no harm on `netCayley`, `compl` and the two actions, whose lemmas
characterise them. It does on `mobiusRot` (B4) and `trivialMobiusNet` (C2). Instance resolution was not tested by a build.

**9. Database: the statements agree with Lean, apart from C3.** All locators in the notes were checked and are correct: KL pp. 5–6, GL pp. 4–5 with
Proposition 1.1(d) on p. 5 and axiom F on p. 5, LN pp. 87–88 with uniqueness in axiom 4, GL's coordinate on p. 4, and Kowalski.

## Unchecked

- No `lake` run. Claims about instances and about what `@[no_expose]` hides come from reading the files.
- Reeh–Schlieder, Bisognano–Wichmann and the equivalence of the two forms of irreducibility are cited from the sources. Their proofs were not checked.
- The upstream rows were read only for the kind of net they use.
