# Review of `modules/free-field-net/proposal.md`

Reviewer: Claude Opus 5.6, 2026-12-22, independent reader without the authors' context. Read against the Lean definitions in `lean/CftAnyons/Defs/` as they
stand in the shared checkout. Grades: blocker (a claim is false), major (a step is unjustified and needs a new idea), minor (a local repair, stated), nit.

## Part A, §4: the field `spatial`

| Claim | Verdict |
|---|---|
| A1, one place of use; the weaker form suffices | **true** |
| A2, second proof of §4.3: Haag dual + `HasSpatialSplit` ⇒ every family on all proper arcs is spatial on every arc | **true**, and separability is not needed either |
| A3, first proof of §4.3 | **true**, superseded by A2 |

**For the ruling:** on paper the field `spatial` can leave the star altogether. `haag` and `split` give what the code needs. No blocker and no major in part A.
A2 is a paper proof that I checked line by line. It is not in Lean.

*State of the repository.* While I was reading, the advisor removed `spatial` from `rational-vacuum-net` (ruling of 18:36 in `STRANDS.md`), by another route: `pasted-criterion`, from `split` and `implementers`, for pasted families only. A2 is
independent of that route. It uses `haag` in place of `implementers`, holds for every locally normal family on all proper arcs, and confirms the ruling. Nothing below asks for a second module. The text of part A refers to the interfaces as they were at `6f2a28d`.

### A1

Checked:

- Search over `lean/CftAnyons`: `HasSpatialArcRepresentations` occurs in its own definition file and in `Results/Nets/ReferenceVacuumCopy.lean` at lines 96, 116, 203 only. Its rule `exists_equiv` is called once, at line 102, in
  `criterion`, for `h.rep I.compl` with `h : A.IsLocallyNormalFamily univ π`. `vacuum` and `vacuum_three` pass the hypothesis on.
- `modules/free-field-net/ReferenceVacuumCopyFamilies.lean` elaborated by me: no error, axioms `propext, Classical.choice, Quot.sound`. The diff against the verified file is the header, the new definition with two rules,
  the name of the hypothesis at three places, one line of one proof, and the final example, which is left out.
- `moving-vacuum-data-exists/lamport.tex`, all steps. The hypothesis enters only in ⟨1⟩8 through `vacuum_three`. The absorbing unitaries (⟨1⟩3, ⟨1⟩6) come from `transition-gate-rules.absorb_family`. Its verified Lean form
  `HasSpatialSplit.exists_absorb_family` has the hypotheses `HasSpatialSplit` and `IsRotationCovariant` and uses the split with `b = 1`. The transitions (⟨1⟩2) come from `two-copy-base` and `two-copy-family`, whose Lean files do not mention it.
- `cyclic-vector-code-exists/lamport.tex`, all steps. `of_data` (⟨1⟩1 to ⟨1⟩10) does not have the hypothesis. ⟨1⟩11 hands it to `moving-vacuum-data-exists`. The assumed input (C2) has strong additivity only, and so has its statement in `Contract.lean`.
- `Star.lean`: the field is read by nothing except the open `nonempty_cyclicVectorCode`.

### A2

I rebuilt the proof from the Lean forms.

1. *Arcs.* For every proper arc `I`, also one that contains ∞ or has it as an end point: `I.compl` is a proper arc (`ProperArc.compl`), so it contains two arcs with disjoint closures, and one of them, `K`, compactly. Put `L = K.compl`. Then `closure I ⊆ L`, and
   `closure L.compl ⊆ (L)ᶜ` because `L` is open, so `I` and `L.compl` satisfy the hypothesis of `HasSpatialSplit`. Take two disjoint arcs `J, J₂` inside `L.compl` and `M = J₂.compl`. By `ProperArc.le_compl_of_disjoint` both `L ≤ M` and `J ≤ M`, and `M` is proper by construction.
   No case for ∞ and no orientation enters.
2. *`A(I) ⊆ N ⊆ A(L)`* for `N = W⋆(B(H) ⊗ 1)W`. The first is the split at `b = 1`. For the second, `W b W⋆ = 1 ⊗ b` for `b ∈ A(L.compl)` (split at `a = 1`), so `N ⊆ A(L.compl)' = A(L.compl.compl) = A(L)` by `IsHaagDual` at `L.compl`.
3. *`φ(T) = π_L(W⋆(T ⊗ 1)W)` is a normal unital representation of `B(H)` on `H`.* The rules `map_add`, `map_smul`, `map_mul`, `map_star` of `IsLocallyNormalRep {L}` hold on `A(L) ⊇ N`. `T ↦ T ⊗ 1` is strong-to-strong continuous on bounded parts and does not increase the norm, so `IsNormalOn` of `π_L` on `A(L)` gives it for `φ`.
4. *`φ` is a multiple of the identity.* `H ≠ 0` because of the vacuum. For a unit vector `ω` let `q = φ(|ω⟩⟨ω|)` and `𝓜 = qH`. The map `x ⊗ ζ ↦ φ(|x⟩⟨ω|)ζ` is an isometry `H ⊗ 𝓜 → H` that intertwines `T ⊗ 1` with `φ(T)`. Its range contains the ranges of all
   `φ(|x⟩⟨x|) = φ(|x⟩⟨ω|)φ(|ω⟩⟨x|)`, and the finite sums of these over an orthonormal basis tend strongly to `φ(1) = 1` inside the unit ball. So it is onto. This is shorter than the maximal orthogonal family of the note and gives `𝓜` explicitly.
5. *Multiplicity.* For `M₂` compactly inside `J` the split of `J.compl` and `M₂` gives `W'` with `W'⋆(1 ⊗ T)W' ∈ A(J.compl)' = A(J)`. So `A(J)` contains isometries with orthogonal ranges as soon as `dim H > 1`. Their images under `π_M` commute with `π_M(A(L)) = π_L(A(L)) ⊇ φ(B(H))` (locality for the disjoint `J, L`, then compatibility for `L ≤ M`).
   The commutant of `φ(B(H))` is `1 ⊗ B(𝓜)`, so `dim 𝓜 = ∞`.
6. `T ↦ W⋆(T ⊗ 1)W` has the multiplicity space `H`. If `dim 𝓜 = dim H`, a unitary `V` of `H` gives `π_L(x) = VxV⋆` on `N`, and `π_I = π_L` on `A(I)` by compatibility for `I ≤ L`.

The points that were to be tested:

- *Compatibility* is used for `L ≤ M` and `I ≤ L` only. Both arcs lie in `univ`, and the hypothesis `I ≤ J` of the field `compatible` holds. The map `π_J` is not needed.
- *Normality* is used for the one arc `L`.
- *`dim H = 1`.* All operators are scalars and `map_smul`, `map_one` give `π_I(a) = a`. `2 ≤ dim H < ∞` contradicts `H ≅ H ⊗ H`, which the split gives for any one pair of arcs.
- *Strong additivity, irreducibility, inner continuity, factors:* not used, also not silently.
- *Separability* is used in the note at step 2 and step 4, to get multiplicity exactly ℵ₀ on both sides. **It is not needed.** Let `(e_x)_{x∈X}` be an orthonormal basis of `H`. The isometries `t_x ξ = W⋆(ξ ⊗ e_x)` have orthogonal ranges, so by step 5 `𝓜` contains `|X|` orthonormal vectors, and
  `dim 𝓜 ≤ dim H = |X|` because `𝓜 ⊆ H`. So `dim 𝓜 = dim H` always. This also covers `dim H = 1`. In Lean the separable case is the easier one, and the star has separability from the heat, so keep the hypothesis there if it saves work.
- *Counterexample.* I looked for one with a finite or smaller multiplicity and with a non-separable `H`. Step 5 excludes both. Without `haag` or without `split` the argument has no replacement, and the constant diagonal net on `ℂ²` shows that `split` cannot simply be dropped (`split` and both forms of `spatial` fail, `haag` holds).

Minor findings:

- **A2.1 (minor).** §4.3 step 1 asks for `J` *compactly* inside `L.compl` and leaves the choice of `M` open. Repair: `J, J₂` disjoint inside `L.compl`, `M = J₂.compl`, as above.
- **A2.2 (minor).** `hasSpatialArcFamilies_of_split` in `FreeFieldNet.lean:354` has the hypothesis `IsStronglyAdditive`. It is superfluous. Drop it, and `SeparableSpace` if the cardinal argument is taken. §1 item 4 and the table of §5.3 name strong additivity as an ingredient as well.
- **A2.3 (minor).** §7 step 3 and §6.3 count 600–1000 lines for this. That is the first proof. The second needs one lemma on normal representations of `B(H)`.

Consequence for the interfaces, if this route is ever wanted: `reference-vacuum-copy` would take `IsHaagDual` and `HasSpatialSplit`. `moving-vacuum-data-exists` and `cyclic-vector-code-exists` have both already, so they lose a hypothesis and gain none.

### A3

The steps are right. Irreducibility follows from `haag` and `split` alone. Step 1 cuts an arc at no more than two points, one at a time, which is what `IsStronglyAdditive` allows. Step 2 is step 5 above. In step 3 a von Neumann algebra that contains two isometries with orthogonal ranges is properly infinite,
and the kernel of a normal representation of a factor is 0. I read Blackadar III.2.2.8, III.2.2.9 and III.1.3.7 in `refs/blackadar/Cycr.pdf`: III.2.2.9 asks for properly infinite and locally countably decomposable commutants, which separability gives, and its proof applies to the given isomorphism, as the note says.
With A2 there is no reason to formalise this proof or to enter Blackadar as a truth (§8 item 2 falls away).

## Part B, §2: the ultralocal Bose net

| Claim | Verdict |
|---|---|
| (a) all fields except the old `spatial` | **true** |
| (b) the old `spatial` fails, no cyclic separating vacuum, no `LocalMobiusNet` | **true** |
| (c) local rigidity from one type I factor | **true**, and general as stated |
| (d) cyclic vector code from word bases | **true** |

No blocker, no major. So the ultralocal net satisfies all eight fields of the present `rational-vacuum-net`, on paper.

### Checked

**(a)** Formulas (1) and (2), the generation of `𝓑(P)` by the `θ_P(f,g)`, `𝓑(P)' = 𝓑(1-P)`, isotony, Haag duality, inner continuity and irreducibility are right. The sign of the rotation agrees with `mobiusRot_smul_circleTurnPoint` and with `covariant`. The trace is
`∏_m (1-e^{-t(|m|+1)})⁻¹`, finite for `t > 0`, and only the empty occupation has eigenvalue 1.

*Split.* With `H = H₁⊗H₂⊗H_Q`, `ab` acts as `a₁⊗b₂⊗1` and `a ⊗ b` as `a₁⊗1⊗b₂⊗1`, so any unitary `H_Q ≅ H_{1'}⊗H_{2'}` gives the exact equation `W(ab)W⋆ = a ⊗ b` of `HasSpatialSplit`. `Q` contains a non-empty open set, also when one of the arcs contains ∞, so `dim H_Q = ∞`.

*Implementers.* `u_g u_h = u_{gh}` by the chain rule, so (D3) holds with phase 1. (D2): the points of `I.compl` are fixed, `I.compl` is open, so `g' = 1` there and `u_g` is the identity on `K_{I.compl}` and commutes with `P_I`. Hence `U_g` commutes with all `θ_{1-P_I}(f,g')`. The case `g = 1`, with empty set of moved points, is covered.

*Projective continuity.* The definition gives lifts `F_s` with no monotonicity and no periodicity. `F_s` minus the increasing lift of `h(s)` from `circleDiffeoGroup` is continuous and integer valued, so constant, and `∂_t F_s > 0`. `ContDiffAt ℝ ∞` at the points of `S × ℝ`, in the ambient space, makes `F` and
`∂_t F` continuous on `S × ℝ` for an arbitrary set `S`. Compactness of `[0,1]` is enough for the integral, and `S` need not be locally compact. The substitution and the passage to all `k, f` and then to `H` are right.

**(b)** The representation `a ⊗ 1 ↦ vav⋆` is strong-to-strong continuous on bounded parts and extends off `A(I)` by any values, so it is an `IsLocallyNormalRep {I}`. For the third item I read Guido–Longo Prop. 1.1 and 1.2 in `refs/covariance/guido-longo-9505059.pdf`. They need positive energy, an invariant vector and cyclicity for the global algebra.
The net is irreducible, so every non-zero vector is cyclic, and the conclusion holds for every choice of `U` and of the vector.

**(c)** Checked against `HasLocalRigidity`, which gives one map `π` on the bounded arcs.
- Step 1: `I₀.compl` contains ∞. `IsStronglyAdditive` with `p = ∞` gives two half-lines, and an arc compactly inside a half-line is bounded, so `IsInnerContinuous` gives generation by bounded arcs disjoint from `I₀`. Each product `ab` lies in one bounded arc, where `π'` is multiplicative.
- Step 2: `π'(A(I₀)) ⊆ A(I₀)`, so `ζ` can be taken in `E` and `s` lies in `B(E) = A(I₀)`. This is what makes `s` commute with `A(J)` in step 3.
- Step 3: for `I₀ = (a,b)` and `L = (c,d)` with `c < a < b < d`, strong additivity at `a` and at `b` gives `A(L)` from `(c,a)`, `I₀`, `(b,d)`. The relation `π'(x)s = sx` passes to products, sums and bounded strong limits.
- Step 4: `ρ = η = id`, `R = 1` in every bounded `C`, by `isLocalisedIn_id` and `isTransportable_id`.
- `E ≠ 0` because `H ≠ 0`. Separability is not used. Inner continuity and strong additivity are.

**(d)** Checked against `CyclicVectorCode`, `BinCircuit`, `IsBinShift`, `IsBinSupportedOn`.
- *Shift and seam.* `R(1/n)V_n(⊗x_j) = V_n(⊗x_{j-1})`, and the term `j = n-1` returns to place 0 by `u^n = 1`. This is `S(b w) = b(i ↦ w(i-1))`. At `n = 1` it says `R(1) = 1`.
- *Children.* `v² = u` puts the left half of cell `j` at `2j` and the right half at `2j+1`, with `2j+1 < 2n`, so no wrap occurs. This matches `2·p.val` and `2·p.val + 1`. The inner product of `inner_pairOp` is conjugate linear in the first entry, so the matrix is `⟨ε'_x ⊗ ε'_y, Dε_a⟩`, and `hasSum_pair` is `⟨Dε_a, Dε_{a'}⟩ = δ`. The basis `ε'` of stage `k+1` is chosen
  once and used as output of stage `k` and as input of stage `k+1`, as the structure demands.
- *Support.* The cells are half-open and the cell arcs open, which differ by null sets. The matrix unit argument gives both halves of `IsBinSupportedOn`: zero if the words differ off the run, and no dependence on the common letters. The run may cross the seam. `r < n` holds for large `k` because `J` leaves out an open arc.
- *Universe.* `H : Type`, letters are vectors of `E ⊆ H`, so `β k : Type`, and countable.
- `VacuumWordBases.code` elaborates without `sorry`, with the three standard axioms.
- `fock_check.py` run by me: all numbers of §2.6 agree, also at degree 5.

### Findings

- **B1 (nit).** `IsStronglyAdditive` does not say that `I₁` and `I₂` are disjoint, and the table uses `P_I = P_{I₁} + P_{I₂}`. Repair: they are the two components of `I ∖ {p}`, or use the projection of `I₂ ∖ I₁` and monotonicity of `𝓑`.
- **B2 (nit).** Guido–Longo is hep-th/9505059 in our `refs/README.md`, not funct-an.
- **B3 (nit).** The proof of (c), step 2, is now `normal-representation-isometry`. §2.4 can cite it.

## Part C, §3 and §5.2–5.3

### The milestone

Elaborated by me: 32 declarations with `sorry`, as stated, and no error. `exists_circleNet_noncommutative_code` says what §3.2 says. Its conclusion contains every hypothesis of the verified `uniform-inverse-of-code` (heat, rotations, Haag duality, inner continuity, a code), for the same `A`, `R`, `X`, so the lattice realisation follows with no hypothesis on the net.
It says nothing on `split`, `rigid`, `implementers`, and the note says so.

I read all 32 open statements for truth as stated. **All are true.** Points that could have failed and do not:

- `ultralocalRot` is made from `exists_turnRotation.choose`, whose statement does not record `(u_x f)(t) = f(t-x)`. The later statements must therefore hold for every such choice. They do: the word bases use only the group law, `r 1 = 1` and the covariance of the projections.
- `expRankOne` and `expAlgebra` are junk for a `P` that is not a projection. Every statement about them assumes `IsStarProjection`. That operators with formula (1) exist is needed for `commutant_expAlgebra` and is not among the listed statements.
- `isBinSupportedOn_of_commute` holds for an empty alphabet and for empty `ι`.
- `exists_netDynamics` needs separability and has it.

Findings:

- **C1 (minor).** §3.2 plans seven modules and says that the milestone needs no database entry because the construction stays private. Both cannot hold. `IsExponential`, `expAlgebra`, `leftFactor`, `arcProjection`, `ultralocalNet` and `VacuumWordBases` occur in the typed outputs of several modules, so they are public, and `scripts/db.py` rejects a public definition outside
  `ForMathlib/` that the database does not name. Repair: one file with private constructions, as `indicator-cylinder-net` (417 lines) does it, which 1950 lines make unattractive, or entries for these definitions.
- **C2 (nit).** Superfluous hypotheses: `Nontrivial E` in `centralizer_leftFactor`, `h₀` in `exists_netDynamics`, and see A2.2.

### §5.2

The table is right for the star of that time. With the present star the second row reads "yes" without a condition on `spatial`. The two remarks below it are right: `h = |m|+1` moves the two frequency halves in opposite directions, and the projections on them are not local.

### §5.3, the independence table

| Row | Verdict |
|---|---|
| old `spatial` | right. The field is gone |
| weaker `spatial` | right. `haag` and `split` are enough (A2) |
| `haag` | right. I checked every other field for `A(I) = ℂ`, with `R = 1` |
| `additive` | right, and `rigid` holds too, see C4. So `additive` **fails alone** |
| `split` | first example right for the star of that time. For the present star it is better than the note says, see C3. The second example is unproved; do not cite it |
| `rigid` | the argument of §6.2 is sound where it is written out. The other fields rest on the literature, as marked |
| `dynamics` | right, see C5 |
| `tomita` | right, and by now `CircleNet.hasTomitaAt` is verified for every net |
| `implementers` | open, also for me |

- **C3 (minor, a result).** With `spatial` gone, the **constant diagonal net on `ℂ²` satisfies every field of `rational-vacuum-net` except `split`**. So `split` is independent of the other fields. `audits/2026-12-22-net-hypotheses.md` §4 lists this as open. In Lean, for every net with one algebra `M` for all arcs: `rigid`, `additive`, `rotation` with `R = 1`,
  `implementers` with `U = 1`, and `haag` if `M' = M` (`scratch/review-ultralocal/ConstantNet.lean`, no `sorry`). `tomita` is general, `dynamics` holds with `X = diag(1, e⁻¹)` (on paper), and the failure of the split is the example in `Defs/TwoCopyTransition.lean`. The net is reducible, which it must not be under `split`. Whether `split` is independent
  among irreducible nets this does not say.
- **C4 (minor, a result, on paper, by me, unreviewed).** `rigid` for the even ultralocal net, "not checked" in the note, holds. Let `π' = id` on the bounded arcs disjoint from `I₀`, and let `Π_ℓ`, `Π_r` be the parities of the two half-lines beside `I₀`. The commutant of the even algebras of the two half-lines on the even Fock space is the sum of the four blocks `B(H_{I₀}^{σ_ℓσ_r})`, with `Π_ℓ`, `Π_r` central.
  On the block `(+,+)`, `π'|A(I₀)` contains one of the two irreducible representations of `A(I₀) = B(H⁺) ⊕ B(H⁻)`. Take odd self-adjoint unitaries `w ∈ B(H_{I₀})`, `w_ℓ`, `w_r` in arcs beside `I₀`. Transport of the intertwiner with the commuting pairs `ww_ℓ`, `ww_r` gives it on the other blocks. So `π'` contains `id` or `α = Ad w`, by an isometry that intertwines all bounded arcs.
  `α` is transportable, and in `C` its conjugate is `Ad w_C` with `R = ww_C`.
- **C5 (nit, an addition).** On non-separable spaces `dynamics` does fail alone: take `L²(S¹, E)` with `E` non-separable in §2. The proofs of the other fields do not use separability, only that the dimensions in the split agree. So the content of `dynamics` as a condition on `(A, R)` is exactly that `H` is separable.
- **C6 (nit).** The table should say which star "all other fields" refers to. It was written for the one with `spatial`.

## Not checked

The line and risk estimates, §6 except the argument of §6.2, the literature locators outside part A and §2.3, and the numbers of the table in §5.1.
