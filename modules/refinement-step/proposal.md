# Design of refinement-step (L41 §3)

Source: `research/net-vector-lattice.md` §3 and its review at a19ec78, with W18 item 4 for the bank.
Review of this design: `audits/2026-12-22-refinement-step.md`. All its findings are applied.
Draft: `scratch/bank/RefinementStep.lean`. Example: `RefinementExample.lean`. Check of the clock equation: `RefinementClock.lean`.

**State.** The draft elaborates at the default heartbeat limit. Eleven statements are open (`sorry`). `insertion-isometry`
and `stage-algebra` are proved, `group-words` except for one output. `refinementStep` and `stageStep` are proved from the
open statements and verified modules. The example has no `sorry`. No gap and no false step was found in §3 of the source.

## 1. Conventions

- Old ring: `n` parents of `t` sites. New ring: `m = 2n` children of `s` sites. Ring sizes are literally `n * t` and
  `m * s`, as in `angular-collars`. In L41, `t = R m_N` and `s = R' m_{N'}`. Parent `p` has the children `2p`, `2p+1`.
- Hypotheses on sizes: `t ≤ 2s`, `0 < R`, `0 < R'`, `R ∣ 2R'`. Write `q = 2R'/R`. `d = 0` and `d' = 0` are allowed.
- Morphisms compose left to right. An isometry of `C` satisfies `f ≫ f† = 𝟙`.
- Spin words are functions on `ZMod n`, words of unit maps are indexed by `Fin n`; `ZMod.finEquiv n` compares them.
- `g (a, r)` are the unit copies of one group: spin `a : Fin d`, mark `r : Option (Fin R)`, `none` for no mark.
- The regrouped word of `n` group maps is `unitWord id n h ≫ (blockPowerIso Y t n).hom`. For letters of one family it is
  `unitWord g n u ≫ …`, as in `neutral-ring-idle.groups`. The output `unitWord_id_comp` compares the two. No entry is needed.
- `G` is the product of the lifts, the pairs first. `V = G₁ ∘ v` and `α = Ad G ∘ ι`. `G` and `V` do not depend on `ι`.
- Run starts. `exists_blockGate` has the form of `ring-of-blocks.gate`: `a * s` sites from the integer `j * s`. The outputs
  on the ring of children have the form of `angular-collars.support`: `s * size` sites from the natural `s * start.val`.

## 2. Database entries

The Lean forms are at the start of §10. Everything else is reused unchanged.

| Entry | Sentence |
|---|---|
| `neutral-ring` | The ring space of the unit puncture on `M` sites. |
| `ring-postcomposition` | Postcomposition with `F : Y^N ⟶ Y^M` as a bounded map between ring spaces of one puncture. |
| `stage-algebra` | The algebra of natural families under a name that does not unfold. The `CStarAlgebra` instance belongs to it. |
| `stage-algebra-equivalence` | The identity, as a star isomorphism from the stage algebra to the algebra of natural families. |
| `stage-projection` | The neutral projection after that isomorphism. |
| `stage-arc-subalgebra` | The preimage of the arc subalgebra under that isomorphism. |
| `group-mark-wave` | The amplitude `(nR)^{-1/2}` if exactly one group is marked, otherwise `0`. |
| `group-code-map` | The spin word `w` goes to `∑_l χ l • ⨂_p g (w p, l p)`, summed over the mark configurations `l`. |
| `arc-unitary-layers` | At most `depth` layers of unitaries in the algebras of disjoint runs of at most `width` groups. |

The clauses of `ArcUnitaryLayers` are, in order and form, the three hypotheses on `layers` in `angular-collars.support`.
That verified module stays as it is. The matrix of the mark isometry is private in `mark-wave`.

## 3. The stage algebra

The advisor's form is confirmed: an additional opaque algebra with a star isomorphism, and no verified module changes.
Heartbeats for building `StageTower.Observables` and then `Observables.Local`:

| Form | Observables | Local |
|---|---|---|
| `naturalFamilyAlgebra` as it is (audit) | 303855, over the limit | not measured |
| `attribute [local irreducible] naturalFamilyAlgebra neutralProjection` | 87746 | 73183 |
| `StageAlgebra`, `stageProjection` | 2218 | 2134 |

The definitions go to `Defs/StageAlgebra.lean`, the rules to the module `stage-algebra`. Only the instance and `stageEquiv`
unseal the name. The helper modules work with `naturalFamilyAlgebra`. Only `stageStep` crosses over, by `exists_stageHom`. The
tower modules use the stage algebra alone. The draft builds `StageTower.Observables` on it at the default limit.

## 4. Split

One prover per row, one sitting each. The outputs are written out in §10.

| Module | Outputs | Inputs from modules | State in the draft |
|---|---|---|---|
| `insertion-isometry` | `detailInsertion_comp_dagger`, `ringPostcomp_isometry` | none | proved |
| `stage-algebra` | `stageProjection_apply`, `norm_stageEquiv`, `stageProjection_surjective`, `mem_stageArc`, `stageArc_mono`, `stageArc_commute`, `exists_stageHom` | `natural-arc-algebra.mono`, `.commute`, `bank-embedding.neutral_surjective` | proved |
| `mark-wave` | `exists_markSplit`, `markWave_norm` | none | open |
| `group-words` | `unitWord_id_comp`, `unitWord_append_blockPowerIso`, `unitWord_unitWord_blockPowerIso`, `unitWord_blockPowerIso_detailInsertion` | none | last one open |
| `pair-unitary` | `exists_pairUnitary` | `insertion-isometry`, `group-words`, `neutral-ring-schedule.words`, `.reassociate`, `unit-isotypic-unitary.extend` | open |
| `block-gate` | `exists_blockGate`, `exists_singleGate` | `ring-of-blocks.gate`, `unit-code-ring.arc`, `ring-locality.adjoint`, `.plain`, `spherical-trace.nested`, `group-words` | open |
| `group-code` | `groupCode_apply`, `groupCode_isometry`, `groupCode_markWave` | `neutral-ring-schedule.words`, `.reassociate` | first one proved |
| `group-gate-lift` | `exists_gateLift`, `exists_layerLift` | `block-gate`, `group-code`, `neutral-ring-schedule.words`, `unit-isotypic-unitary.extend` | open |
| `group-pair-step` | `exists_pairLift` | `pair-unitary`, `block-gate`, `group-code`, `group-words`, `neutral-ring-schedule.words` | open |
| `refinement-step` | `refinementStep`, `stageStep` | `insertion-isometry`, `stage-algebra`, `mark-wave`, `group-gate-lift`, `group-pair-step`, `bank-embedding.exists_unique`, `.injective`, `bank-locality.vacancy`, `angular-collars.support` | proved from the above |

`block-gate` also uses the rules of `natural-family-algebra` in `NaturalFamilyRules.lean` (`norm_eq_iSup_block`: a natural family
is determined by its diagonal blocks). The first four rows and `group-code` can start at once: `neutral-ring-schedule`
and `ring-of-blocks` are verified. `pair-unitary` does not wait for `block-gate`.

`refinementStep` gives the pairs, the layers, `G` and `V` for the given mask, and `α` for every `ι` with the bank equation.
`stageStep` mentions neither the mask nor `ι`. With `M k = n k * t k` and `n (k+1) = 2 * n k`, its second clause is
literally the field `π_α_comp_V` of `StageTower.Observables`.

## 5. Proof sketches

**mark-wave.** Finite sums. The matrix is `∅ ↦ ∅∅`, `r ↦ q^{-1/2} ∑_{x=qr}^{q(r+1)-1} x` on the concatenated children (`markSplit` of the
first draft). Division by `q` splits `{0,…,2R'-1}` into `R` runs of length `q`, which uses `R ∣ 2R'`; this gives
orthonormality. For the wave fix `l'`. With no mark or at least two marks in `l'` every summand is `0`: the matrix never creates
a mark or puts two into one pair. With one mark `x` in the pair `p`, only `l = (p ↦ x / q)` contributes, with
`(nR)^{-1/2} q^{-1/2} = (mR')^{-1/2}`.

**group-words.** Three outputs are proved, two of them by the reviewer: the append lemma by induction on the first word, and
regrouping in two steps from it. For the insertion, first show that `insertAux` of a concatenated mask is the product of the two
insertions up to `tensorPowIso`, by induction on the first mask. Then induct on `n` with the append lemma.

**exists_pairUnitary** (matching complements).
1. The maps `g(a,r) ≫ detailInsertion` are orthonormal copies in `Y^{2s}`, by `detailInsertion_comp_dagger`.
2. The right sides are orthonormal copies, by `hP`, `hμ` and orthonormality of the words of `g'`.
3. Both families have the finite index set `Fin d × Λ`. `unit-isotypic-unitary.extend` gives a unitary that maps one to the other.
   Both span subspaces of equal dimension in the finite dimensional `Hom(𝟙, Y^{2s})`, so the complements match.

**exists_blockGate.** `ring-of-blocks.gate` gives `W` in the arc subalgebra with its action at every puncture.
- Unitary, if `T` is: the block of `star W` is the adjoint block (`block_star`), the arc operator of `T†`
  (`ring-locality.adjoint`; the nested solution of the block is standard by `spherical-trace.nested`). Arc operators at a fixed
  start multiply. So `star W * W` and `W * star W` have identity blocks, and the blocks determine a natural family.
- Action: `unit-code-ring.arc` on the ring of blocks, with the unit as source and `f = 𝟙`, for every integer start. `hτ` is its
  hypothesis. The seam phase of the unit is `1`.
- `M` is a variable with `m * s = M`. Prove it for `M = m * s` after `subst`.

**exists_singleGate.** The case `a = 1` for arbitrary words. The family is chosen before the word, so `unit-code-ring.arc`, which has
finitely many letters, does not apply. One block does not cross the seam: use `ring-locality.plain` and the append lemma.

**group-code.** `isometry`: words of orthonormal copies are orthonormal, `blockPowerIso` is unitary, `∑|χ|² = 1`. `markWave`: a
configuration with exactly one mark is a group `a` with its mark `i`; reindex the sum.

**exists_gateLift.** Let `r = min size m`. The runs of `size` and of `r` groups are equal as sets.
1. `IsBinSupportedOn` gives a matrix `f(u', u)` on words of the run. If `d > 0` an exterior word exists, so `f` is unitary. If
   `d = 0` the word space is `0` and `W = 1` works.
2. The words `(u, l)` of the run and the combinations `∑_{u'} f(u', u) (u', l)` are two finite families of orthonormal copies in
   `X^r`, `X = Y^s`. `unit-isotypic-unitary.extend` gives a unitary `B` from one to the other.
3. Apply `exists_blockGate` with `T = B`, `v = g`, `j = start.val`. It holds for every start, so a gate through the seam needs no
   case of its own. Left is the index map from position `finRotate^(-j)` to `ZMod m`, and `a * s = s * a`.
4. Marks are untouched, so the intertwining holds for every `χ`. Size `0`: `f` is a phase. Size `≥ m`: the arc is the whole ring.

**exists_layerLift.** Choose a lift for each gate; induct over the two lists with `map_mul`.

**exists_pairLift.** Apply `exists_pairUnitary` to every parent and lift with `exists_singleGate` on `n` groups of `2s` sites, `M = m s`.
- `unitWord_blockPowerIso_detailInsertion` inserts the vacancies parent by parent. Induction on `p` replaces the letters one by one.
- Regrouping in two steps with `a = 2` turns the `n` pairs into `m` children, and `hχ` collects the marks into `χ'`.
- `L.inner_pairOp` identifies the spin coefficients with `L.pairOp`.

**refinement-step.** Proved in the draft. `(ι T)₁ v = v T₁` is `bank-locality.vacancy` at the unit puncture, for every `T` and every
vector. `V` is isometric because `G₁` is unitary and `v` isometric. `α` is injective by `bank-embedding.injective`. Take the
nested existentials apart with `Exists.imp`: `rcases` alone costs more than the default heartbeat limit.

## 6. The comparison `C_k`

Isometry, rotation covariance and the action of lifted spin matrices suffice for the gate layers, **not for the pair
step**. Counterexample: let `C^∅ w` be the word `w` with no mark. It has all three properties. Take `C^∅` at stage `k` and the
one-mark wave at stage `k+1`. The pair step sends no mark to no marks, so `V C^∅_k = C^∅_{k+1} L_k`, which is orthogonal
to the range of `C_{k+1}`. What is missing is the mark amplitude `χ`. `exists_pairLift` takes any `μ`, `χ`, `χ'` with

    ∑_l χ(l) ∏_p μ(l p ; l'(2p), l'(2p+1)) = χ'(l')   for all l'.

So the interface to the clock is one equation, **after regrouping**: `C_k = groupCode g_k (markWave n_k R_k)`, where `C_k` is
`idle-comparison` on `n R` cells `B = Y^{b₀}` and `g_k` is the regrouped `group-copies`. **Its owner is `lattice-vector-tower`.** The
exact statement, checked in `RefinementClock.lean`:

```lean
theorem idleComparison_comp_blockPowerIso {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) {n R d b₀ : ℕ} [NeZero n] (hR : 0 < R)
    (b : CftAnyons.UnitChart.Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y b₀)) (w : ZMod n → Fin d) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    (idleComparison (tensorPow Y b₀) hR b (spinWordBasis n d w) :
        𝟙_ C ⟶ tensorPow (tensorPow Y b₀) (n * R)) ≫
        (blockPowerIso Y b₀ (n * R)).hom ≫ eqToHom (by rw [Nat.mul_assoc]) =
      groupCode (fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom) (markWave n R)
        (spinWordBasis n d w)
```

`RefinementClock.lean` proves it from `groupCode_markWave` and from the equation of `neutral-ring-idle.groups`, both open. It also uses
`neutral-ring-schedule.flatten` and `group-words`. The pairing `exactPairingUnit` is that of `Puncture.unit`. That `g_k` are unit copies
follows from the first half of `groups` and `reassociate`. No other hypothesis on the clock enters.

## 7. The example

`stageStep_example` satisfies every hypothesis of `stageStep`, and those of `refinementStep` on the mask, in every unitary fusion
category: site `1 ⊕ 1`, three parents, `d = 1`, `d' = 2`, `R = R' = 1`, `t = 1`, `s = 2`, depth `1`, width `2`. The circuit writes `01` on every
pair and exchanges the children `5` and `0` across the seam. The collar clause is not empty: at `k = 1`, `2·(2 + 2) < 12`. The file
also contains a gate longer than its ring (`exGateOversized`). The construction is the reviewer's (`ReviewRefinementCollar.lean`).

The intertwining was also computed numerically, by the author and independently by the reviewer, with errors below `10⁻¹³`.

## 8. Differences from the source

- `t ≤ 2s` instead of `t < 2s`; `R ∣ 2R'` instead of `R ∣ R'`; `depth` and `width` are parameters; `d'` may be `0`.
- Gates of size `0` and gates longer than the ring are treated. The source does not mention them.
- Families run over all punctures with a standard dual, as in the bank modules, not over representatives.
- Lifts are the identity on **all** marks and the gate layers hold for every `χ`. The source needs only the wave.
- `exists_blockGate` holds for every `T`, since `neutral-ring-spin-action` needs it for spin matrices that are not unitary.

## 9. Open

- The eleven statements marked `sorry`, with the sketches above. No missing idea is known.
- `neutral-ring-idle` is open and `idle-comparison`, `group-copies` are not in Lean, so §6 is conditional on them.
- Rulings: the nine entries of §2 and the split of §4.
- The tower, the choice of `n_k, t_k, R_k, d_k` and the Hilbert limit belong to other modules.

## 10. Definitions and outputs

Copied by script from the draft, which elaborates. Each block is a definition, or the text of a `type` field with all binders.
The namespace is `CategoryTheory.Center`. Open: `CategoryTheory`, `MonoidalCategory`, `ExactPairing`, `CftAnyons`,
`ContinuousLinearMap`, and the scopes `BigOperators`, `DaggerCategory`, `InnerProductSpace`.

### Definitions

`neutral-ring`

```lean
abbrev NeutralRing (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : Type v :=
  RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y M
```

`ring-postcomposition`

```lean
def ringPostcomp {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (a' : C) [ExactPairing z.1 a'] {Y : C} {N M : ℕ}
    (F : tensorPow Y N ⟶ tensorPow Y M) : RingSpace z a' Y N →L[ℂ] RingSpace z a' Y M :=
  LinearMap.toContinuousLinearMap (E := RingSpace z a' Y N) (F' := RingSpace z a' Y M)
    (Linear.rightComp ℂ z.1 F)
```

`stage-algebra`

```lean
@[irreducible] def StageAlgebra (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : Type _ := naturalFamilyAlgebra C Y M
```

Instance of `stage-algebra`

```lean
unseal StageAlgebra in
instance instCStarAlgebraStageAlgebra {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : CStarAlgebra (StageAlgebra C Y M) :=
  inferInstanceAs (CStarAlgebra (naturalFamilyAlgebra C Y M))
```

`stage-algebra-equivalence`

```lean
unseal StageAlgebra in
@[irreducible] def stageEquiv {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : StageAlgebra C Y M ≃⋆ₐ[ℂ] naturalFamilyAlgebra C Y M :=
  StarAlgEquiv.refl ℂ _
```

`stage-projection`

```lean
@[irreducible] def stageProjection {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : StageAlgebra C Y M →⋆ₐ[ℂ] (NeutralRing C Y M →L[ℂ] NeutralRing C Y M) :=
  (neutralProjection Y M).comp (StarAlgHom.ofClass (stageEquiv Y M))
```

`stage-arc-subalgebra`

```lean
def stageArc {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ} [NeZero M]
    (h : m + n = M) (j : ZMod M) : StarSubalgebra ℂ (StageAlgebra C Y M) :=
  (arcSubalgebra Y Y' h j).comap (StarAlgHom.ofClass (stageEquiv Y M))
```

`group-mark-wave`

```lean
def _root_.CftAnyons.markWave (n R : ℕ) [NeZero n] (l : ZMod n → Option (Fin R)) : ℂ :=
  if (Finset.univ.filter fun p ↦ (l p).isSome).card = 1 then
    (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) else 0
```

`group-code-map`

```lean
def groupCode {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {t n d : ℕ} [NeZero n] {Λ : Type*} [Fintype Λ]
    (g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)) (χ : (ZMod n → Λ) → ℂ) :
    SpinWords n d →L[ℂ] NeutralRing C Y (n * t) :=
  LinearMap.toContinuousLinearMap (F' := NeutralRing C Y (n * t))
    ((EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr ℂ fun w ↦
      (∑ l : ZMod n → Λ, χ l • (unitWord g n (fun i ↦
        (w (ZMod.finEquiv n i), l (ZMod.finEquiv n i))) ≫ (blockPowerIso Y t n).hom :
          𝟙_ C ⟶ tensorPow Y (n * t)) : NeutralRing C Y (n * t)))
```

`arc-unitary-layers`

```lean
def ArcUnitaryLayers {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (m s : ℕ) {M : ℕ} [NeZero m]
    [NeZero M] (depth width : ℕ)
    (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y M))) : Prop :=
  layers.length ≤ depth ∧
  (∀ E ∈ layers, E.Pairwise (fun g g' ↦
    Disjoint (cyclicArc m g.2.1 g.1) (cyclicArc m g'.2.1 g'.1))) ∧
  ∀ E ∈ layers, ∀ g ∈ E, g.2.1 ≤ width ∧ g.2.2 ∈ unitary (naturalFamilyAlgebra C Y M) ∧
    ∃ h : s * g.2.1 + (M - s * g.2.1) = M,
      g.2.2 ∈ arcSubalgebra Y Y' h ((s * g.1.val : ℕ) : ZMod M)
```

### `insertion-isometry`

`CategoryTheory.Center.detailInsertion_comp_dagger`, proved. Insertion of an isometric vacancy is an isometry.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (i : 𝟙_ C ⟶ Y) (hi : i ≫ i† = 𝟙 _) (u : List Bool) {M N : ℕ}
    (hM : u.length = M) (hN : u.count true = N) :
    detailInsertion Y i u hM hN ≫ (detailInsertion Y i u hM hN)† = 𝟙 _
```

`CategoryTheory.Center.ringPostcomp_isometry`, proved. Postcomposition with an isometry is an isometry of ring spaces.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (a' : C) [ExactPairing z.1 a'] {Y : C} {N M : ℕ}
    {F : tensorPow Y N ⟶ tensorPow Y M} (hF : F ≫ F† = 𝟙 _) :
    (ringPostcomp z a' F).adjoint ∘L ringPostcomp z a' F = 1
```

### `stage-algebra`

`CategoryTheory.Center.stageProjection_apply`, proved. The projection of the stage algebra is the neutral projection.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) (a : StageAlgebra C Y M) :
    stageProjection Y M a = neutralProjection Y M (stageEquiv Y M a)
```

`CategoryTheory.Center.norm_stageEquiv`, proved. The norm crosses over.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) (a : StageAlgebra C Y M) : ‖stageEquiv Y M a‖ = ‖a‖
```

`CategoryTheory.Center.stageProjection_surjective`, proved. Every operator of the neutral ring is the projection of a stage element.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : Function.Surjective (stageProjection Y M)
```

`CategoryTheory.Center.mem_stageArc`, proved. Membership in an arc crosses over.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ} [NeZero M]
    {h : m + n = M} {j : ZMod M} {a : StageAlgebra C Y M} :
    a ∈ stageArc Y Y' h j ↔ stageEquiv Y M a ∈ arcSubalgebra Y Y' h j
```

`CategoryTheory.Center.stageArc_mono`, proved. Isotony.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n m' n' M : ℕ} [NeZero M]
    (h : m + n = M) (h' : m' + n' = M) (i j : ZMod M) (hm : m' < M)
    (hij : cyclicArc M m i ⊆ cyclicArc M m' j) : stageArc Y Y' h i ≤ stageArc Y Y' h' j
```

`CategoryTheory.Center.stageArc_commute`, proved. Locality.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n m' n' M : ℕ}
    [NeZero M] (h : m + n = M) (h' : m' + n' = M) (i j : ZMod M)
    (hij : Disjoint (cyclicArc M m i) (cyclicArc M m' j)) (a b : StageAlgebra C Y M)
    (ha : a ∈ stageArc Y Y' h i) (hb : b ∈ stageArc Y Y' h' j) : Commute a b
```

`CategoryTheory.Center.exists_stageHom`, proved. Every homomorphism of the algebras of natural families is one of the stage algebras.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {N M : ℕ} (α : naturalFamilyAlgebra C Y N →⋆ₐ[ℂ] naturalFamilyAlgebra C Y M) :
    ∃ β : StageAlgebra C Y N →⋆ₐ[ℂ] StageAlgebra C Y M,
      (∀ a, stageEquiv Y M (β a) = α (stageEquiv Y N a)) ∧
      (Function.Injective α → Function.Injective β)
```

### `mark-wave`

`CftAnyons.exists_markSplit`, open. The mark isometry of a parent: it is orthonormal and carries the uniform wave to the uniform wave. The matrix sends no mark to no marks and the mark `r` to `q^(-1/2)` times the sum of the marks `x` of the concatenated children with `x / q = r`, `q = 2R'/R`.

```lean
{n m R R' : ℕ} [NeZero n] [NeZero m]
    (hm : m = 2 * n) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R') :
    ∃ μ : Option (Fin R) → Option (Fin R') × Option (Fin R') → ℂ,
      (∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0) ∧
      ∀ l' : ZMod m → Option (Fin R'), ∑ l : ZMod n → Option (Fin R), markWave n R l *
        ∏ p, μ (l p) (l' (2 * (p.val : ZMod m)), l' (2 * (p.val : ZMod m) + 1)) = markWave m R' l'
```

`CftAnyons.markWave_norm`, open. The wave is a unit vector.

```lean
{n R : ℕ} [NeZero n] (hR : 0 < R) :
    ∑ l : ZMod n → Option (Fin R), ‖markWave n R l‖ ^ 2 = 1
```

### `group-words`

`CategoryTheory.unitWord_id_comp`, proved. Words of a family are words of morphisms.

```lean
{C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X : C} {ι : Type*} (b : ι → (𝟙_ C ⟶ X)) (M : ℕ) (w : Fin M → ι) :
    unitWord id M (fun i ↦ b (w i)) = unitWord b M w
```

`CategoryTheory.unitWord_append_blockPowerIso`, proved. The regrouped word of a concatenation is the product of the regrouped words.

```lean
{C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Y : C} {t k n K : ℕ} (e : k + n = K) (e' : k * t + n * t = K * t)
    (u : Fin k → (𝟙_ C ⟶ tensorPow Y t)) (r : Fin n → (𝟙_ C ⟶ tensorPow Y t)) :
    (λ_ (𝟙_ C)).inv ≫ ((unitWord id k u ≫ (blockPowerIso Y t k).hom) ⊗ₘ
        (unitWord id n r ≫ (blockPowerIso Y t n).hom)) ≫ (tensorPowIso Y e').hom =
      unitWord id K (Fin.append u r ∘ Fin.cast e.symm) ≫ (blockPowerIso Y t K).hom
```

`CategoryTheory.unitWord_unitWord_blockPowerIso`, proved. Regrouping in two steps agrees with regrouping in one step.

```lean
{C : Type u} [Category.{v} C] [MonoidalCategory C]
    (Y : C) (s a n : ℕ) (h : Fin n → Fin a → (𝟙_ C ⟶ tensorPow Y s)) :
    unitWord id n (fun p ↦ unitWord id a (h p) ≫ (blockPowerIso Y s a).hom) ≫
        (blockPowerIso Y (a * s) n).hom =
      (unitWord id (n * a) (fun i ↦ h i.divNat i.modNat) ≫ (blockPowerIso Y s (n * a)).hom) ≫
        eqToHom (by rw [Nat.mul_assoc])
```

`CategoryTheory.Center.unitWord_blockPowerIso_detailInsertion`, open. Insertion at the repeated mask acts group by group.

```lean
{C : Type u} [Category.{v} C] [MonoidalCategory C]
    (Y : C) (i : 𝟙_ C ⟶ Y) {t c n N M : ℕ} (u : List Bool) (hc : u.length = c)
    (ht : u.count true = t) (hM : (List.replicate n u).flatten.length = M)
    (hN : (List.replicate n u).flatten.count true = N) (eN : n * t = N) (eM : n * c = M)
    (h : Fin n → (𝟙_ C ⟶ tensorPow Y t)) :
    (unitWord id n h ≫ (blockPowerIso Y t n).hom) ≫ eqToHom (by rw [eN]) ≫
        detailInsertion Y i (List.replicate n u).flatten hM hN =
      (unitWord id n (fun p ↦ h p ≫ detailInsertion Y i u hc ht) ≫ (blockPowerIso Y c n).hom) ≫
        eqToHom (by rw [eM])
```

### `pair-unitary`

`CategoryTheory.Center.exists_pairUnitary`, open. The unitary of a child pair: it carries the old group copies with the vacancies inserted to the prescribed combinations of pairs of child copies.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {i : 𝟙_ C ⟶ Y} (hi : i ≫ i† = 𝟙 _) {t s d d' : ℕ}
    {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ'] [DecidableEq Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Λ' → (𝟙_ C ⟶ tensorPow Y s)} (hg' : IsUnitCopies g')
    (P : Fin d → Fin d' × Fin d' → ℂ)
    (hP : ∀ a a', ∑ x, starRingEnd ℂ (P a x) * P a' x = if a = a' then 1 else 0)
    (μ : Λ → Λ' × Λ' → ℂ)
    (hμ : ∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0)
    (u : List Bool) (hu : u.length = 2 * s) (ht : u.count true = t) :
    ∃ U : tensorPow Y (2 * s) ⟶ tensorPow Y (2 * s), U ≫ U† = 𝟙 _ ∧ U† ≫ U = 𝟙 _ ∧
      ∀ a r, g (a, r) ≫ detailInsertion Y i u hu ht ≫ U =
        ∑ x : Fin d' × Fin d', ∑ y : Λ' × Λ', (P a x * μ r y) •
          (unitWord g' 2 ![(x.1, y.1), (x.2, y.2)] ≫ (blockPowerIso Y s 2).hom)
```

### `block-gate`

`CategoryTheory.Center.exists_blockGate`, open. Every `T` on `a` groups gives a natural family in the subalgebra of the run of `a` groups from `j`, also through the seam. On words it acts by the matrix of `T`. It is unitary if `T` is.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*} [Fintype ι]
    {s a b m M : ℕ} [NeZero M] (h : a + b = m) (hM : m * s = M) (h' : a * s + b * s = M) (j : ℤ)
    (v : ι → (𝟙_ C ⟶ tensorPow Y s))
    (T : tensorPow (tensorPow Y s) a ⟶ tensorPow (tensorPow Y s) a)
    (τ : (Fin a → ι) → (Fin a → ι) → ℂ)
    (hτ : ∀ u, unitWord v a u ≫ T = ∑ u', τ u u' • unitWord v a u') :
    ∃ W ∈ arcSubalgebra Y Y' h' ((j * s : ℤ) : ZMod M),
      (T ≫ T† = 𝟙 _ → T† ≫ T = 𝟙 _ → W ∈ unitary (naturalFamilyAlgebra C Y M)) ∧
      ∀ (u : Fin a → ι) (r : Fin b → ι),
        neutralProjection Y M W ((unitWord v m (Fin.append u r ∘ Fin.cast h.symm ∘
            ⇑(finRotate m ^ (-j))) ≫ (blockPowerIso Y s m).hom) ≫ eqToHom (by rw [hM])) =
          (∑ u', τ u u' • ((unitWord v m (Fin.append u' r ∘ Fin.cast h.symm ∘
            ⇑(finRotate m ^ (-j))) ≫ (blockPowerIso Y s m).hom) ≫ eqToHom (by rw [hM])) :
              𝟙_ C ⟶ tensorPow Y M)
```

`CategoryTheory.Center.exists_singleGate`, open. An operator on one group acts on arbitrary words by composition at that group.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {s c m M : ℕ} [NeZero M]
    (hM : m * s = M) (h' : s + c = M) (U : tensorPow Y s ⟶ tensorPow Y s) (p : Fin m) :
    ∃ W ∈ arcSubalgebra Y Y' h' ((p.val * s : ℕ) : ZMod M),
      (U ≫ U† = 𝟙 _ → U† ≫ U = 𝟙 _ → W ∈ unitary (naturalFamilyAlgebra C Y M)) ∧
      ∀ h : Fin m → (𝟙_ C ⟶ tensorPow Y s),
        neutralProjection Y M W
            ((unitWord id m h ≫ (blockPowerIso Y s m).hom) ≫ eqToHom (by rw [hM])) =
          ((unitWord id m (Function.update h p (h p ≫ U)) ≫ (blockPowerIso Y s m).hom) ≫
            eqToHom (by rw [hM]) : 𝟙_ C ⟶ tensorPow Y M)
```

### `group-code`

`CategoryTheory.Center.groupCode_apply`, proved. The group code map on the basis.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {t n d : ℕ} [NeZero n] {Λ : Type*} [Fintype Λ]
    (g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)) (χ : (ZMod n → Λ) → ℂ) (w : ZMod n → Fin d) :
    groupCode g χ (spinWordBasis n d w) = (∑ l : ZMod n → Λ, χ l • (unitWord g n (fun i ↦
      (w (ZMod.finEquiv n i), l (ZMod.finEquiv n i))) ≫ (blockPowerIso Y t n).hom) :
        𝟙_ C ⟶ tensorPow Y (n * t))
```

`CategoryTheory.Center.groupCode_isometry`, open. The group code map of unit copies and a unit vector is an isometry.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {t n d : ℕ} [NeZero n] {Λ : Type*} [Fintype Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g)
    {χ : (ZMod n → Λ) → ℂ} (hχ : ∑ l, ‖χ l‖ ^ 2 = 1) :
    (groupCode g χ).adjoint ∘L groupCode g χ = 1
```

`CategoryTheory.Center.groupCode_markWave`, open. With the uniform wave the sum over configurations is the sum over the marked group and its mark.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {t n R d : ℕ} [NeZero n] (g : Fin d × Option (Fin R) → (𝟙_ C ⟶ tensorPow Y t))
    (w : ZMod n → Fin d) :
    groupCode g (markWave n R) (spinWordBasis n d w) =
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ a : Fin n, ∑ i : Fin R,
        (unitWord g n (fun l ↦ (w (ZMod.finEquiv n l), if l = a then some i else none)) ≫
          (blockPowerIso Y t n).hom) : 𝟙_ C ⟶ tensorPow Y (n * t))
```

### `group-gate-lift`

`CategoryTheory.Center.exists_gateLift`, open. The lift of one gate: the identity on all marks, also through the seam and for oversized gates.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m s d : ℕ} [NeZero m] [NeZero (m * s)]
    {Λ : Type*} [Fintype Λ] {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y s)} (hg : IsUnitCopies g)
    {width : ℕ} (G : BinGate (spinWordBasis m d) width) :
    ∃ W : naturalFamilyAlgebra C Y (m * s), W ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
      (∃ h : s * min G.size m + (m * s - s * min G.size m) = m * s,
        W ∈ arcSubalgebra Y Y' h ((s * G.start.val : ℕ) : ZMod (m * s))) ∧
      ∀ χ : (ZMod m → Λ) → ℂ,
        neutralProjection Y (m * s) W ∘L groupCode g χ = groupCode g χ ∘L G.op
```

`CategoryTheory.Center.exists_layerLift`, open. The lift of all layers.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m s d : ℕ} [NeZero m] [NeZero (m * s)]
    {Λ : Type*} [Fintype Λ] {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y s)} (hg : IsUnitCopies g)
    {depth width : ℕ} (Ls : List (List (BinGate (spinWordBasis m d) width)))
    (hdepth : Ls.length ≤ depth)
    (hdisj : ∀ L ∈ Ls, L.Pairwise fun G G' ↦
      Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)) :
    ∃ layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y (m * s))),
      ArcUnitaryLayers Y Y' m s depth width layers ∧
      ∀ χ : (ZMod m → Λ) → ℂ,
        neutralProjection Y (m * s)
            (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod ∘L groupCode g χ =
          groupCode g χ ∘L (Ls.map fun L ↦ (L.map BinGate.op).prod).reverse.prod
```

### `group-pair-step`

`CategoryTheory.Center.exists_pairLift`, open. The pair families of all parents on the ring.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {i : 𝟙_ C ⟶ Y} (hi : i ≫ i† = 𝟙 _)
    {n m t s d d' depth width : ℕ} [NeZero n] [NeZero m] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s)
    {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ'] [DecidableEq Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Λ' → (𝟙_ C ⟶ tensorPow Y s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    (μ : Λ → Λ' × Λ' → ℂ)
    (hμ : ∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0)
    (χ : (ZMod n → Λ) → ℂ) (χ' : (ZMod m → Λ') → ℂ)
    (hχ : ∀ l', ∑ l, χ l * ∏ p, μ (l p)
      (l' (2 * (p.val : ZMod m)), l' (2 * (p.val : ZMod m) + 1)) = χ' l')
    (w : List Bool)
    (hw : w = (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t) :
    ∃ (hpairs : 2 * s + (m * s - 2 * s) = m * s)
      (pairs : List (ℕ × naturalFamilyAlgebra C Y (m * s))),
      (∀ p ∈ pairs, p.2 ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
        p.2 ∈ arcSubalgebra Y Y' hpairs ((2 * s * p.1 : ℕ) : ZMod (m * s))) ∧
      neutralProjection Y (m * s) (pairs.map (fun p ↦ p.2)).prod ∘L
          ringPostcomp _ _ (detailInsertion Y i w hM hN) ∘L groupCode g χ =
        groupCode g' χ' ∘L L.pairOp
```

### `refinement-step`

`CategoryTheory.Center.refinementStep`, proved from the open outputs above. L41 (3) for one stage step: the lifted circuit `G`, the isometry `V = G₁ ∘ v` of the neutral rings, its intertwining with the group codes, and the bank conjugated by `G`.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {n m t s R R' d d' depth width K : ℕ} [NeZero n] [NeZero m] [NeZero (n * t)] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R')
    {g : Fin d × Option (Fin R) → (𝟙_ C ⟶ tensorPow D.obj.1 t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Option (Fin R') → (𝟙_ C ⟶ tensorPow D.obj.1 s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    (w : List Bool)
    (hw : w = (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t) (hK : w.count false = K) :
    letI := tensorPowPairing D D' K
    letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
    ∃ (hpairs : 2 * s + (m * s - 2 * s) = m * s)
      (pairs : List (ℕ × naturalFamilyAlgebra C D.obj.1 (m * s)))
      (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C D.obj.1 (m * s))))
      (G : naturalFamilyAlgebra C D.obj.1 (m * s))
      (V : NeutralRing C D.obj.1 (n * t) →ₗᵢ[ℂ] NeutralRing C D.obj.1 (m * s)),
      (∀ p ∈ pairs, p.2 ∈ unitary (naturalFamilyAlgebra C D.obj.1 (m * s)) ∧
        p.2 ∈ arcSubalgebra D.obj.1 D'.obj.1 hpairs ((2 * s * p.1 : ℕ) : ZMod (m * s))) ∧
      ArcUnitaryLayers D.obj.1 D'.obj.1 m s depth width layers ∧
      G = (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
        (pairs.map (fun p ↦ p.2)).prod ∧
      G ∈ unitary (naturalFamilyAlgebra C D.obj.1 (m * s)) ∧
      V.toContinuousLinearMap = neutralProjection D.obj.1 (m * s) G ∘L
        ringPostcomp _ _ (detailInsertion D.obj.1 i.f w hM hN) ∧
      V.toContinuousLinearMap ∘L groupCode g (markWave n R) = groupCode g' (markWave m R') ∘L L.op ∧
      ∀ ι : naturalFamilyAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 (m * s),
        (∀ (T : naturalFamilyAlgebra C D.obj.1 (n * t)) (p : Puncture C)
          (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
          (f : RingSpace p.obj.obj p.dual D.obj.1 (m * s)),
          bankTransportAt D D' w hM hN hK 0 p.obj.obj
              (block (ι T : PunctureSum C D.obj.1 (m * s) →L[ℂ] _) p p f) =
            block (T : PunctureSum C D.obj.1 (n * t) →L[ℂ] _)
              (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
              (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
              (bankTransportAt D D' w hM hN hK 0 p.obj.obj f)) →
        ∃ α : naturalFamilyAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 (m * s),
          (∀ T, α T = G * ι T * star G) ∧ Function.Injective α ∧
          ∀ T, neutralProjection D.obj.1 (m * s) (α T) ∘L V.toContinuousLinearMap =
            V.toContinuousLinearMap ∘L neutralProjection D.obj.1 (n * t) T
```

`CategoryTheory.Center.stageStep`, proved from the open outputs above. One step of the lattice tower, in the form used by `StageTower` and `StageTower.Observables`: the isometry of the neutral rings, the injective map of the stage algebras, the intertwining with the group codes and the collar of an arc.

```lean
{C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {n m t s R R' d d' depth width : ℕ} [NeZero n] [NeZero m] [NeZero (n * t)] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R')
    {g : Fin d × Option (Fin R) → (𝟙_ C ⟶ tensorPow D.obj.1 t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Option (Fin R') → (𝟙_ C ⟶ tensorPow D.obj.1 s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width) :
    ∃ (V : NeutralRing C D.obj.1 (n * t) →ₗᵢ[ℂ] NeutralRing C D.obj.1 (m * s))
      (α : StageAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] StageAlgebra C D.obj.1 (m * s)),
      Function.Injective α ∧
      (∀ a, stageProjection D.obj.1 (m * s) (α a) ∘L V.toContinuousLinearMap =
        V.toContinuousLinearMap ∘L stageProjection D.obj.1 (n * t) a) ∧
      V.toContinuousLinearMap ∘L groupCode g (markWave n R) = groupCode g' (markWave m R') ∘L L.op ∧
      ∀ (k : ℕ) (j : ℤ), 0 < k →
        ∀ (hL : s * (2 * k + 2 * (depth * (width - 1))) < m * s)
          (hold : t * k + (n * t - t * k) = n * t),
        ∀ a ∈ stageArc D.obj.1 D'.obj.1 hold (((t : ℤ) * j : ℤ) : ZMod (n * t)),
          α a ∈ stageArc D.obj.1 D'.obj.1 (Nat.add_sub_of_le hL.le)
            (((s : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) : ZMod (m * s))
```
