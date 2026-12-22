/- Shared definitions for step 4 (`cyclic-vector-code-exists`), stage 1. Explained in `definitions.md`.
Not library code. No `sorry`. Parts marked LOCAL COPY repeat notions of the `refinement-gates` draft,
on which there is no ruling yet. -/
import CftAnyons.Defs.PastedRepresentation
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.BinWords
import CftAnyons.ForMathlib.InnerProductFamily
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle

namespace CftAnyons
open Set Function
open scoped HilbertTensor InnerProductSpace
open HilbertTensorPow

/-! ## (a) Letters, words and fibres -/

/-- One bin: for each label absent, or an offset in the bin and a basis letter.
`db: cut-letter` -/
abbrev CutLetter (ι : Type*) (g : ℕ) (I : Type*) := ι → Option (Fin g × I)

example (N g : ℕ) (I : Type) [Countable I] : Countable (CutLetter (Fin N) g I) := inferInstance

/-- The word with the label `l` at the place `x l` (a bin and an offset) and the letter `e l`.
`db: placed-word` -/
def placedWord {ι I : Type*} {n g : ℕ} (x : ι → ZMod n × Fin g) (e : ι → I) :
    ZMod n → CutLetter ι g I :=
  fun j l ↦ if (x l).1 = j then some ((x l).2, e l) else none

/-- Place and letters can be read off the word. -/
theorem placedWord_injective {ι I : Type*} {n g : ℕ} :
    Injective fun p : (ι → ZMod n × Fin g) × (ι → I) ↦ placedWord p.1 p.2 := by
  rintro ⟨x, e⟩ ⟨y, f⟩ h
  have key (l : ι) : x l = y l ∧ e l = f l := by
    have := congrFun (congrFun h (x l).1) l
    simp only [placedWord, ite_true] at this
    split_ifs at this with h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨Prod.ext h₁.symm this.1, this.2⟩
  exact Prod.ext (funext fun l ↦ (key l).1) (funext fun l ↦ (key l).2)

/-- Moving all places by one bin shifts the word, as in `IsBinShift`. -/
theorem placedWord_shift {ι I : Type*} {n g : ℕ} (x : ι → ZMod n × Fin g) (e : ι → I) :
    placedWord (fun l ↦ ((x l).1 + 1, (x l).2)) e = fun j ↦ placedWord x e (j - 1) := by
  funext j l
  simp only [placedWord, eq_sub_iff_add_eq]

/-- The point of the circle at a place: offset `o` of bin `j` on a ring of `n` bins with `g` places
each. `db: grid-point` -/
noncomputable def gridPoint {n g : ℕ} [NeZero n] (p : ZMod n × Fin g) : UnitAddCircle :=
  ZMod.toAddCircle p.1 + ((p.2.val / (n * g) : ℝ) : UnitAddCircle)

theorem gridPoint_shift {n g : ℕ} [NeZero n] (p : ZMod n × Fin g) :
    gridPoint (p.1 + 1, p.2) = gridPoint p + ((1 / n : ℝ) : UnitAddCircle) := by
  have h : ZMod.toAddCircle (1 : ZMod n) = ((1 / n : ℝ) : UnitAddCircle) := by
    simpa using ZMod.toAddCircle_natCast (N := n) 1
  simp only [gridPoint, map_add, h]
  abel

section fibre
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {I : Type*} {N n g : ℕ}

omit [CompleteSpace H] in
theorem exists_wordFibre (b : HilbertBasis I ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g I) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    ∃ f : HilbertTensorPow H N →ₗᵢ[ℂ] 𝒟, ∀ e : Fin N → I, f (ptmul (b ∘ e)) = B (placedWord x e) := by
  classical
  obtain ⟨f, hf⟩ := exists_linearIsometry_of_inner_eq (b.tensorPow N) (fun e ↦ B (placedWord x e))
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (b.tensorPow N).dense_span) fun e e' ↦ by
      rw [orthonormal_iff_ite.1 B.orthonormal, orthonormal_iff_ite.1 (b.tensorPow N).orthonormal]
      congr 1
      exact propext ⟨fun h ↦ congrArg Prod.snd (placedWord_injective (a₁ := (x, e)) (a₂ := (x, e')) h),
        fun h ↦ h ▸ rfl⟩
  exact ⟨f, fun e ↦ by rw [← hf e, HilbertBasis.tensorPow_apply]⟩

/-- The isometry that writes the basis letter of slot `l` at the place of label `l`.
`db: word-fibre` -/
noncomputable def wordFibre (b : HilbertBasis I ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g I) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    HilbertTensorPow H N →ₗᵢ[ℂ] 𝒟 :=
  (exists_wordFibre b B x).choose

omit [CompleteSpace H] in
@[simp] theorem wordFibre_ptmul (b : HilbertBasis I ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g I) ℂ 𝒟) (x : Fin N → ZMod n × Fin g)
    (e : Fin N → I) : wordFibre b B x (ptmul (b ∘ e)) = B (placedWord x e) :=
  (exists_wordFibre b B x).choose_spec e

/-- A space with a word basis exists over every alphabet: square-summable functions of the words. -/
noncomputable example (β : Type) :
    HilbertBasis (ZMod n → β) ℂ (lp (fun _ : ZMod n → β ↦ ℂ) 2) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

end fibre

/-! ## (b) The law of the cuts -/

/-- LOCAL COPY (`evS` of `refinement-gates`). The new label `2 i` of the old label `i`. -/
def evenLabel {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩

/-- LOCAL COPY (`odS` of `refinement-gates`). The label `2 i + 1` of the new cut in cell `i`. -/
def oddLabel {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩

/-- The number of labels at stage `k`, starting from `m`. `db: cut-count` -/
def cutCount (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => 2 * cutCount m k

theorem cutCount_eq (m k : ℕ) : cutCount m k = 2 ^ k * m := by
  induction k with
  | zero => simp [cutCount]
  | succ k ih => rw [cutCount, ih, pow_succ]; ring

instance cutCount_neZero (m : ℕ) [hm : NeZero m] : ∀ k, NeZero (cutCount m k)
  | 0 => hm
  | k + 1 => ⟨mul_ne_zero two_ne_zero (cutCount_neZero m k).ne⟩

/-- The square root of the hat of width `ε` and integral one on the circle. `db: hat-amplitude` -/
noncomputable def hatAmplitude (ε : ℝ) (u : UnitAddCircle) : ℝ := √(max 0 (1 - ‖u‖ / ε) / ε)

/-- The amplitude of a configuration of the labels at stage `k`: cut `i` is near `x 0 + ξ i` at stage
`0`, and each new cut is near the middle of its cell. `db: cut-law` -/
noncomputable def cutLaw {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) (ε : ℕ → ℝ) :
    ∀ k, (Fin (cutCount m k) → UnitAddCircle) → ℝ
  | 0, x => ∏ i ∈ (Finset.univ : Finset (Fin m)).erase 0,
      hatAmplitude (ε 0) (x i - x (0 : Fin m) - (ξ i : UnitAddCircle))
  | k + 1, z => cutLaw ξ ε k (z ∘ evenLabel) * ∏ i : Fin (cutCount m k),
      hatAmplitude (ε (k + 1)) (z (oddLabel i) - z (evenLabel i) -
        ((‖z (evenLabel (i + 1)) - z (evenLabel i)‖ / 2 : ℝ) : UnitAddCircle))

section law
variable {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) (ε : ℕ → ℝ)

/-- The law is invariant under all rotations, not only those of a grid. -/
theorem cutLaw_add (u : UnitAddCircle) : ∀ k (x : Fin (cutCount m k) → UnitAddCircle),
    cutLaw ξ ε k (fun i ↦ x i + u) = cutLaw ξ ε k x
  | 0, x => by simp only [cutLaw, add_sub_add_right_eq_sub]
  | k + 1, z => by
    have h := cutLaw_add u k (z ∘ evenLabel)
    simp only [cutLaw, add_sub_add_right_eq_sub]
    exact congrArg (· * _) h

theorem continuous_hatAmplitude (ε : ℝ) : Continuous (hatAmplitude ε) := by
  unfold hatAmplitude; fun_prop

theorem continuous_cutLaw : ∀ k, Continuous (cutLaw ξ ε k)
  | 0 => by
    refine continuous_finsetProd _ fun i _ ↦ (continuous_hatAmplitude _).comp ?_
    exact ((continuous_apply i).sub (continuous_apply (0 : Fin m))).sub continuous_const
  | k + 1 => by
    refine ((continuous_cutLaw k).comp (by fun_prop)).mul (continuous_finsetProd _ fun i _ ↦
      (continuous_hatAmplitude _).comp ?_)
    have h (i j : Fin (cutCount m (k + 1))) :
        Continuous fun z : Fin (cutCount m (k + 1)) → UnitAddCircle ↦ z i - z j :=
      (continuous_apply i).sub (continuous_apply j)
    exact (h _ _).sub ((AddCircle.continuous_mk' (1 : ℝ)).comp ((h _ _).norm.div_const 2))

/-- A nonzero amplitude puts the argument within `ε`. -/
theorem norm_lt_of_hatAmplitude_ne_zero {ε : ℝ} (hε : 0 < ε) {u : UnitAddCircle}
    (h : hatAmplitude ε u ≠ 0) : ‖u‖ < ε := by
  by_contra hu
  refine h ?_
  have : 1 ≤ ‖u‖ / ε := (one_le_div hε).2 (not_lt.1 hu)
  rw [hatAmplitude, max_eq_left (by linarith), zero_div, Real.sqrt_zero]

end law

/-- The width of the jitter at stage `k`. `q` is the only parameter of a schedule: `1 / q` is at most
every gap of the reference cuts. `db: cut-schedule` -/
noncomputable def cutJitter (q k : ℕ) : ℝ := 1 / (64 * q * 4 ^ k)

/-- The common radius of all cuts at stage `k`. `db: cut-schedule` -/
noncomputable def cutRadius (q k : ℕ) : ℝ := 1 / (16 * q * 2 ^ k)

/-- The grids that carry the stages up to `k` are those with `64 q 4^k ∣ L`: they resolve every hat. -/
theorem cutJitter_mul_grid {q k L : ℕ} (hq : 0 < q) (hL : 64 * q * 4 ^ k ∣ L) {j : ℕ} (hj : j ≤ k) :
    ∃ s : ℕ, cutJitter q j * L = s := by
  obtain ⟨s, rfl⟩ := (mul_dvd_mul_left (64 * q) (pow_dvd_pow 4 hj)).trans hL
  refine ⟨s, ?_⟩
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [cutJitter]; push_cast; field_simp

/-! ## (c) Vacuum intertwiners -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `S` intertwines the vacuum representation, `a ↦ a` on `H`, with the family `π`.
`db: vacuum-intertwiner` -/
def CircleNet.IsVacuumIntertwiner (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (S : H →L[ℂ] K) : Prop :=
  ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a

/-- The family `π_I = id` has the vacuum intertwiners `z • 1`. -/
example (A : CircleNet H) (z : ℂ) :
    A.IsVacuumIntertwiner (fun _ a ↦ a) (z • (1 : H →L[ℂ] H)) := fun _ a _ ↦ by ext; simp

/-! ## (d) The moving vacuum -/

/-- LOCAL COPY (`transitionGate`). The gate `W' W*`. -/
noncomputable def transitionGate (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  Unitary.linearIsometryEquiv.symm (W.symm.trans W')

/-- A unital star homomorphism on unitaries. -/
noncomputable abbrev onUnitary {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (F →L[ℂ] F)) (u : unitary (E →L[ℂ] E)) : unitary (F →L[ℂ] F) :=
  ⟨φ u, Unitary.map_mem φ u.2⟩

omit [CompleteSpace H] in
theorem exists_fillSlots (ω : H) (hω : ‖ω‖ = 1) (n : ℕ) :
    ∃ F : HilbertTensorPow H n →ₗᵢ[ℂ] HilbertTensorPow H (2 * n),
      ∀ v, F (ptmul v) = ptmul (extend evenLabel v fun _ ↦ ω) := by
  refine exists_linearIsometry_of_inner_eq ptmul _ dense_span_ptmul fun v w ↦ ?_
  have he : Injective (evenLabel (n := n)) := fun i j h ↦ by
    simp only [evenLabel, Fin.mk.injEq] at h; omega
  rw [inner_ptmul, inner_ptmul]
  refine (Fintype.prod_of_injective evenLabel he _ _ (fun j hj ↦ ?_) fun i ↦ ?_).symm
  · rw [extend_apply' _ _ _ hj, extend_apply' _ _ _ hj, inner_self_eq_norm_sq_to_K, hω]
    simp
  · rw [he.extend_apply, he.extend_apply]

/-- LOCAL COPY (`F` in `exists_extendSlots`). The old slot `i` becomes `2 i`, and `ω` fills the odd
slots. -/
noncomputable def fillOdd (ω : H) (hω : ‖ω‖ = 1) (n : ℕ) :
    HilbertTensorPow H n →ₗᵢ[ℂ] HilbertTensorPow H (2 * n) := (exists_fillSlots ω hω n).choose

/-- LOCAL COPY (`insertGates`). The gate from `S i` to `V i` in the slots `2 i, 2 i + 1`, for all
cells. The pairs are disjoint. -/
noncomputable def insertGates {n : ℕ} (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
  ((List.finRange n).map fun i ↦ onUnitary (placePair (evenLabel i) (oddLabel i)
    fun h ↦ by simp only [evenLabel, oddLabel, Fin.mk.injEq] at h; omega)
      (transitionGate (S i) (V i))).prod

/-- The gate from `V i` to `V' i` in the slots `i - 1, i` for all cuts, first the even labels, then
the odd ones. Neighbouring gates need not commute. `db: cut-moves` -/
noncomputable def moveGates {n : ℕ} [NeZero n] (V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  (((List.finRange n).filter (fun i ↦ i.val % 2 = 1) ++
    (List.finRange n).filter (fun i ↦ i.val % 2 = 0)).map fun i ↦
      if h : i - 1 ≠ i then onUnitary (placePair (i - 1) i h) (transitionGate (V i) (V' i))
      else 1).prod

/-- The product `u 0 ⊗ … ⊗ u (n - 1)`. `db: tensor-place-all` -/
noncomputable def placeAll {n : ℕ} (u : Fin n → unitary (H →L[ℂ] H)) :
    unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  ((List.finRange n).map fun i ↦ onUnitary (place i) (u i)).prod

/-- The rotations as a function on the circle. `db: circle-rotation` -/
noncomputable def CircleNet.IsRotationCovariant.onCircle {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) :
    UnitAddCircle → unitary (H →L[ℂ] H) :=
  Periodic.lift (f := R) (c := 1) fun x ↦ by rw [hR.map_add, hR.map_one, mul_one]

@[simp] theorem CircleNet.IsRotationCovariant.onCircle_coe {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (x : ℝ) :
    hR.onCircle (x : UnitAddCircle) = R x := rfl

/-- What the vacuum family is built from: reference cuts with a vacuum isometry, transitions of the
radii `cutRadius q k`, and one absorbing family. `db: moving-vacuum-data` -/
structure MovingVacuumData (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) where
  rotation : A.IsRotationCovariant R
  /-- The number of reference cuts. -/
  m : ℕ
  [neZero : NeZero m]
  even : Even m
  /-- The reference cuts. -/
  ξ : Fin m → ℝ
  /-- The reference radii. -/
  r : Fin m → ℝ
  ξ_zero : ξ 0 = 0
  isCircleCuts : IsCircleCuts ξ r
  /-- The parameter of the schedule. -/
  q : ℕ
  q_pos : 0 < q
  le_gap : ∀ i, 1 / q ≤ nextCut ξ i - ξ i
  gap_lt : ∀ i, nextCut ξ i - ξ i < 1 / 16
  /-- With `gap_lt`: the neighbouring middles lie in the shoulders, also after the first moves. -/
  r_le : ∀ i, r i ≤ 1 / 32
  /-- The first moves stay inside the reference middles. -/
  jitter_add_radius_le : ∀ i, cutJitter q 0 + cutRadius q 0 ≤ r i
  /-- The reference transitions. -/
  V : Fin m → H ≃ₗᵢ[ℂ] H ⊗̂ H
  isTransition_V : ∀ i, A.IsTwoCopyTransition (ξ i) (r i) (isCircleCuts.pos i)
    (isCircleCuts.small i) (V i)
  /-- The vacuum isometry at the reference cuts. -/
  J : H →ₗᵢ[ℂ] HilbertTensorPow H m
  isVacuumIntertwiner_J : ∃ π, A.IsPasted ξ r V π ∧
    A.IsVacuumIntertwiner π J.toContinuousLinearMap
  /-- The transitions of stage `k`. -/
  W : ℕ → UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)
  isTransition_W : ∀ k (x : ℝ) (h₀ : 0 < cutRadius q k) (h₁ : cutRadius q k < 1 / 8),
    A.IsTwoCopyTransition x (cutRadius q k) h₀ h₁ (W k x)
  covariant_W : ∀ k x (u : ℝ) η, W k (x + u) ((R u : H →L[ℂ] H) η) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (W k x η)
  /-- The absorbing unitaries. -/
  S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)
  absorb : ∀ x : ℝ, ∀ a ∈ A.algebras (.ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith)
    (by linarith)), (S x).conjStarAlgEquiv a = HilbertTensor.map a 1
  covariant_S : ∀ x (u : ℝ) η, S (x + u) ((R u : H →L[ℂ] H) η) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x η)

attribute [instance] MovingVacuumData.neZero

namespace MovingVacuumData
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- A unitary as a linear isometry. -/
noncomputable abbrev iso (U : unitary (K →L[ℂ] K)) : K →ₗᵢ[ℂ] K :=
  (Unitary.linearIsometryEquiv U).toLinearIsometry

/-- The vacuum isometry `J_k(x)` at the configuration `x` of stage `k`. It is defined and an isometry
for every configuration. `db: moving-vacuum` -/
noncomputable def movingVacuum : ∀ k, (Fin (cutCount D.m k) → UnitAddCircle) →
    (H →ₗᵢ[ℂ] HilbertTensorPow H (cutCount D.m k))
  | 0, x => (iso (placeAll fun _ ↦ D.rotation.onCircle (x (0 : Fin D.m)))).comp
      ((iso (moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m)))).comp
        (D.J.comp (iso (D.rotation.onCircle (-x (0 : Fin D.m))))))
  | k + 1, z => (iso (insertGates (fun i ↦ D.S (z (oddLabel i)))
      fun i ↦ D.W (k + 1) (z (oddLabel i)))).comp
      ((fillOdd A.vacuum A.vacuum_norm _).comp
        ((iso (moveGates (fun i ↦ D.W k (z (evenLabel i))) fun i ↦ D.W (k + 1) (z (evenLabel i)))).comp
          (movingVacuum k (z ∘ evenLabel))))

end MovingVacuumData

/-! ## Examples and checks -/

section checks

private theorem sum_hat_aux (L s : ℕ) [NeZero L] (hs : 0 < s) (hsL : 2 * s ≤ L) {θ : ℝ}
    (h₀ : 0 ≤ θ) (h₁ : θ < 1) :
    ∑ j : ZMod L, max 0 (1 - ‖ZMod.toAddCircle j + ((θ / L : ℝ) : UnitAddCircle)‖ / (s / L)) = s := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsL' : 2 * (s : ℝ) ≤ L := by exact_mod_cast hsL
  let e : Fin (2 * s) → ZMod L := fun i ↦ ((i.val : ℤ) - s : ℤ)
  have he : Injective e := fun i j h ↦ by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 h
    have := i.2
    have := j.2
    obtain ⟨c, hc⟩ := h
    have hc0 : c = 0 := by
      have h₁ : (L : ℤ) * c < L * 1 := by omega
      have h₂ : (L : ℤ) * (-1) < L * c := by omega
      have hLz : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
      have := lt_of_mul_lt_mul_left h₁ hLz.le
      have := lt_of_mul_lt_mul_left h₂ hLz.le
      omega
    subst hc0
    exact Fin.ext (by omega)
  have hcoe (n : ℤ) : ZMod.toAddCircle (n : ZMod L) + ((θ / L : ℝ) : UnitAddCircle) =
      (((n + θ) / L : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add, add_div]
  rw [← Fintype.sum_of_injective e he (fun i ↦ 1 - |(i.val : ℝ) - s + θ| / s) _ (fun j hj ↦ ?_)
    fun i ↦ ?_]
  · rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ 1 - |(i : ℝ) - s + θ| / s), two_mul,
      Finset.sum_range_add, ← Finset.sum_add_distrib]
    trans ∑ _i ∈ Finset.range s, (1 : ℝ)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi : (i : ℝ) + 1 ≤ s := by exact_mod_cast Finset.mem_range.1 hi
      push_cast
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])]
      field_simp
      ring
    · simp
  · refine max_eq_left (sub_nonpos.2 ((one_le_div (by positivity)).2 (not_lt.1 fun hlt ↦ hj ?_)))
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    rw [hcoe, UnitAddCircle.norm_eq] at hlt
    set k := round ((n + θ) / L : ℝ)
    have hk : |(n - L * k : ℝ) + θ| < s := by
      have : ((n - L * k : ℝ) + θ) = ((n + θ) / L - k) * L := by field_simp; ring
      rw [this, abs_mul, abs_of_pos hL]
      exact (lt_div_iff₀ hL).1 hlt
    obtain ⟨h₂, h₃⟩ := abs_lt.1 hk
    have h₄ : -(s : ℤ) ≤ n - L * k := by
      have : (-(s : ℤ) - 1 : ℤ) < n - L * k := by
        have : (-(s : ℝ) - 1) < n - L * k := by linarith
        exact_mod_cast this
      omega
    have h₅ : n - L * k < s := by
      have : (n - L * k : ℝ) < s := by linarith
      exact_mod_cast this
    refine ⟨⟨(n - L * k + s).toNat, by omega⟩, ?_⟩
    simp only [e, Int.toNat_of_nonneg (by omega : 0 ≤ n - L * k + s)]
    push_cast
    simp
  · have hi : (i.val : ℝ) + 1 ≤ 2 * s := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have habs : |(i.val : ℝ) - s + θ| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [e, hcoe]
    push_cast
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2, abs_div, abs_of_pos hL,
      div_div_div_cancel_right₀ hL.ne', max_eq_right]
    · exact sub_nonneg.2 ((div_le_one hs').2 habs)
    · rw [abs_div, abs_of_pos hL, abs_one, div_le_div_iff₀ hL two_pos]
      linarith

/-- The hat is normalised on every grid that resolves it, at every offset, also if `1 / ε` is not an
integer. -/
theorem sum_hat (L s : ℕ) [NeZero L] (hs : 0 < s) (hsL : 2 * s ≤ L) (t : UnitAddCircle) :
    ∑ j : ZMod L, hatAmplitude (s / L) (ZMod.toAddCircle j + t) ^ 2 = L := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hx : (x : UnitAddCircle) = ZMod.toAddCircle ((⌊x * L⌋ : ℤ) : ZMod L) +
      ((Int.fract (x * L) / L : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add, ← add_div, Int.floor_add_fract,
      mul_div_cancel_right₀ _ hL.ne']
  have h := sum_hat_aux L s hs hsL (Int.fract_nonneg (x * L)) (Int.fract_lt_one (x * L))
  rw [← Equiv.sum_comp (Equiv.addRight ((⌊x * L⌋ : ℤ) : ZMod L))] at h
  simp only [hatAmplitude, Real.sq_sqrt (div_nonneg (le_max_left _ _) (div_nonneg hs'.le hL.le))]
  rw [← Finset.sum_div]
  change (∑ j : ZMod L, max 0 (1 - ‖ZMod.toAddCircle j + (x : UnitAddCircle)‖ / (s / L))) / _ = _
  simp only [Equiv.coe_addRight, map_add, add_assoc, ← hx] at h
  rw [h]
  field_simp

/-- At the reference cuts the law of stage `0` does not vanish. -/
theorem cutLaw_zero_ne {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) (h₀ : ξ 0 = 0) {ε : ℕ → ℝ}
    (hε : 0 < ε 0) : cutLaw ξ ε 0 (fun i ↦ (ξ i : UnitAddCircle)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
  have : hatAmplitude (ε 0) 0 ≠ 0 := by
    simp only [hatAmplitude, norm_zero, zero_div, sub_zero, zero_le_one, max_eq_right]
    positivity
  simpa [h₀] using this

private theorem scalar (a : ℂ →L[ℂ] ℂ) : a = algebraMap ℂ (ℂ →L[ℂ] ℂ) (a 1) := by
  ext
  simp [Algebra.algebraMap_eq_smul_one]

private theorem conj_mul_eq_map' (W : ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ) (a : ℂ →L[ℂ] ℂ) :
    W.conjStarAlgEquiv a = HilbertTensor.map a 1 := by
  rw [scalar a, AlgHomClass.commutes]
  refine HilbertTensor.ext_tmul fun x y ↦ ?_
  have : HilbertTensor.tmul (a 1 * x) y = a 1 • HilbertTensor.tmul x y := by
    rw [← smul_eq_mul, map_smul, smul_apply]
  simp [Algebra.algebraMap_eq_smul_one, this]

private theorem eighteen :
    IsCircleCuts (fun i : Fin 18 ↦ (i.val : ℝ) / 18) (fun _ ↦ 1 / 144) ∧
      ∀ i : Fin 18, nextCut (fun i : Fin 18 ↦ (i.val : ℝ) / 18) i - (i.val : ℝ) / 18 = 1 / 18 := by
  have h : ∀ i : Fin 18,
      nextCut (fun i : Fin 18 ↦ (i.val : ℝ) / 18) i - (i.val : ℝ) / 18 = 1 / 18 := by
    intro i
    fin_cases i <;> norm_num [nextCut, Fin.val_add]
  exact ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun i ↦ by linarith [h i]⟩, h⟩

/-- The trivial net has moving-vacuum data, with 18 equidistant reference cuts and `q = 18`. -/
noncomputable example : MovingVacuumData trivialCircleNet (fun _ ↦ 1) where
  rotation := trivialCircleNet_isRotationCovariant
  m := 18
  even := by decide
  ξ i := (i.val : ℝ) / 18
  r _ := 1 / 144
  ξ_zero := by simp
  isCircleCuts := eighteen.1
  q := 18
  q_pos := by norm_num
  le_gap i := by rw [eighteen.2 i]; norm_num
  gap_lt i := by rw [eighteen.2 i]; norm_num
  r_le _ := by norm_num
  jitter_add_radius_le _ := by norm_num [cutJitter, cutRadius]
  V _ := HilbertTensor.lid.symm
  isTransition_V _ := trivialCircleNet_isTwoCopyTransition _ _ _ _ _
  J := LinearIsometry.toSpanSingleton ℂ _ (v := ptmul fun _ ↦ (1 : ℂ)) (by simp)
  isVacuumIntertwiner_J := by
    refine ⟨fun _ ↦ place 0, ⟨((CircleNet.isLocallyNormalRep_id trivialCircleNet
      univ).starAlgHom_comp (place 0) (isNormalOn_place 0)).isLocallyNormalFamily,
      fun i _ _ a _ ↦ ?_, fun i h _ _ a _ ↦ ?_⟩, fun _ a _ ↦ ?_⟩
    · rw [scalar a, AlgHomClass.commutes, AlgHomClass.commutes]
    · rw [scalar a, AlgHomClass.commutes, AlgHomClass.commutes, AlgHomClass.commutes]
    · rw [scalar a]
      change place 0 (algebraMap ℂ (ℂ →L[ℂ] ℂ) (a 1)) ∘L _ = _
      rw [AlgHomClass.commutes]
      ext
      simp [Algebra.algebraMap_eq_smul_one]
  W _ _ := HilbertTensor.lid.symm
  isTransition_W _ _ _ _ := trivialCircleNet_isTwoCopyTransition _ _ _ _ _
  covariant_W _ _ _ _ := by simp
  S _ := HilbertTensor.lid.symm
  absorb _ a _ := conj_mul_eq_map' _ a
  covariant_S _ _ _ := by simp

/-! ### Covariance of the moving vacuum -/

theorem placeAll_ptmul {n : ℕ} (u : Fin n → unitary (H →L[ℂ] H)) (v : Fin n → H) :
    (placeAll u).val (ptmul v) = ptmul fun i ↦ (u i).val (v i) := by
  have key (l : List (Fin n)) (hl : l.Nodup) :
      ((l.map fun i ↦ onUnitary (place i) (u i)).prod).val (ptmul v) =
        ptmul fun i ↦ if i ∈ l then (u i).val (v i) else v i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, mul_apply_eq_comp, ih hl.2]
      change place i (u i).val _ = _
      rw [place_ptmul]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp [hl.1]
      · simp [hj]
  exact (key _ (List.nodup_finRange n)).trans (congrArg ptmul (funext fun i ↦ by simp))

/-- The tensor square of a unitary. -/
noncomputable def square (u : unitary (H →L[ℂ] H)) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  ⟨HilbertTensor.map u.val u.val, HilbertTensor.map_mem_unitary u.2 u.2⟩

theorem placeAll_conj_place {n : ℕ} (u : unitary (H →L[ℂ] H)) (i : Fin n) (a : H →L[ℂ] H) :
    (placeAll fun _ : Fin n ↦ u).val * place i (star u.val * a * u.val) =
      place i a * (placeAll fun _ : Fin n ↦ u).val := by
  refine ext_ptmul fun v ↦ ?_
  simp only [mul_apply_eq_comp, place_ptmul, placeAll_ptmul]
  congr 1
  ext j
  have h (z : H) : u.val (star u.val z) = z :=
    congrArg (fun T : H →L[ℂ] H ↦ T z) (Unitary.mul_star_self_of_mem u.2)
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]

theorem placeAll_mul_placePair {n : ℕ} (u : unitary (H →L[ℂ] H)) {i j : Fin n} (h : i ≠ j)
    (T : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) :
    (placeAll fun _ : Fin n ↦ u) * onUnitary (placePair i j h) T =
      onUnitary (placePair i j h) (square u * T * star (square u)) * placeAll fun _ : Fin n ↦ u := by
  set P := placeAll fun _ : Fin n ↦ u with hP
  let φ : (H ⊗̂ H →L[ℂ] H ⊗̂ H) →⋆ₐ[ℂ] (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    ((Unitary.conjStarAlgAut ℂ _ (star P)).toStarAlgHom.comp (placePair i j h)).comp
      (Unitary.conjStarAlgAut ℂ _ (square u)).toStarAlgHom
  have hP₁ : star P.val * P.val = 1 := Unitary.star_mul_self_of_mem P.2
  have hφ (S : H ⊗̂ H →L[ℂ] H ⊗̂ H) : φ S =
      star P.val * placePair i j h ((square u).val * S * star (square u).val) * P.val := by
    change (star P).val * _ * star (star P).val = _
    simp [Unitary.conjStarAlgAut_apply]
  have hu₁ : u.val * star u.val = 1 := Unitary.mul_star_self_of_mem u.2
  have hu₂ : star u.val * u.val = 1 := Unitary.star_mul_self_of_mem u.2
  have hpl (k : Fin n) (a : H →L[ℂ] H) :
      star P.val * place k (u.val * a * star u.val) * P.val = place k a := by
    rw [mul_assoc, ← placeAll_conj_place, ← mul_assoc, hP₁, one_mul]
    congr 1
    rw [mul_assoc, mul_assoc, hu₂, mul_one, ← mul_assoc, hu₂, one_mul]
  have key := eq_placePair i j h (φ := φ) fun a b ↦ by
    have hm : (square u).val * HilbertTensor.map a b * star (square u).val =
        HilbertTensor.map (u.val * a * star u.val) (u.val * b * star u.val) := by
      change HilbertTensor.map u.val u.val * _ * star (HilbertTensor.map u.val u.val) = _
      rw [HilbertTensor.star_map]
      exact HilbertTensor.ext_tmul fun x y ↦ by simp [mul_apply_eq_comp]
    have hP₂ : P.val * star P.val = 1 := Unitary.mul_star_self_of_mem P.2
    rw [hφ, hm, placePair_map]
    calc _ = (star P.val * place i (u.val * a * star u.val) * P.val) *
          (star P.val * place j (u.val * b * star u.val) * P.val) := by
            simp only [mul_assoc]; rw [← mul_assoc P.val, hP₂, one_mul]
      _ = _ := by rw [hpl, hpl]
  apply Subtype.ext
  have := hφ T.val
  rw [key] at this
  change P.val * placePair i j h T.val = placePair i j h _ * P.val
  rw [this, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem P.2, one_mul]
  rfl

/-- A gate between covariant families is covariant. -/
theorem square_conj_transitionGate (u : unitary (H →L[ℂ] H)) {W W' V V' : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ η, V (u.val η) = (square u).val (W η)) (h' : ∀ η, V' (u.val η) = (square u).val (W' η)) :
    square u * transitionGate W W' * star (square u) = transitionGate V V' := by
  rw [← eq_mul_inv_iff_mul_eq, ← Unitary.star_eq_inv, star_star]
  apply Subtype.ext
  ext z
  obtain ⟨η, rfl⟩ := W.surjective z
  change (square u).val (W' (W.symm (W η))) = V' (V.symm ((square u).val (W η)))
  rw [← h, V.symm_apply_apply, W.symm_apply_apply, h']

theorem placeAll_mul_prod {n : ℕ} (u : unitary (H →L[ℂ] H)) {ι : Type*} (l : List ι)
    (G G' : ι → unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n))
    (h : ∀ i, (placeAll fun _ : Fin n ↦ u) * G i = G' i * placeAll fun _ : Fin n ↦ u) :
    (placeAll fun _ : Fin n ↦ u) * (l.map G).prod = (l.map G').prod * placeAll fun _ : Fin n ↦ u := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, h,
      mul_assoc, ih, mul_assoc]

theorem placeAll_mul_moveGates {n : ℕ} [NeZero n] (u : unitary (H →L[ℂ] H))
    {W W' V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H} (h : ∀ i η, V i (u.val η) = (square u).val (W i η))
    (h' : ∀ i η, V' i (u.val η) = (square u).val (W' i η)) :
    (placeAll fun _ : Fin n ↦ u) * moveGates W W' = moveGates V V' * placeAll fun _ : Fin n ↦ u := by
  refine placeAll_mul_prod u _ _ _ fun i ↦ ?_
  split_ifs
  · rw [placeAll_mul_placePair, square_conj_transitionGate u (h i) (h' i)]
  · rw [mul_one, one_mul]

theorem placeAll_mul_insertGates {n : ℕ} (u : unitary (H →L[ℂ] H))
    {W W' V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H} (h : ∀ i η, V i (u.val η) = (square u).val (W i η))
    (h' : ∀ i η, V' i (u.val η) = (square u).val (W' i η)) :
    (placeAll fun _ ↦ u) * insertGates W W' = insertGates V V' * placeAll fun _ ↦ u := by
  refine placeAll_mul_prod u _ _ _ fun i ↦ ?_
  rw [placeAll_mul_placePair, square_conj_transitionGate u (h i) (h' i)]

omit [CompleteSpace H] in
@[simp] theorem fillOdd_ptmul (ω : H) (hω : ‖ω‖ = 1) (n : ℕ) (v : Fin n → H) :
    fillOdd ω hω n (ptmul v) = ptmul (extend evenLabel v fun _ ↦ ω) :=
  (exists_fillSlots ω hω n).choose_spec v

theorem placeAll_fillOdd (u : unitary (H →L[ℂ] H)) (ω : H) (hω : ‖ω‖ = 1) (hu : u.val ω = ω) (n : ℕ)
    (z : HilbertTensorPow H n) : (placeAll fun _ ↦ u).val (fillOdd ω hω n z) =
      fillOdd ω hω n ((placeAll fun _ ↦ u).val z) := by
  refine congrArg (fun T : HilbertTensorPow H n →L[ℂ] _ ↦ T z) (ext_ptmul
    (f := (placeAll fun _ ↦ u).val ∘L (fillOdd ω hω n).toContinuousLinearMap)
    (g := (fillOdd ω hω n).toContinuousLinearMap ∘L (placeAll fun _ ↦ u).val) fun v ↦ ?_)
  change (placeAll fun _ ↦ u).val (fillOdd ω hω n (ptmul v)) =
    fillOdd ω hω n ((placeAll fun _ ↦ u).val (ptmul v))
  rw [placeAll_ptmul, fillOdd_ptmul, fillOdd_ptmul, placeAll_ptmul]
  congr 1
  have he : Injective (evenLabel (n := n)) := fun i j h ↦ by
    simp only [evenLabel, Fin.mk.injEq] at h; omega
  ext j
  by_cases hj : ∃ i, evenLabel i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [he.extend_apply, he.extend_apply]
  · rw [extend_apply' _ _ _ hj, extend_apply' _ _ _ hj, hu]

/-- The moving vacuum is covariant under every rotation, for every configuration. -/
theorem MovingVacuumData.movingVacuum_covariant {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (D : MovingVacuumData A R) (u : ℝ) (η : H) : ∀ k (x : Fin (cutCount D.m k) → UnitAddCircle),
    D.movingVacuum k (fun i ↦ x i + u) ((R u).val η) =
      (placeAll fun _ ↦ R u).val (D.movingVacuum k x η)
  | 0, x => by
    have hadd (y : UnitAddCircle) : D.rotation.onCircle (y + u) = R u * D.rotation.onCircle y := by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      change R (y + u) = R u * R y
      rw [add_comm, D.rotation.map_add]
    have h₁ : D.rotation.onCircle (-(x (0 : Fin D.m) + u)) * R u =
        D.rotation.onCircle (-x (0 : Fin D.m)) := by
      obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x (0 : Fin D.m))
      rw [← hy]
      change R (-(y + u)) * R u = R (-y)
      rw [← D.rotation.map_add]
      congr 1
      ring
    have h₁' := congrArg (fun T : H →L[ℂ] H ↦ T η) (congrArg Subtype.val h₁)
    have h₂ (v w : unitary (H →L[ℂ] H)) (z : HilbertTensorPow H D.m) :
        (placeAll fun _ ↦ v * w).val z = (placeAll fun _ ↦ v).val ((placeAll fun _ ↦ w).val z) := by
      refine congrArg (fun T : HilbertTensorPow H D.m →L[ℂ] _ ↦ T z) (ext_ptmul
        (g := (placeAll fun _ ↦ v).val ∘L (placeAll fun _ ↦ w).val) fun y ↦ ?_)
      simp [placeAll_ptmul, mul_apply_eq_comp]
    change (placeAll fun _ ↦ D.rotation.onCircle (x (0 : Fin D.m) + u)).val
      ((moveGates D.V fun i : Fin D.m ↦ D.W 0 (x i + u - (x (0 : Fin D.m) + u))).val
        (D.J ((D.rotation.onCircle (-(x (0 : Fin D.m) + u)) * R u).val η))) =
      (placeAll fun _ ↦ R u).val ((placeAll fun _ ↦ D.rotation.onCircle (x (0 : Fin D.m))).val
        ((moveGates D.V fun i : Fin D.m ↦ D.W 0 (x i - x (0 : Fin D.m))).val
          (D.J ((D.rotation.onCircle (-x (0 : Fin D.m))).val η))))
    rw [h₁, hadd, h₂]
    simp only [add_sub_add_right_eq_sub]
  | k + 1, z => by
    have ih := D.movingVacuum_covariant u η k (z ∘ evenLabel)
    have h₁ := placeAll_mul_moveGates (n := cutCount D.m k) (R u)
      (fun i η ↦ D.covariant_W k (z (evenLabel i)) u η)
      (fun i η ↦ D.covariant_W (k + 1) (z (evenLabel i)) u η)
    have h₂ := placeAll_mul_insertGates (n := cutCount D.m k) (R u)
      (fun i η ↦ D.covariant_S (z (oddLabel i)) u η)
      (fun i η ↦ D.covariant_W (k + 1) (z (oddLabel i)) u η)
    have h₁' (y) := congrArg (fun T : HilbertTensorPow H _ →L[ℂ] _ ↦ T y) (congrArg Subtype.val h₁)
    have h₂' (y) := congrArg (fun T : HilbertTensorPow H _ →L[ℂ] _ ↦ T y) (congrArg Subtype.val h₂)
    change (insertGates _ _).val (fillOdd _ _ _ ((moveGates _ _).val (D.movingVacuum k
      (fun i ↦ (z ∘ evenLabel) i + u) ((R u).val η)))) = (placeAll fun _ ↦ R u).val
        ((insertGates _ _).val (fillOdd _ _ _ ((moveGates _ _).val (D.movingVacuum k
          (z ∘ evenLabel) η))))
    rw [ih]
    refine Eq.trans ?_ (h₂' _).symm
    refine congrArg (insertGates _ _).val ?_
    refine Eq.trans ?_ (placeAll_fillOdd _ _ A.vacuum_norm (D.rotation.vacuum u) _ _).symm
    refine congrArg (fillOdd _ _ _) ?_
    exact (h₁' _).symm

end checks

#print axioms sum_hat
#print axioms MovingVacuumData.movingVacuum_covariant
end CftAnyons
