/- What `cyclic-vector-code-exists` consumes. Statements only: every `sorry` is an unproved claim or a
definition that belongs to another tranche. -/
import CftAnyons.Defs.PastedRepresentation
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.CutLaw
import CftAnyons.Defs.InterleavedLabels
import CftAnyons.Defs.TransitionGate
import CftAnyons.Defs.TensorSlots
import CftAnyons.Defs.VacuumIntertwiner
import CftAnyons.Defs.SpatialArcRepresentations
import CftAnyons.Defs.LocalRigidity
import CftAnyons.Defs.LocalImplementers

namespace CftAnyons
open Set Function ContinuousLinearMap Filter HilbertTensorPow
open scoped HilbertTensor InnerProductSpace InnerProduct Topology

/-! ### words -/
section words
abbrev CutLetter (ι : Type*) (g : ℕ) (J : Type*) := ι → Option (Fin g × J)

def placedWord {ι J : Type*} {n g : ℕ} (x : ι → ZMod n × Fin g) (e : ι → J) :
    ZMod n → CutLetter ι g J :=
  fun j l ↦ if (x l).1 = j then some ((x l).2, e l) else none

noncomputable def gridPoint {n g : ℕ} [NeZero n] (p : ZMod n × Fin g) : UnitAddCircle :=
  ZMod.toAddCircle p.1 + ((p.2.val / (n * g) : ℝ) : UnitAddCircle)

def childPlace {n g g' M : ℕ} (m : ℕ) (hg : 2 * g' = M * g) (p : ZMod n × Fin g) (c : Fin M) :
    ZMod m × Fin g' :=
  (((M * (p.1.val * g + p.2.val) + c.val) / g' : ℕ),
    ⟨(M * (p.1.val * g + p.2.val) + c.val) % g', Nat.mod_lt _ <| by
      have := Nat.mul_pos c.pos p.2.pos; omega⟩)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] {J : Type*} {N n g : ℕ}

noncomputable def wordFibre [CompleteSpace H] (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    HilbertTensorPow H N →ₗᵢ[ℂ] 𝒟 := sorry
end words


/-! ### grid-cut-law, two added outputs -/
theorem exists_lift_near_of_cutLaw_zero_ne_zero {m : ℕ} [NeZero m] {ξ : Fin m → ℝ} (h₀ : ξ 0 = 0) {q : ℕ} (hq : 0 < q)
    {x : Fin m → UnitAddCircle} (hx : cutLaw ξ (cutJitter q) 0 x ≠ 0) (s : ℝ) (hs : (s : UnitAddCircle) = x 0) :
    ∃ y : Fin m → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧ y 0 = s ∧ ∀ i, |y i - (s + ξ i)| < cutJitter q 0 := sorry

theorem sum_hatAmplitude_gridPoint_sq {q : ℕ} (hq : 0 < q) {n g : ℕ} [NeZero n] (hg : 0 < g) (j : ℕ) (hL : 64 * q * 4 ^ j ∣ n * g) (t : UnitAddCircle) :
    ∑ p : ZMod n × Fin g, hatAmplitude (cutJitter q j) (gridPoint p + t) ^ 2 = ((n * g : ℕ) : ℝ) := sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### vacuum -/

noncomputable abbrev onUnitary {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (F →L[ℂ] F)) (u : unitary (E →L[ℂ] E)) : unitary (F →L[ℂ] F) :=
  ⟨φ u, Unitary.map_mem φ u.2⟩

noncomputable def insertGates {n : ℕ} (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
  ((List.finRange n).map fun i ↦ onUnitary (placePair (evenLabel i) (oddLabel i)
    (evenLabel_ne_oddLabel i i)) (transitionGate (S i) (V i))).prod

noncomputable def moveGates {n : ℕ} [NeZero n] (V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  (((List.finRange n).filter (fun i ↦ i.val % 2 = 1) ++
    (List.finRange n).filter (fun i ↦ i.val % 2 = 0)).map fun i ↦
      if h : i - 1 ≠ i then onUnitary (placePair (i - 1) i h) (transitionGate (V i) (V' i))
      else 1).prod

noncomputable def _root_.CftAnyons.HilbertTensorPow.placeAll {n : ℕ} (a : Fin n → H →L[ℂ] H) :
    HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n :=
  ((List.finRange n).map fun i ↦ place i (a i)).prod

noncomputable def CircleNet.IsRotationCovariant.onCircle {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) :
    UnitAddCircle → unitary (H →L[ℂ] H) :=
  Periodic.lift (f := R) (c := 1) fun x ↦ by rw [hR.map_add, hR.map_one, mul_one]

noncomputable abbrev unitaryIsometry (U : unitary (K →L[ℂ] K)) : K →ₗᵢ[ℂ] K :=
  (Unitary.linearIsometryEquiv U).toLinearIsometry

/-- One step from the places `x` to the places `z`: moves from `W` at `x` to `W'` at the even entries of
`z`, the filling with `ω`, and the insertion from `S` to `W'` at the odd entries of `z`. No net. -/
noncomputable def cutStep {N : ℕ} [NeZero N] (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (ω : H)
    (hω : ‖ω‖ = 1) (x : Fin N → UnitAddCircle) (z : Fin (2 * N) → UnitAddCircle) :
    HilbertTensorPow H N →L[ℂ] HilbertTensorPow H (2 * N) :=
  (insertGates (fun i ↦ S (z (oddLabel i))) fun i ↦ W' (z (oddLabel i))).val ∘L
    (fillSlots evenLabel ω hω).toContinuousLinearMap ∘L
      (moveGates (fun i ↦ W (x i)) fun i ↦ W' (z (evenLabel i))).val

structure MovingVacuumData (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) where
  rotation : A.IsRotationCovariant R
  m : ℕ
  [neZero : NeZero m]
  even : Even m
  ξ : Fin m → ℝ
  r : Fin m → ℝ
  ξ_zero : ξ 0 = 0
  isCircleCuts : IsCircleCuts ξ r
  q : ℕ
  q_pos : 0 < q
  le_gap : ∀ i, 1 / q ≤ nextCut ξ i - ξ i
  gap_lt : ∀ i, nextCut ξ i - ξ i < 1 / 16
  r_le : ∀ i, r i ≤ 1 / 32
  jitter_add_radius_le : ∀ i, cutJitter q 0 + cutRadius q 0 ≤ r i
  V : Fin m → H ≃ₗᵢ[ℂ] H ⊗̂ H
  isTransition_V : ∀ i, A.IsTwoCopyTransition (ξ i) (r i) (isCircleCuts.pos i)
    (isCircleCuts.small i) (V i)
  J : H →ₗᵢ[ℂ] HilbertTensorPow H m
  isVacuumIntertwiner_J : ∃ π, A.IsPasted ξ r V π ∧
    A.IsVacuumIntertwiner π J.toContinuousLinearMap
  W : ℕ → UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)
  isTransition_W : ∀ k (x : ℝ) (h₀ : 0 < cutRadius q k) (h₁ : cutRadius q k < 1 / 8),
    A.IsTwoCopyTransition x (cutRadius q k) h₀ h₁ (W k x)
  covariant_W : ∀ k x (u : ℝ) η, W k (x + u) ((R u : H →L[ℂ] H) η) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (W k x η)
  S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)
  absorb : ∀ x : ℝ, ∀ a ∈ A.algebras (.ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith)
    (by linarith)), (S x).conjStarAlgEquiv a = HilbertTensor.map a 1
  covariant_S : ∀ x (u : ℝ) η, S (x + u) ((R u : H →L[ℂ] H) η) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x η)

attribute [instance] MovingVacuumData.neZero

namespace MovingVacuumData
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

noncomputable def movingVacuum : ∀ k, (Fin (cutCount D.m k) → UnitAddCircle) →
    (H →ₗᵢ[ℂ] HilbertTensorPow H (cutCount D.m k))
  | 0, x => (unitaryIsometry ⟨HilbertTensorPow.map D.m (D.rotation.onCircle (x (0 : Fin D.m)) : H →L[ℂ] H),
      map_mem_unitary (D.rotation.onCircle (x (0 : Fin D.m))).2⟩).comp
      ((unitaryIsometry (moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m)))).comp
        (D.J.comp (unitaryIsometry (D.rotation.onCircle (-x (0 : Fin D.m))))))
  | k + 1, z => (unitaryIsometry (insertGates (fun i ↦ D.S (z (oddLabel i)))
      fun i ↦ D.W (k + 1) (z (oddLabel i)))).comp
      ((fillSlots evenLabel A.vacuum A.vacuum_norm).comp
        ((unitaryIsometry (moveGates (fun i ↦ D.W k (z (evenLabel i)))
          fun i ↦ D.W (k + 1) (z (evenLabel i)))).comp (movingVacuum k (z ∘ evenLabel))))

/-- The recursion of the moving vacuum is the cut step with equal old places. -/
theorem movingVacuum_succ (k) (z : Fin (cutCount D.m (k + 1)) → UnitAddCircle) :
    (D.movingVacuum (k + 1) z).toContinuousLinearMap =
      cutStep (D.W k) (D.W (k + 1)) D.S A.vacuum A.vacuum_norm (z ∘ evenLabel) z ∘L
        (D.movingVacuum k (z ∘ evenLabel)).toContinuousLinearMap := rfl

end MovingVacuumData

/-! ### law: the definitions -/
section code
variable {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
  {𝒟' : Type*} [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟']
  {J : Type*} {N n g n' g' M : ℕ} [NeZero n] [NeZero n']

/-- The encoding at the places `x` in moving coordinates: slot `l` is first turned back by `x l`. -/
noncomputable def movingFibre (r : UnitAddCircle → unitary (H →L[ℂ] H)) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    HilbertTensorPow H N →L[ℂ] 𝒟 :=
  (wordFibre b B x).toContinuousLinearMap ∘L placeAll fun l ↦ (r (-gridPoint (x l))).val

/-- `V` sends the moving fibre at `x` to a sum over the child places `x'` of `x` and all places `y` of
the new labels, with uniform amplitudes for `x'`, hats of width `ε` around the middles of the cells of
`x'` for `y`, and the step from `x` to the interleaved places in the slots. No net. -/
def IsCutRefinement [NeZero N] (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (ω : H) (hω : ‖ω‖ = 1)
    (r : UnitAddCircle → unitary (H →L[ℂ] H)) (ε : ℝ) (b : HilbertBasis J ℂ H)
    (hg : 2 * g' = M * g) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (2 * N)) g' J) ℂ 𝒟')
    (x : Fin N → ZMod n × Fin g) (V : 𝒟 →L[ℂ] 𝒟') : Prop :=
  ∀ ζ, V (movingFibre r b B x ζ) =
    ∑ c : Fin N → Fin M, ∑ y : Fin N → ZMod n' × Fin g',
      let x' := fun i ↦ childPlace n' hg (x i) (c i)
      (((√(M * (n' * g')) ^ N)⁻¹ * ∏ i, hatAmplitude ε (gridPoint (y i) - gridPoint (x' i) -
          ((‖gridPoint (x' (i + 1)) - gridPoint (x' i)‖ / 2 : ℝ) : UnitAddCircle)) : ℝ) : ℂ) •
        movingFibre r b B' (interleave x' y) (cutStep W W' S ω hω (fun i ↦ gridPoint (x i))
          (fun l ↦ gridPoint (interleave x' y l)) ζ)

/-- The code at stage `k` on the grid with `g` places in each of `n` bins. -/
noncomputable def MovingVacuumData.cutCode {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (D : MovingVacuumData A R) (k : ℕ) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) : H →L[ℂ] 𝒟 :=
  ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
    (((√(n * g) ^ cutCount D.m k)⁻¹ *
        cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
      (movingFibre D.rotation.onCircle b B x ∘L
        (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap)

end code

namespace MovingVacuumData
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-! ### Consumed from vacuum -/

theorem movingVacuum_covariant (u : ℝ) (η : H) (k : ℕ) (x : Fin (cutCount D.m k) → UnitAddCircle) :
    D.movingVacuum k (fun i ↦ x i + u) ((R u).val η) =
      HilbertTensorPow.map _ (R u : H →L[ℂ] H) (D.movingVacuum k x η) := sorry

theorem exists_move_defect_le (hA : A.IsStronglyAdditive) (hirr : A.IsIrreducible) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h > 0, ∀ x x' : Fin (cutCount D.m k) → UnitAddCircle, (∀ i, ‖x' i - x i‖ ≤ h) → ∀ η,
      ‖(cutLaw D.ξ (cutJitter D.q) k x : ℂ) • (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val
          (D.movingVacuum k x η) -
        (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) • (moveGates (fun i ↦ D.W k (x' i)) fun i ↦ D.W (k + 1) (x' i)).val
          (D.movingVacuum k x' η)‖ ≤ δ * ‖η‖ := sorry

/-! ### Consumed from circuit -/

theorem exists_cutCircuit {m : ℕ} [NeZero m] (hm : Even m) {ξ : Fin m → ℝ} (h₀ : ξ 0 = 0) {q : ℕ}
    (hq : 0 < q) (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i) (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16)
    (k : ℕ) {n n' g g' M : ℕ} [NeZero n] [NeZero n'] (hn : Even n) (hnk : n ≤ 8 * 2 ^ k)
    (hn' : n' = 2 * n) (hg' : 0 < g') (hg : 2 * g' = M * g) (hL : 64 * q * 4 ^ k ∣ n * g)
    (hL' : 64 * q * 4 ^ (k + 1) ∣ n' * g') (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H))
    {ω : H} (hω : ‖ω‖ = 1) (r : UnitAddCircle → unitary (H →L[ℂ] H))
    (hr : ∀ s t, r (s + t) = r s * r t) (hrω : ∀ t, (r t).val ω = ω)
    {J 𝒟 𝒟' : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
    (b : HilbertBasis J ℂ H) {j₀ : J} (hb : b j₀ = ω)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount m k)) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (cutCount m (k + 1))) g' J) ℂ 𝒟') :
    ∃ C : BinCircuit n n' hn' B B' 8 4, ∀ x : Fin (cutCount m k) → ZMod n × Fin g,
      cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
        IsCutRefinement W W' S ω hω r (cutJitter q (k + 1)) b hg B B' x C.op := sorry

theorem exists_cutCode_lifts (hA : A.IsStronglyAdditive) {I K : ProperArc}
    (h : I.CompactlyInside K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n g : ℕ} [NeZero n], n = 8 * 2 ^ k → 64 * D.q * 4 ^ k ∣ n * g →
      ∀ {J 𝒟 : Type} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
        (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
      ∃ (Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟) (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
        (cellArc n r j hr hrn).CompactlyInside K ∧ ∀ a,
          IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a) ∧
          ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
          ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
            cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
              Λ a ∘L (movingFibre D.rotation.onCircle b B x ∘L
                (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) =
              (movingFibre D.rotation.onCircle b B x ∘L
                (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) ∘L (a : H →L[ℂ] H) := sorry

/-! ### law: the outputs -/
section outputs
variable {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {J : Type*} {n g : ℕ} [NeZero n]

theorem adjoint_comp_cutCode (k : ℕ) (hg : 0 < g) (hL : 64 * D.q * 4 ^ k ∣ n * g)
    (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) :
    (D.cutCode k b B)† ∘L D.cutCode k b B = 1 := sorry

theorem shift_comp_cutCode (k : ℕ) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S) :
    S ∘L D.cutCode k b B = D.cutCode k b B ∘L (R (1 / n) : H →L[ℂ] H) := sorry

theorem exists_refinement_error_le (hA : A.IsStronglyAdditive) (hirr : A.IsIrreducible) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ {n n' g g' M : ℕ} [NeZero n] [NeZero n'], n' = 2 * n →
      0 < g' → ∀ hg : 2 * g' = M * g, L₀ ≤ n * g → 64 * D.q * 4 ^ (k + 1) ∣ n' * g' →
      ∀ {J 𝒟 𝒟' : Type} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
        [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
        (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
        (B' : HilbertBasis (ZMod n' → CutLetter (Fin (cutCount D.m (k + 1))) g' J) ℂ 𝒟')
        (V : 𝒟 →L[ℂ] 𝒟'), (∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → IsCutRefinement (D.W k)
        (D.W (k + 1)) D.S A.vacuum A.vacuum_norm D.rotation.onCircle (cutJitter D.q (k + 1)) b hg B B' x V) →
          ‖V ∘L D.cutCode k b B - D.cutCode (k + 1) b B'‖ ≤ δ := sorry

theorem exists_cyclicVectorCode [TopologicalSpace.SeparableSpace H] (hA : A.IsStronglyAdditive)
    (hirr : A.IsIrreducible) :
    ∃ C : CyclicVectorCode A R, C.depth = 8 ∧ C.width = 4 ∧ ∀ k, C.n k = 8 * 2 ^ k := sorry

end outputs
end MovingVacuumData

/-- From vacuum: the data exist. -/
theorem CircleNet.exists_movingVacuumData [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hadd : A.IsStronglyAdditive)
    (hHD : A.IsHaagDual) (hinner : A.IsInnerContinuous) (hsplit : A.HasSpatialSplit)
    (hT : A.HasTomitaAt (.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num)))
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U) (hspatial : A.HasSpatialArcRepresentations)
    (hrigid : A.HasLocalRigidity) : Nonempty (MovingVacuumData A R) := sorry

theorem CircleNet.exists_cyclicVectorCode [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hirr : A.IsIrreducible)
    (hadd : A.IsStronglyAdditive) (hHD : A.IsHaagDual) (hinner : A.IsInnerContinuous)
    (hsplit : A.HasSpatialSplit)
    (hT : A.HasTomitaAt (.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num)))
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U) (hspatial : A.HasSpatialArcRepresentations)
    (hrigid : A.HasLocalRigidity) :
    ∃ C : CyclicVectorCode A R, C.depth = 8 ∧ C.width = 4 ∧ ∀ k, C.n k = 8 * 2 ^ k := sorry

end CftAnyons
