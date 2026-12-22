/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutCode
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.MovingSector
import CftAnyons.ForMathlib.LpReindex
import CftAnyons.Results.Nets.CutCode
import CftAnyons.Results.Nets.CutCodeError
import CftAnyons.Results.Nets.CutRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cyclic vector code of the cuts in explicit form

Part of the module `cyclic-vector-code-exists`, also used by `sector-codes-exist`. The code of the
cuts at stage `k` lives on a ring of `8 * 2 ^ k` bins. The offsets in a bin are chosen stage by
stage, so that the grid resolves the hats, has at least a prescribed number of points, and the
comparison error of stage `k` is at most `2⁻ᵏ`. The letters come from a Hilbert basis through the
vacuum vector, and the word spaces are the square-summable functions of the words. The lifts are
given, and may act on the codes of further representations of the net. -/

@[expose] public section

namespace CftAnyons

open scoped InnerProduct InnerProductSpace Topology lp
open ContinuousLinearMap Filter

/-! ### A basis through a unit vector -/

/-- An orthonormal family in a separable space is countable. -/
private theorem countable_of_orthonormal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E] {v : ι → E} (hv : Orthonormal ℂ v) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have h : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- A unit vector of a separable Hilbert space, in any universe, belongs to a Hilbert basis with a
countable index set in `Type`. -/
private theorem exists_hilbertBasis_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {ω : E} (hω : ‖ω‖ = 1) :
    ∃ (J : Type) (_ : Countable J) (b : HilbertBasis J ℂ E) (j₀ : J), b j₀ = ω := by
  have hs : Orthonormal ℂ ((↑) : ({ω} : Set E) → E) :=
    ⟨fun x ↦ by rw [x.2, hω], fun x y h ↦ (h (Subsingleton.elim x y)).elim⟩
  obtain ⟨w, b, hw, hb⟩ := hs.exists_hilbertBasis_extension
  have : Countable w := countable_of_orthonormal b.orthonormal
  let e : Shrink.{0} w ≃ w := (equivShrink.{0} w).symm
  have hr : Set.range (b ∘ e) = Set.range b := e.surjective.range_comp b
  refine ⟨Shrink.{0} w, e.countable_iff.2 this,
    HilbertBasis.mk (b.orthonormal.comp e e.injective) (by rw [hr, b.dense_span]),
    e.symm ⟨ω, hw rfl⟩, ?_⟩
  rw [HilbertBasis.coe_mk, Function.comp_apply, Equiv.apply_symm_apply, hb]

/-! ### The word spaces -/

/-- The basis of the square-summable functions of the words by the indicator functions. -/
private noncomputable def wordBasis (n : ℕ) (β : Type) :
    HilbertBasis (ZMod n → β) ℂ ℓ²(ZMod n → β, ℂ) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

/-- The shift of the bins exists on the square-summable functions of the words. -/
private theorem exists_isBinShift (n : ℕ) (β : Type) : ∃ S, IsBinShift (wordBasis n β) S := by
  classical
  have hb (w : ZMod n → β) : wordBasis n β w = lp.single 2 w 1 :=
    ((wordBasis n β).repr_symm_single w).symm
  let f : (ZMod n → β) → ZMod n → β := fun w i ↦ w (i - 1)
  have hf : Function.Injective f := fun w w' h ↦
    funext fun i ↦ by simpa [f] using congrFun h (i + 1)
  refine ⟨(lp.reindexIsometry f hf).toContinuousLinearMap, fun w ↦ ?_⟩
  rw [hb, hb]
  exact lp.reindexIsometry_single f hf w 1

/-! ### The grids -/

private instance (k : ℕ) : NeZero (8 * 2 ^ k) := ⟨by positivity⟩

/-- The number of offsets in a bin at stage `k`, for the parameter `q` of the schedule and the
factors `ℓ`. -/
private def offsets (q : ℕ) (ℓ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 8 * q * ℓ 0
  | k + 1 => 2 * ℓ (k + 1) * offsets q ℓ k

section offsets

variable {q : ℕ} {ℓ : ℕ → ℕ}

private theorem offsets_pos (hq : 0 < q) (hℓ : ∀ k, 0 < ℓ k) : ∀ k, 0 < offsets q ℓ k
  | 0 => by have := hℓ 0; rw [offsets]; positivity
  | k + 1 => by have := hℓ (k + 1); have := offsets_pos hq hℓ k; rw [offsets]; positivity

/-- Refinement of the offsets: each place has `4 ℓ (k + 1)` children. -/
private theorem two_mul_offsets_succ (k : ℕ) :
    2 * offsets q ℓ (k + 1) = 4 * ℓ (k + 1) * offsets q ℓ k := by
  rw [offsets]; ring

private theorem dvd_grid : ∀ k, 64 * q * 4 ^ k * ℓ k ∣ 8 * 2 ^ k * offsets q ℓ k
  | 0 => dvd_of_eq (by rw [offsets]; ring)
  | k + 1 => by
    obtain ⟨c, hc⟩ := (dvd_mul_right _ _).trans (dvd_grid k)
    exact ⟨c, by rw [offsets]; linear_combination (4 * ℓ (k + 1)) * hc⟩

/-- The grid of stage `k` resolves the hats up to stage `k`. -/
private theorem resolves_grid (k : ℕ) : 64 * q * 4 ^ k ∣ 8 * 2 ^ k * offsets q ℓ k :=
  (dvd_mul_right _ _).trans (dvd_grid k)

/-- The grid of stage `k` has at least `ℓ k` points. -/
private theorem le_grid (hq : 0 < q) (hℓ : ∀ k, 0 < ℓ k) (k : ℕ) :
    ℓ k ≤ 8 * 2 ^ k * offsets q ℓ k :=
  Nat.le_of_dvd (by have := offsets_pos hq hℓ k; positivity) ((dvd_mul_left _ _).trans (dvd_grid k))

end offsets

namespace MovingVacuumData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-! ### The circuits -/

/-- There are offsets for all stages whose grids resolve the hats and have at least `ℓ k` points,
and circuits of depth `8` and width `4` that refine the fibres of the cuts. -/
private theorem exists_circuits {J : Type} (b : HilbertBasis J ℂ H) {j₀ : J}
    (hb : b j₀ = A.vacuum) (ℓ : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ k, 0 < g k) ∧ (∀ k, 64 * D.q * 4 ^ k ∣ 8 * 2 ^ k * g k) ∧
      (∀ k, ℓ k ≤ 8 * 2 ^ k * g k) ∧
      ∀ {𝒟 : ℕ → Type} [∀ k, NormedAddCommGroup (𝒟 k)] [∀ k, InnerProductSpace ℂ (𝒟 k)]
        [∀ k, CompleteSpace (𝒟 k)] (B : ∀ k,
          HilbertBasis (ZMod (8 * 2 ^ k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (𝒟 k)),
        ∃ C : ∀ k, BinCircuit (8 * 2 ^ k) (8 * 2 ^ (k + 1)) (by ring) (B k) (B (k + 1)) 8 4,
          ∀ k, ∃ (M : ℕ) (hM : 2 * g (k + 1) = M * g k),
            ∀ x : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin (g k),
              cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
              IsCutRefinement (D.W k) (D.W (k + 1)) D.S A.vacuum A.vacuum_norm D.rotation.onCircle
                (cutJitter D.q (k + 1)) b hM (B k) (B (k + 1)) x (C k).op := by
  have hℓ (k : ℕ) : 0 < ℓ k + 1 := Nat.succ_pos _
  have hg := offsets_pos D.q_pos hℓ
  refine ⟨offsets D.q fun k ↦ ℓ k + 1, hg, resolves_grid,
    fun k ↦ (Nat.le_succ _).trans (le_grid D.q_pos hℓ k), fun {𝒟} _ _ _ B ↦ ?_⟩
  have hfix (t : UnitAddCircle) : (D.rotation.onCircle t).val A.vacuum = A.vacuum := by
    induction t using QuotientAddGroup.induction_on with | H t => exact D.rotation.vacuum t
  choose C hC using fun k : ℕ ↦ exists_cutCircuit D.even D.ξ_zero D.q_pos D.le_gap D.gap_lt k
    (n := 8 * 2 ^ k) (n' := 8 * 2 ^ (k + 1)) (((by decide : Even 8)).mul_right _) le_rfl (by ring)
    (hg (k + 1)) (two_mul_offsets_succ k) (resolves_grid k) (resolves_grid (k + 1)) (D.W k)
    (D.W (k + 1)) D.S A.vacuum_norm D.rotation.onCircle hfix b hb (B k) (B (k + 1))
  exact ⟨C, fun k ↦ ⟨_, two_mul_offsets_succ k, hC k⟩⟩

/-! ### The lifts -/

section lifts

variable {ι : Type*} {L : ι → Type*} [∀ s, NormedAddCommGroup (L s)]
  [∀ s, InnerProductSpace ℂ (L s)] [∀ s, CompleteSpace (L s)]
  {π : ∀ s, ProperArc → (H →L[ℂ] H) → (L s →L[ℂ] L s)}

variable {D} in
/-- Lifts at every late stage give lifts at all stages, with the properties that a cyclic vector
code asks for. Below the threshold they are zero. -/
private theorem exists_lift_sequence (E : ∀ s, MovingSectorData D (π s)) {I K : ProperArc}
    (hlift : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {g : ℕ} {J 𝒟 : Type} [NormedAddCommGroup 𝒟]
        [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod (8 * 2 ^ k) → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
      ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, ∀ a,
        (∃ (j : ZMod (8 * 2 ^ k)) (r : ℕ) (hr : 0 < r) (hrn : r < 8 * 2 ^ k),
          (cellArc (8 * 2 ^ k) r j hr hrn).CompactlyInside K ∧
            IsBinSupportedOn B (cyclicArc (8 * 2 ^ k) r j : Set (ZMod (8 * 2 ^ k))) (Λ a)) ∧
        ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
        Λ a ∘L D.cutCode k b B = D.cutCode k b B ∘L (a : H →L[ℂ] H) ∧
        ∀ s, Λ a ∘L (E s).cutCode k b B = (E s).cutCode k b B ∘L π s I (a : H →L[ℂ] H))
    {g : ℕ → ℕ} {J : Type} (b : HilbertBasis J ℂ H) {𝒟 : ℕ → Type}
    [∀ k, NormedAddCommGroup (𝒟 k)] [∀ k, InnerProductSpace ℂ (𝒟 k)] [∀ k, CompleteSpace (𝒟 k)]
    (B : ∀ k, HilbertBasis (ZMod (8 * 2 ^ k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (𝒟 k)) :
    ∃ Λ : A.algebras I → ∀ k, 𝒟 k →L[ℂ] 𝒟 k, ∀ a,
      (∀ᶠ k in atTop, ∃ (j : ZMod (8 * 2 ^ k)) (r : ℕ) (hr : 0 < r) (hrn : r < 8 * 2 ^ k),
        (cellArc (8 * 2 ^ k) r j hr hrn).CompactlyInside K ∧
          IsBinSupportedOn (B k) (cyclicArc (8 * 2 ^ k) r j : Set (ZMod (8 * 2 ^ k))) (Λ a k)) ∧
      (∀ k, ‖Λ a k‖ ≤ ‖(a : H →L[ℂ] H)‖) ∧ (∀ k, (Λ a k)† = Λ (star a) k) ∧
      Tendsto (fun k ↦ ‖Λ a k ∘L D.cutCode k b (B k) - D.cutCode k b (B k) ∘L (a : H →L[ℂ] H)‖)
        atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ s, Λ a k ∘L (E s).cutCode k b (B k) =
        (E s).cutCode k b (B k) ∘L π s I (a : H →L[ℂ] H) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hlift
  choose Λ hΛ using fun (k : ℕ) (hk : k₀ ≤ k) ↦ hk₀ k hk b (B k)
  refine ⟨fun a k ↦ if hk : k₀ ≤ k then Λ k hk a else 0,
    fun a ↦ ⟨?_, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [dite_eq_left hk]
    exact (hΛ k hk a).1
  · dsimp only
    split_ifs with hk
    · exact (hΛ k hk a).2.1
    · rw [norm_zero]; exact norm_nonneg _
  · dsimp only
    split_ifs with hk
    · exact (hΛ k hk a).2.2.1
    · exact map_zero _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [dite_eq_left hk, (hΛ k hk a).2.2.2.1, sub_self, norm_zero]
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [dite_eq_left hk]
    exact (hΛ k hk a).2.2.2.2

/-! ### The code -/

/-- **The code of the cuts in explicit form.** Let data of a moving vacuum for a strongly additive
irreducible net on a separable space be given, a number `ℓ k` for every stage, and moving sectors
over the data. Suppose that at every late stage the observables of an arc have local lifts that are
exact on the code of the cuts and on the codes of the sectors. Then there is a cyclic vector code
that is the code of the cuts for a basis through the vacuum, up to the names of the letters. Its
grids resolve the hats and have at least `ℓ k` points, its circuits refine the fibres of the cuts,
and its lifts are eventually exact on the codes of the sectors.
Auxiliary to `module: cyclic-vector-code-exists.of_data` and
`module: sector-codes-exist.of_data`. -/
theorem exists_explicit_code [TopologicalSpace.SeparableSpace H] (hA : A.IsStronglyAdditive)
    (hirr : A.IsIrreducible) (ℓ : ℕ → ℕ) (E : ∀ s, MovingSectorData D (π s))
    (hlift : ∀ {I K : ProperArc}, I.CompactlyInside K → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ {g : ℕ} {J 𝒟 : Type} [NormedAddCommGroup 𝒟]
        [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod (8 * 2 ^ k) → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
      ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, ∀ a,
        (∃ (j : ZMod (8 * 2 ^ k)) (r : ℕ) (hr : 0 < r) (hrn : r < 8 * 2 ^ k),
          (cellArc (8 * 2 ^ k) r j hr hrn).CompactlyInside K ∧
            IsBinSupportedOn B (cyclicArc (8 * 2 ^ k) r j : Set (ZMod (8 * 2 ^ k))) (Λ a)) ∧
        ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
        Λ a ∘L D.cutCode k b B = D.cutCode k b B ∘L (a : H →L[ℂ] H) ∧
        ∀ s, Λ a ∘L (E s).cutCode k b B = (E s).cutCode k b B ∘L π s I (a : H →L[ℂ] H)) :
    ∃ (C : CyclicVectorCode A R) (J : Type) (b : HilbertBasis J ℂ H) (j₀ : J) (g : ℕ → ℕ)
      (B : ∀ k, HilbertBasis (ZMod (C.n k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (C.𝒟 k))
      (e : ∀ k, C.β k ≃ CutLetter (Fin (cutCount D.m k)) (g k) J),
      (C.depth = 8 ∧ C.width = 4 ∧ (∀ k, C.n k = 8 * 2 ^ k) ∧ b j₀ = A.vacuum ∧
        (∀ k, 0 < g k ∧ 64 * D.q * 4 ^ k ∣ C.n k * g k) ∧
        (∀ k w, B k (e k ∘ w) = C.basis k w) ∧ ∀ k, C.code k = D.cutCode k b (B k)) ∧
      (∀ k, ℓ k ≤ C.n k * g k) ∧
      (∀ k, ∃ (M : ℕ) (hM : 2 * g (k + 1) = M * g k),
        ∀ x : Fin (cutCount D.m k) → ZMod (C.n k) × Fin (g k),
          cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
          IsCutRefinement (D.W k) (D.W (k + 1)) D.S A.vacuum A.vacuum_norm D.rotation.onCircle
            (cutJitter D.q (k + 1)) b hM (B k) (B (k + 1)) x (C.circuit k).op) ∧
      ∀ I K h (a : A.algebras I), ∀ᶠ k in atTop, ∀ s,
        C.lift I K h a k ∘L (E s).cutCode k b (B k) =
          (E s).cutCode k b (B k) ∘L π s I (a : H →L[ℂ] H) := by
  obtain ⟨J, _, b, j₀, hb⟩ := exists_hilbertBasis_eq A.vacuum_norm
  -- From the grid size `N k` on, the comparison error of stage `k` is at most `2⁻ᵏ`.
  choose N hN using fun k : ℕ ↦
    D.exists_refinement_error_le hA hirr k (δ := (1 / 2) ^ k) (by positivity)
  obtain ⟨g, hg, hL, hℓ, hC⟩ := D.exists_circuits b hb fun k ↦ max (ℓ k) (N k)
  let β (k : ℕ) : Type := CutLetter (Fin (cutCount D.m k)) (g k) J
  let B (k : ℕ) := wordBasis (8 * 2 ^ k) (β k)
  obtain ⟨C, hCr⟩ := hC B
  have hsum : Summable fun k ↦
      ‖(C k).op ∘L D.cutCode k b (B k) - D.cutCode (k + 1) b (B (k + 1))‖ := by
    refine summable_geometric_two.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    obtain ⟨M, hM, hr⟩ := hCr k
    exact hN k (by ring) (hg (k + 1)) hM ((le_max_right _ _).trans (hℓ k)) (hL (k + 1)) b (B k)
      (B (k + 1)) (C k).op hr
  choose S hS using fun k ↦ exists_isBinShift (8 * 2 ^ k) (β k)
  choose Λ hΛ using fun (I K : ProperArc) (h : I.CompactlyInside K) ↦
    exists_lift_sequence E (hlift h) b B
  exact ⟨{
    n := fun k ↦ 8 * 2 ^ k
    n_succ := fun k ↦ by ring
    β := β
    countable := fun k ↦ inferInstanceAs (Countable (CutLetter (Fin (cutCount D.m k)) (g k) J))
    𝒟 := fun k ↦ ℓ²(ZMod (8 * 2 ^ k) → β k, ℂ)
    basis := B
    shift := S
    isBinShift := hS
    code := fun k ↦ D.cutCode k b (B k)
    adjoint_comp_code := fun k ↦ D.adjoint_comp_cutCode k (hg k) (hL k) b (B k)
    shift_comp_code := fun k ↦ D.shift_comp_cutCode k b (B k) (hS k)
    depth := 8
    width := 4
    circuit := C
    summable := hsum
    lift := Λ
    eventually_isBinSupportedOn := fun I K h a ↦ (hΛ I K h a).1
    norm_lift_le := fun I K h a ↦ (hΛ I K h a).2.1
    adjoint_lift := fun I K h a ↦ (hΛ I K h a).2.2.1
    tendsto_lift := fun I K h a ↦ (hΛ I K h a).2.2.2.1 }, J, b, j₀, g, B, fun _ ↦ .refl _,
    ⟨rfl, rfl, fun _ ↦ rfl, hb, fun k ↦ ⟨hg k, hL k⟩, fun _ _ ↦ rfl, fun _ ↦ rfl⟩,
    fun k ↦ (le_max_left _ _).trans (hℓ k), hCr, fun I K h a ↦ (hΛ I K h a).2.2.2.2⟩

end lifts

end MovingVacuumData

end CftAnyons
