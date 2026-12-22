/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.Results.Nets.AlphabetChart
import CftAnyons.Results.Nets.CutoffBands
import CftAnyons.Results.Nets.FiniteSpinTowerExists.Alphabets
import CftAnyons.Results.Nets.FiniteSpinTowerExists.Encodings
import CftAnyons.Results.Nets.FullOutputLifts
import CftAnyons.Results.Nets.SpinEnergy

/-! # Finite spin towers with room for further representations

The finite spin tower of a cyclic vector code can be built so that its alphabets catch more than the
energy bands of the vacuum and its penalties exceed a given sequence. This is what the finite spins
of the sectors of the net need. -/

@[expose] public section

open scoped InnerProduct Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-- A bin shift is a unitary operator. Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem IsBinShift.mem_unitary {n : ℕ} {β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {b : HilbertBasis (ZMod n → β) ℂ E} {S : E →L[ℂ] E} (hS : IsBinShift b S) :
    S ∈ unitary (E →L[ℂ] E) :=
  Unitary.mem_iff.mpr ⟨hS.adjoint_comp, hS.comp_adjoint⟩

private theorem tendsto_bins (C : CyclicVectorCode A R) : Tendsto C.n atTop atTop := by
  have hn (k : ℕ) : 2 ^ k ≤ C.n k := by
    induction k with
    | zero => exact Nat.pos_of_ne_zero (NeZero.ne _)
    | succ k ih =>
      rw [C.n_succ, pow_succ']
      exact Nat.mul_le_mul_left _ ih
  exact tendsto_atTop_mono hn (tendsto_pow_atTop_atTop_of_one_lt (by decide))

/-- Summable errors below one. Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem exists_summable_errors :
    ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ (∀ k, ε k < 1) ∧ Summable ε :=
  ⟨fun k ↦ (1 / 2) ^ (k + 1), fun _ ↦ by positivity,
    fun _ ↦ pow_lt_one₀ (by norm_num) (by norm_num) (by omega),
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))⟩

/-- The base of the penalty bounds the number of bins and the energies that are kept. -/
private theorem penalty_bounds {n d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    a ≤ (2 + (n : ℝ) * d + a) ^ 2 ∧ (n : ℝ) ^ 2 ≤ (2 + (n : ℝ) * d + a) ^ 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnd := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) hd'
  have hn := Nat.cast_nonneg (α := ℝ) n
  exact ⟨by nlinarith [mul_nonneg hn (zero_le_one.trans hd')],
    pow_le_pow_left₀ hn (by linarith) _⟩

/-- A finite spin tower `F` of the net on finite alphabets `σ` of the cyclic vector code `C`, with
the charts `e` of its spin words. The alphabets satisfy any condition `good` that holds for all
large finite alphabets, the circuits approximate those of `C` up to `ε`, and the penalties exceed
the given numbers `a`. The number of bins of `F` is that of `C` only by an equation, so the
statement compares the two word spaces through `e` alone.
Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem exists_finiteSpinTower_of_eventually {X : H →L[ℂ] H} (hX : NetDynamics A.vacuum R X)
    (C : CyclicVectorCode A R) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k < 1)
    (hεs : Summable ε) (good : ∀ k, Set (C.β k) → Prop)
    (hgood : ∀ k (G : ℕ → Finset (C.β k)), Monotone G → (∀ x, ∃ j, x ∈ G j) →
      ∀ᶠ j in atTop, good k (G j)) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ∃ (F : FiniteSpinTower A R X) (σ : ∀ k, Fin (F.d k) ↪ C.β k)
      (e : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] C.𝒟 k),
      (F.n = C.n ∧ F.depth = C.depth ∧ F.width = C.width) ∧
      ((∀ k, a k ≤ F.c k) ∧ ∀ k, (F.n k : ℝ) ^ 2 ≤ F.c k) ∧
      ((∀ k x, (R x : H →L[ℂ] H) ∘L F.P k = F.P k ∘L (R x : H →L[ℂ] H)) ∧
        ∀ k, X ∘L F.P k = F.P k ∘L X) ∧
      (∀ k, good k (Set.range (σ k))) ∧
      ((∀ k, (e k)† ∘L e k = 1) ∧
        ∀ k, e k ∘L (e k)† = alphabetProjection (C.basis k) (Set.range (σ k))) ∧
      (∀ k (v : ZMod (F.n k) → Fin (F.d k)) (w : ZMod (C.n k) → C.β k),
        (∀ i : ℕ, w i = σ k (v i)) → e k (spinWordBasis (F.n k) (F.d k) v) = C.basis k w) ∧
      (∀ k, C.shift k ∘L e k = e k ∘L F.shift k) ∧
      (∀ k, ‖e (k + 1) ∘L (F.circuit k).op - (C.circuit k).op ∘L e k‖ ≤ ε k) ∧
      (∀ I J h b k, F.lift I J h b k = (e k)† ∘L C.lift I J h b k ∘L e k) ∧
      (∀ k (I : ProperArc) (O : C.𝒟 k →L[ℂ] C.𝒟 k),
        (∃ (j : ZMod (C.n k)) (r : ℕ) (hr : 0 < r) (hrn : r < C.n k),
          (cellArc (C.n k) r j hr hrn).CompactlyInside I ∧
            IsBinSupportedOn (C.basis k) (cyclicArc (C.n k) r j : Set (ZMod (C.n k))) O) →
        ∃ (j : ZMod (F.n k)) (r : ℕ) (hr : 0 < r) (hrn : r < F.n k),
          (cellArc (F.n k) r j hr hrn).CompactlyInside I ∧
            IsBinSupportedOn (spinWordBasis (F.n k) (F.d k))
              (cyclicArc (F.n k) r j : Set (ZMod (F.n k))) ((e k)† ∘L O ∘L e k)) ∧
      Tendsto (fun k ↦ ‖e k ∘L F.T k - C.code k ∘L F.P k‖) atTop (𝓝 0) := by
  obtain ⟨r, hr, hband, hnest, hPlim⟩ :=
    exists_energy_bands hX.nonneg hX.le_one hX.injective hX.extendedTraceNorm_rpow_ne_top
  let P k := energyBand X (r k)
  have hproj k : IsStarProjection (P k) := (hband k).1
  have hPv k : P k A.vacuum = A.vacuum :=
    energyBand_apply_of_fixed X hX.nonneg _ (hr k).2.1 (hr k).2.2 _ hX.apply_vacuum
  have hRP k x : (R x : H →L[ℂ] H) ∘L P k = P k ∘L (R x : H →L[ℂ] H) :=
    comp_energyBand_comm X (r k) (R x) (hX.rotation_comp x)
  -- the alphabets also catch the bands of the vacuum
  obtain ⟨d, σ, e, L, hgd, he, heQ, hev, hL⟩ := exists_alphabet_refinements C hε
    (fun k G ↦ ‖(1 - alphabetProjection (C.basis k) G) ∘L C.code k ∘L P k‖ ≤ ε k ∧ good k G)
    (fun k G hG hcover ↦ by
      have := (hband k).2
      exact (eventually_alphabet_cutoff (C.basis k) (C.code k) (P k) (hε k) hG hcover).and
        (hgood k G hG hcover))
  have hd k : 0 < d k := alphabet_card_pos (C.basis k) (C.adjoint_comp_code k) (hPv k)
    hX.norm_vacuum (σ k) (hε1 k) (hgd k).1
  choose S hS using fun k ↦ exists_spin_shift (C.n k) (d k)
  have hSe k : C.shift k ∘L e k = e k ∘L S k :=
    shift_comp_chart (C.basis k) (σ k) (e k) (hev k) (C.shift k) (C.isBinShift k) (S k) (hS k)
  obtain ⟨T, hT, hST, hsum, herr⟩ := exists_finite_encodings (fun k ↦ (hε k).le) hε1 hεs he
    (fun k ↦ (C.isBinShift k).mem_unitary) (fun k ↦ (hS k).mem_unitary) hSe
    (fun k ↦ norm_le_one_of_adjoint_comp_self (C.circuit k).adjoint_comp_op) hL
    C.adjoint_comp_code (fun k ↦ (R (1 / C.n k)).property) C.shift_comp_code C.summable hproj hnest
    (fun k ↦ hRP k _) (fun k ↦ by rw [heQ k]; exact (hgd k).1)
  let a' k := -Real.log (r k) + a k
  have hlog k : 0 ≤ -Real.log (r k) := neg_nonneg.mpr (Real.log_nonpos (hr k).1.le (hr k).2.1)
  have ha' k : 0 ≤ a' k := add_nonneg (hlog k) (ha k)
  let c (k : ℕ) := (2 + (C.n k : ℝ) * (d k : ℝ) + a' k) ^ 2
  have hc k := penalty_bounds (n := C.n k) (hd k) (ha' k)
  choose E hE0 hEc hSE hheat htime using fun k ↦ exists_encoded_energy hX.nonneg hX.le_one
    hX.injective (hr k).1 (hr k).2.1 (hr k).2.2 (hproj k) (hT k) (hS k).mem_unitary
    (R (1 / C.n k)).property (hST k) (hX.rotation_comp _)
    ((le_add_of_nonneg_right (ha k)).trans (hc k).1 : -Real.log (r k) ≤ c k)
  have hsupport k (I : ProperArc) (O : C.𝒟 k →L[ℂ] C.𝒟 k) :
      (∃ (j : ZMod (C.n k)) (r : ℕ) (hr : 0 < r) (hrn : r < C.n k),
        (cellArc (C.n k) r j hr hrn).CompactlyInside I ∧
          IsBinSupportedOn (C.basis k) (cyclicArc (C.n k) r j : Set (ZMod (C.n k))) O) →
      ∃ (j : ZMod (C.n k)) (r : ℕ) (hr : 0 < r) (hrn : r < C.n k),
        (cellArc (C.n k) r j hr hrn).CompactlyInside I ∧
          IsBinSupportedOn (spinWordBasis (C.n k) (d k))
            (cyclicArc (C.n k) r j : Set (ZMod (C.n k))) ((e k)† ∘L O ∘L e k) := by
    rintro ⟨j, s, hs, hsn, hI, hO⟩
    exact ⟨j, s, hs, hsn, hI,
      isBinSupportedOn_chart_compression (C.basis k) (σ k) (e k) (hev k) _ _ hO⟩
  let F : FiniteSpinTower A R X := {
    n := C.n
    neZero := C.neZero
    n_succ := C.n_succ
    d := d
    d_pos := hd
    P := P
    isStarProjection := hproj
    P_succ_comp := hnest
    tendsto_P := hPlim
    P_vacuum := hPv
    T := T
    adjoint_comp_T := hT
    shift := S
    isBinShift := hS
    shift_comp_T := hST
    K := E
    c := c
    K_nonneg := hE0
    K_le := hEc
    shift_comp_K := hSE
    exp_neg_K := hheat
    exp_K_comp_T := htime
    tendsto_complement t ht :=
      tendsto_pow_mul_exp_neg_spinEnergy C.n d (tendsto_bins C) hd a' ha' t ht
    depth := C.depth
    width := C.width
    circuit := L
    summable := hsum
    lift I J h b k := (e k)† ∘L C.lift I J h b k ∘L e k
    eventually_isBinSupportedOn I J h b := by
      filter_upwards [C.eventually_isBinSupportedOn I J h b] with k hk
      exact hsupport k J _ hk
    norm_lift_le I J h b k :=
      (adjoint_compression_and_norm_le _ (he k) _).2.trans (C.norm_lift_le I J h b k)
    adjoint_lift I J h b k := by
      rw [(adjoint_compression_and_norm_le _ (he k) _).1, C.adjoint_lift]
    tendsto_lift I J h b ξ :=
      tendsto_norm_compression_comp_sub e he C.code
        (fun k ↦ norm_le_one_of_adjoint_comp_self (C.adjoint_comp_code k)) P hPlim T herr b
        (C.lift I J h b) _ (C.norm_lift_le I J h b) (C.tendsto_lift I J h b) ξ
  }
  refine ⟨F, σ, e, ⟨rfl, rfl, rfl⟩,
    ⟨fun k ↦ (le_add_of_nonneg_left (hlog k)).trans (hc k).1, fun k ↦ (hc k).2⟩,
    ⟨hRP, fun k ↦ comp_energyBand_comm X (r k) X rfl⟩, fun k ↦ (hgd k).2, ⟨he, heQ⟩,
    fun k v w hw ↦ ?_, hSe, hL, fun _ _ _ _ _ ↦ rfl, hsupport, herr⟩
  have hwv : w = σ k ∘ v := by
    funext i
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective i
    exact hw m
  rw [hwv]
  exact hev k v

end CftAnyons
