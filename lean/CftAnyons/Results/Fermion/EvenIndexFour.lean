/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FiniteIndex
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.HalfParity
import CftAnyons.Results.Nets.ExpectationBasis
import CftAnyons.Results.Nets.IndexLowerBound
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The constant of an inclusion of even algebras is at most one quarter

Let `q` and `w` be the products of two fields, one from each of `V₁`, `V₂` and one from each of
`V₃`, `V₄`, and let `z` be the half parity that separates `V₃` from `V₄`. An expectation of `M` onto
`N` vanishes on `q`, because `q` normalises `N` and anticommutes with the half parity of `V₁` and
`V₂`. It vanishes on the elements of `M` that anticommute with `w`, because it is unique, hence
invariant under conjugation by `w`. So the four unitaries `1`, `q`, `z`, `z q` of `M` are orthogonal
for the expectation, and this bounds its constant by `1/4`.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

section expectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

omit [CompleteSpace H] in
/-- An operator equal to its negative is zero. -/
private theorem eq_zero_of_eq_neg {x : H →L[ℂ] H} (h : x = -x) : x = 0 := by
  have h₂ : (2 : ℂ) • x = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

/-- An expectation of `M` onto `N` after the conjugation by a unitary that commutes with `N` and
normalises `M` is an expectation of `M` onto `N`. -/
private theorem IsNormalExpectation.comp_conj (hE : IsNormalExpectation N M E) {w : H →L[ℂ] H}
    (hw : w ∈ unitary (H →L[ℂ] H)) (hwN : w ∈ N.commutant)
    (hwM : ∀ x ∈ M, w * x * star w ∈ M) :
    IsNormalExpectation N M (fun x ↦ E (w * x * star w)) := by
  have hc (b) (hb : b ∈ N) : w * b = b * w := (VonNeumannAlgebra.mem_commutant_iff.mp hwN b hb).symm
  have hc' (b) (hb : b ∈ N) : b * star w = star w * b :=
    VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hwN) b hb
  have hw₁ : w * star w = 1 := Unitary.mul_star_self_of_mem hw
  refine
    { le := hE.le
      mem x hx := hE.mem _ (hwM x hx)
      map_add x hx y hy := by rw [mul_add, add_mul, hE.map_add _ (hwM x hx) _ (hwM y hy)]
      map_smul z x hx := by rw [mul_smul_comm, smul_mul_assoc, hE.map_smul z _ (hwM x hx)]
      map_star x hx := by
        rw [← hE.map_star _ (hwM x hx), star_mul, star_mul, star_star, mul_assoc]
      nonneg x hx h := hE.nonneg _ (hwM x hx) (star_right_conjugate_nonneg h w)
      of_mem b hb := by rw [hc b hb, mul_assoc, hw₁, mul_one, hE.of_mem b hb]
      bimodule b hb x hx d hd := ?_
      normal := ?_ }
  · have : w * (b * x * d) * star w = b * (w * x * star w) * d := by
      calc w * (b * x * d) * star w = (w * b) * x * (d * star w) := by simp only [mul_assoc]
        _ = _ := by rw [hc b hb, hc' d hd]; simp only [mul_assoc]
    rw [this, hE.bimodule b hb _ (hwM x hx) d hd]
  · refine hE.normal.comp ((IsNormalOn.id (M : Set (H →L[ℂ] H))).mul w (star w))
      fun r ↦ ⟨r, fun x hx hr ↦ ⟨hwM x hx, ?_⟩⟩
    rwa [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hw),
      CStarRing.norm_mem_unitary_mul _ hw]

/-- An expectation of `M` onto `N` with trivial relative commutant vanishes on a unitary `q` of `M`
that normalises `N` and anticommutes with an involution of the commutant of `N`. -/
private theorem IsNormalExpectation.eq_zero_of_normalizer (hE : IsNormalExpectation N M E)
    (hirr : ∀ x ∈ M, (∀ b ∈ N, Commute x b) → ∃ z : ℂ, x = z • 1) {q v : H →L[ℂ] H}
    (hq : q ∈ unitary (H →L[ℂ] H)) (hqM : q ∈ M)
    (hqN : ∀ x ∈ N.commutant, q * x * star q ∈ N.commutant) (hv : v ∈ N.commutant)
    (hv₂ : v * v = 1) (hvq : v * q = -(q * v)) : E q = 0 := by
  have hq₁ : star q * q = 1 := Unitary.star_mul_self_of_mem hq
  have hq₂ : q * star q = 1 := Unitary.mul_star_self_of_mem hq
  have hT := hE.mem q hqM
  -- `q* N q ⊆ N`
  have hconj (b) (hb : b ∈ N) : star q * b * q ∈ N := by
    rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro x hx
    have h := VonNeumannAlgebra.mem_commutant_iff.mp (hqN x hx) b hb
    calc x * (star q * b * q) = star q * q * x * star q * b * q := by
          rw [hq₁, one_mul]; simp only [mul_assoc]
      _ = star q * ((q * x * star q) * b) * q := by simp only [mul_assoc]
      _ = star q * b * q * x * (star q * q) := by rw [← h]; simp only [mul_assoc]
      _ = star q * b * q * x := by rw [hq₁, mul_one]
  -- so `E q * q*` commutes with `N`
  obtain ⟨z, hz⟩ := hirr (E q * star q) (mul_mem (hE.le hT) (star_mem hqM)) fun b hb ↦ by
    have h₁ : E (b * q) = b * E q := by simpa using hE.bimodule b hb q hqM 1 (one_mem N)
    have h₂ : E (q * (star q * b * q)) = E q * (star q * b * q) := by
      simpa using hE.bimodule 1 (one_mem N) q hqM _ (hconj b hb)
    have h₃ : q * (star q * b * q) = b * q := by
      rw [← mul_assoc, ← mul_assoc, hq₂, one_mul]
    rw [h₃, h₁] at h₂
    calc E q * star q * b = E q * (star q * b * q) * star q := by
          simp only [mul_assoc, hq₂, mul_one]
      _ = b * (E q * star q) := by rw [← h₂, mul_assoc]
  have hTq : E q = z • q := by
    calc E q = E q * star q * q := by rw [mul_assoc, hq₁, mul_one]
      _ = z • q := by rw [hz, smul_mul_assoc, one_mul]
  -- `E q` commutes and anticommutes with `v`
  have h₁ : E q * v = v * E q := VonNeumannAlgebra.mem_commutant_iff.mp hv _ hT
  have h₂ : E q * v = 0 := by
    refine eq_zero_of_eq_neg ?_
    nth_rw 1 [h₁]
    rw [hTq, mul_smul_comm, hvq, smul_neg, smul_mul_assoc]
  rw [← mul_one (E q), ← hv₂, ← mul_assoc, h₂, zero_mul]

end expectation

/-- An operator lies in the commutant of two algebras if it lies in both commutants. -/
private theorem mem_iff_of_coe_eq_centralizer_union {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B M : VonNeumannAlgebra H}
    (hM : (M : Set (H →L[ℂ] H)) = Set.centralizer (A ∪ B : Set (H →L[ℂ] H))) {x : H →L[ℂ] H} :
    x ∈ M ↔ x ∈ A.commutant ∧ x ∈ B.commutant := by
  rw [← SetLike.mem_coe, hM, Set.centralizer_union, ← VonNeumannAlgebra.coe_commutant,
    ← VonNeumannAlgebra.coe_commutant]
  rfl

/-- An operator lies in the commutant of the even algebra if it commutes with the generators. -/
private theorem mem_commutant_of_commute {h F H : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F}
    (hj : IsEvenPart c Ω j) {V : Set h} {T : H →L[ℂ] H}
    (hT : ∀ f ∈ V, ∀ g ∈ V, Commute T
      (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap)) :
    T ∈ (evenAlgebra c j V).commutant := by
  have hr := hj.apply_mem_range hc
  refine (mem_evenAlgebra_commutant_iff hc hr V T).mpr fun f hf g hg x ↦ ?_
  rw [← apply_adjoint_generator hr f g (T x)]
  exact congrArg j (DFunLike.congr_fun (hT f hf g hg).eq x).symm

/-- **The constant 1/4 is optimal.** Let the sets `V₁`, `V₂` and the sets `V₃`, `V₄` be separated by
real-linear isometries of `h` onto `h ⊕ h` with square summable defect, and let `V₁ ∪ V₂` be real
orthogonal to `V₃ ∪ V₄`. Let `N` be generated by the even algebras of `V₁` and `V₂`, and `M` the
common commutant of those of `V₃` and `V₄`. If only the scalars of `M` commute with `N`, and `N`
contains countably many isometries with orthogonal ranges on a separable space, then every normal
conditional expectation of `M` onto `N` with `t x ≤ E x` for `x ≥ 0` has `t ≤ 1/4`.
`module: even-index-four.bound` -/
theorem IsNormalExpectation.le_inv_four_of_evenAlgebra {h F H : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F}
    (hj : IsEvenPart c Ω j) {V₁ V₂ V₃ V₄ : Set h}
    (horth : ∀ f ∈ V₁ ∪ V₂, ∀ g ∈ V₃ ∪ V₄, (inner ℂ f g).re = 0)
    (h₁ : ∃ f ∈ V₁, ‖f‖ = 1) (h₂ : ∃ f ∈ V₂, ‖f‖ = 1) (h₃ : ∃ f ∈ V₃, ‖f‖ = 1)
    (h₄ : ∃ f ∈ V₄, ‖f‖ = 1) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h))
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2)
    (hR₁ : ∀ f ∈ V₁, (R f).fst = 0) (hR₂ : ∀ f ∈ V₂, (R f).snd = 0)
    (R' : h ≃ₗᵢ[ℝ] WithLp 2 (h × h))
    (hR' : Summable fun i ↦ ‖R' (e i) + Complex.I • R' (Complex.I • e i)‖ ^ 2)
    (hR₃ : ∀ f ∈ V₃, (R' f).fst = 0) (hR₄ : ∀ f ∈ V₄, (R' f).snd = 0)
    {N M : VonNeumannAlgebra H} (hN : (N : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
      (evenAlgebra c j V₁ ∪ evenAlgebra c j V₂ : Set (H →L[ℂ] H))))
    (hM : (M : Set (H →L[ℂ] H)) = Set.centralizer
      (evenAlgebra c j V₃ ∪ evenAlgebra c j V₄ : Set (H →L[ℂ] H)))
    (hirr : ∀ x ∈ M, (∀ b ∈ N, Commute x b) → ∃ z : ℂ, x = z • 1)
    {s : ℕ → H →L[ℂ] H} (hs : ∀ n, s n ∈ N)
    (hss : ∀ m n, star (s m) * s n = if m = n then 1 else 0)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {t : ℝ}
    (hb : ∀ x ∈ M, 0 ≤ x → t • x ≤ E x) : t ≤ 4⁻¹ := by
  obtain ⟨f₁, hf₁, hn₁⟩ := h₁
  obtain ⟨f₂, hf₂, hn₂⟩ := h₂
  obtain ⟨f₃, hf₃, hn₃⟩ := h₃
  obtain ⟨f₄, hf₄, hn₄⟩ := h₄
  have : Nontrivial H := by
    obtain ⟨ω, hω⟩ := hj.vacuum_mem_range
    refine ⟨ω, 0, fun h ↦ ?_⟩
    simpa [← hω, h] using hc.norm_vacuum
  rcases le_or_gt t 0 with ht | ht
  · exact ht.trans (by norm_num)
  have hN' : (N.commutant : Set (H →L[ℂ] H)) = Set.centralizer
      (evenAlgebra c j V₁ ∪ evenAlgebra c j V₂ : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_commutant, hN, Set.centralizer_centralizer_centralizer]
  have hmN {x} := mem_iff_of_coe_eq_centralizer_union (x := x) hN'
  have hmM {x} := mem_iff_of_coe_eq_centralizer_union (x := x) hM
  -- the isometries separate the sets, so these are real orthogonal
  have hsep (S : h ≃ₗᵢ[ℝ] WithLp 2 (h × h)) {V W : Set h} (hV : ∀ f ∈ V, (S f).fst = 0)
      (hW : ∀ f ∈ W, (S f).snd = 0) (f) (hf : f ∈ V) (g) (hg : g ∈ W) : (inner ℂ f g).re = 0 := by
    have h : (inner ℂ f g).re = (inner ℂ (S f) (S g)).re := by
      have h₀ := re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ)
        f g
      have h₁ := re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ)
        (S f) (S g)
      rw [← S.map_add f g, S.norm_map, S.norm_map, S.norm_map] at h₁
      exact h₀.trans h₁.symm
    rw [h, WithLp.prod_inner_apply]
    simp [hV f hf, hW g hg]
  -- the two products of fields and the two half parities
  set q := adjoint j.toContinuousLinearMap ∘L (c f₁ * c f₂) ∘L j.toContinuousLinearMap with hq
  set w := adjoint j.toContinuousLinearMap ∘L (c f₃ * c f₄) ∘L j.toContinuousLinearMap with hw
  obtain ⟨hqu, hq₁, hq₂⟩ := hc.conj_mem_evenAlgebra_commutant hj (hsep R hR₁ hR₂) hf₁ hf₂ hn₁ hn₂ hq
  obtain ⟨hwu, hw₁, hw₂⟩ :=
    hc.conj_mem_evenAlgebra_commutant hj (hsep R' hR₃ hR₄) hf₃ hf₄ hn₃ hn₄ hw
  obtain ⟨v, -, hv₂, hvl, hvr, hva⟩ := hc.exists_halfParity hj R e hR
  obtain ⟨z, hzs, hz₂, hzl, hzr, hza⟩ := hc.exists_halfParity hj R' e hR'
  have hvN : v ∈ N.commutant := hmN.mpr
    ⟨mem_commutant_of_commute hc hj fun f hf g hg ↦ hvl f g (hR₁ f hf) (hR₁ g hg),
      mem_commutant_of_commute hc hj fun f hf g hg ↦ hvr f g (hR₂ f hf) (hR₂ g hg)⟩
  have hzM : z ∈ M := hmM.mpr
    ⟨mem_commutant_of_commute hc hj fun f hf g hg ↦ hzl f g (hR₃ f hf) (hR₃ g hg),
      mem_commutant_of_commute hc hj fun f hf g hg ↦ hzr f g (hR₄ f hf) (hR₄ g hg)⟩
  -- locality
  have hloc {V W : Set h} (hV : V ⊆ V₁ ∪ V₂) (hW : W ⊆ V₃ ∪ V₄) := evenAlgebra_commute hc
    (hj.apply_mem_range hc) (V := V) (W := W) fun f hf g hg ↦ horth f (hV hf) g (hW hg)
  have hqA : q ∈ evenAlgebra c j (V₁ ∪ V₂) := generator_mem_evenAlgebra c j (.inl hf₁) (.inr hf₂)
  have hwA : w ∈ evenAlgebra c j (V₃ ∪ V₄) := generator_mem_evenAlgebra c j (.inl hf₃) (.inr hf₄)
  have hqM : q ∈ M := by
    simp only [hmM, VonNeumannAlgebra.mem_commutant_iff]
    exact ⟨fun b hb ↦ (hloc subset_rfl Set.subset_union_left q hqA b hb).symm.eq,
      fun b hb ↦ (hloc subset_rfl Set.subset_union_right q hqA b hb).symm.eq⟩
  have hwN : w ∈ N.commutant := by
    simp only [hmN, VonNeumannAlgebra.mem_commutant_iff]
    exact ⟨fun b hb ↦ (hloc Set.subset_union_left subset_rfl b hb w hwA).eq,
      fun b hb ↦ (hloc Set.subset_union_right subset_rfl b hb w hwA).eq⟩
  have hwq : w * q = q * w := (hloc subset_rfl subset_rfl q hqA w hwA).symm.eq
  have hwq' : w * star q = star q * w :=
    (hloc subset_rfl subset_rfl _ (star_mem hqA) w hwA).symm.eq
  have hwz : w * z = -(z * w) := by rw [hza f₃ f₄ (hR₃ f₃ hf₃) (hR₄ f₄ hf₄), neg_neg]
  have hwM (x) (hx : x ∈ M) : w * x * star w ∈ M :=
    hmM.mpr ⟨hw₁ x (hmM.mp hx).1, hw₂ x (hmM.mp hx).2⟩
  have hEq : E q = 0 := hE.eq_zero_of_normalizer hirr hqu hqM
    (fun x hx ↦ hmN.mpr ⟨hq₁ x (hmN.mp hx).1, hq₂ x (hmN.mp hx).2⟩) hvN hv₂
    (hva f₁ f₂ (hR₁ f₁ hf₁) (hR₂ f₂ hf₂))
  -- by uniqueness `E` is invariant under the conjugation by `w`
  obtain ⟨m, hm⟩ := hE.exists_basis ht hb hs hss
  have hanti (x) (hx : x ∈ M) (hwx : w * x = -(x * w)) : E x = 0 := by
    have h : E (w * x * star w) = E x :=
      hE.eqOn_of_basis hm hirr (hE.comp_conj hwu hwN hwM) hx
    rw [hwx, neg_mul, mul_assoc, Unitary.mul_star_self_of_mem hwu, mul_one, ← neg_one_smul ℂ x,
      hE.map_smul _ x hx, neg_one_smul] at h
    exact eq_zero_of_eq_neg h.symm
  have hqM' := star_mem hqM
  have hz0 : E z = 0 := hanti z hzM hwz
  have hzq0 : E (z * q) = 0 := hanti _ (mul_mem hzM hqM) <| by
    rw [← mul_assoc, hwz, neg_mul, mul_assoc, hwq, mul_assoc]
  have hqz0 : E (star q * z) = 0 := hanti _ (mul_mem hqM' hzM) <| by
    rw [← mul_assoc, hwq', mul_assoc, hwz, mul_neg, mul_assoc]
  have hqzq0 : E (star q * (z * q)) = 0 := hanti _ (mul_mem hqM' (mul_mem hzM hqM)) <| by
    rw [← mul_assoc, hwq', mul_assoc, ← mul_assoc w, hwz, neg_mul, mul_neg, mul_assoc z, hwq]
    simp only [mul_assoc]
  have hzz (x) : z * (z * x) = x := by rw [← mul_assoc, hz₂, one_mul]
  have hzu : z ∈ unitary (H →L[ℂ] H) := by simp [Unitary.mem_iff, hzs, hz₂]
  let u : Fin 4 → H →L[ℂ] H := ![1, q, z, z * q]
  have huM (i) : u i ∈ M := by
    fin_cases i
    exacts [one_mem M, hqM, hzM, mul_mem hzM hqM]
  have hlt (i k) (hik : i < k) : E (star (u i) * u k) = 0 := by
    fin_cases i <;> fin_cases k <;> first
      | exact absurd hik (by decide)
      | simp [u, hzs, hzz, hEq, hz0, hzq0, hqz0, hqzq0]
  have h := hE.card_mul_le_one hb (u := u) (s := fun i ↦ s i) huM
    (fun i ↦ by
      fin_cases i
      exacts [one_mem _, hqu, hzu, mul_mem hzu hqu])
    (fun i k hik ↦ by
      rcases lt_or_gt_of_ne hik with hik | hik
      · exact hlt i k hik
      · rw [← star_star (u k), ← star_mul, hE.map_star _ (mul_mem (star_mem (huM k)) (huM i)),
          hlt k i hik, star_zero])
    (fun i ↦ hs i) (fun i ↦ by simp [hss]) fun i k hik ↦ by simp [hss, Fin.val_inj, hik]
  rw [Fintype.card_fin] at h
  push_cast at h
  linarith

end CftAnyons
