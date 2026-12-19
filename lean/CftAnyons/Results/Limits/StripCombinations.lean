/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.StripCommutators
public import CftAnyons.ForMathlib.CommutatorCriterion

/-! # Essential self-adjointness of finite combinations of limit generators and currents -/

@[expose] public section

open Filter Finset ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons.StripSystem

variable {ι : Type*} {l : Filter ι} [l.NeBot] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {κ : Type*} [Zero κ] {R : ℕ} (M : StripSystem l H 𝓗 κ R)

local notation "Q" => logResolvent (M.X 0)
local notation "E" => smoothDomain (M.X 0)

private theorem resolvent_spec : Function.Injective Q ∧ 0 ≤ Q :=
  let ⟨hi, h0, h1, _⟩ := M.injective_limit 0
  let h := StripGeneratorCalculus.resolvent_properties h0 h1 hi
  ⟨h.1, h.2.1⟩

private theorem power_graph {s : ℕ} {x w : 𝓗} :
    (x, w) ∈ (generatorPower (M.X 0) s).graph ↔ (Q ^ s) w = x := by
  rw [generatorPower_graph M.resolvent_spec.1]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨he, rfl⟩ := Prod.mk.inj hv
    exact he
  · intro h
    exact ⟨w, Prod.ext h rfl⟩

private theorem preimage_smooth {u : 𝓗} (hu : Q u ∈ E) : u ∈ E := by
  apply mem_smoothDomain.mpr
  intro s
  have h := smoothDomain_le_powerDomain _ (s + 1) hu
  rw [powerDomain_succ, Submodule.mem_map] at h
  obtain ⟨v, hv, he⟩ := h
  exact M.resolvent_spec.1 he ▸ hv

private noncomputable def smoothPower : Module.End ℂ E := by
  let P := generatorPower (M.X 0) 1
  have hE : E ≤ P.domain := by simpa [P] using smoothDomain_le_powerDomain (M.X 0) 1
  let b := P.toFun.comp (Submodule.inclusion hE)
  refine b.codRestrict E fun x ↦ M.preimage_smooth ?_
  have h : ((x : 𝓗), b x) ∈ P.graph := P.mem_graph ⟨x, hE x.prop⟩
  have he : Q (b x) = (x : 𝓗) := by simpa only [pow_one] using M.power_graph.mp h
  exact he.symm ▸ x.prop

private theorem smoothPower_graph (s : ℕ) (x : E) :
    ((x : 𝓗), (↑((M.smoothPower ^ s) x) : 𝓗)) ∈ (generatorPower (M.X 0) s).graph := by
  apply M.power_graph.mpr
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    have step (y : E) : Q (M.smoothPower y : 𝓗) = (y : 𝓗) := by
      have hy : ((y : 𝓗), (M.smoothPower y : 𝓗)) ∈ (generatorPower (M.X 0) 1).graph :=
        (generatorPower (M.X 0) 1).mem_graph ⟨y, by
          rw [generatorPower_domain]
          exact smoothDomain_le_powerDomain _ 1 y.prop⟩
      simpa only [pow_one] using M.power_graph.mp hy
    rw [pow_succ Q, pow_succ' M.smoothPower, mul_apply_eq_comp, mul_apply_eq_comp, step, ih]

private noncomputable def generatorOnSmooth (p : κ) : E →ₗ[ℂ] 𝓗 :=
  (stripGenerator (M.X p)).toFun.comp (Submodule.inclusion
    ((smoothDomain_le_powerDomain _ 1).trans (M.injective_limit p).2.2.2.1))

private theorem generatorOnSmooth_graph (p : κ) (x : E) :
    ((x : 𝓗), M.generatorOnSmooth p x) ∈ (stripGenerator (M.X p)).graph :=
  (stripGenerator (M.X p)).mem_graph ⟨x,
    (M.injective_limit p).2.2.2.1 (smoothDomain_le_powerDomain _ 1 x.prop)⟩

private theorem generatorOnSmooth_symmetric (p : κ) (x y : E) :
    ⟪M.generatorOnSmooth p x, (y : 𝓗)⟫_ℂ = ⟪(x : 𝓗), M.generatorOnSmooth p y⟫_ℂ := by
  obtain ⟨hi, h0, h1, _⟩ := M.injective_limit p
  have hA := (stripGenerator_isSelfAdjoint _ h0 h1 hi).2.2.2.2.1
  have h := (stripGenerator (M.X p)).adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
  exact h ⟨x, (M.injective_limit p).2.2.2.1 (smoothDomain_le_powerDomain _ 1 x.prop)⟩
    ⟨y, (M.injective_limit p).2.2.2.1 (smoothDomain_le_powerDomain _ 1 y.prop)⟩

private theorem powered_mem (hR : 1 ≤ R) (p : κ) (s : ℕ) (hs : s ≤ R) (x : E) :
    M.generatorOnSmooth p x ∈ (generatorPower (M.X 0) s).domain := by
  obtain ⟨a, w, ha, hw, _⟩ :=
    M.norm_pow_limitGenerator_le hR p s hs (M.smoothPower_graph (s + 1) x)
  rw [(stripGenerator (M.X p)).mem_graph_snd_inj (M.generatorOnSmooth_graph p x) ha rfl]
  obtain ⟨u, hu, _⟩ := (LinearPMap.mem_graph_iff _).1 hw
  have hu' : (u : 𝓗) = a := hu
  exact hu' ▸ u.prop

private noncomputable def powered (hR : 1 ≤ R) (p : κ) (s : ℕ) (hs : s ≤ R) :
    E →ₗ[ℂ] 𝓗 :=
  (generatorPower (M.X 0) s).toFun.comp ((M.generatorOnSmooth p).codRestrict _
    (M.powered_mem hR p s hs))

private theorem powered_graph (hR : 1 ≤ R) (p : κ) (s : ℕ) (hs : s ≤ R) (x : E) :
    (M.generatorOnSmooth p x, M.powered hR p s hs x) ∈ (generatorPower (M.X 0) s).graph :=
  (generatorPower (M.X 0) s).mem_graph ⟨_, M.powered_mem hR p s hs x⟩

private theorem powered_zero (hR : 1 ≤ R) (p : κ) (x : E) :
    M.powered hR p 0 (Nat.zero_le R) x = M.generatorOnSmooth p x := by
  simpa only [pow_zero, one_apply_eq_self] using
    M.power_graph.mp (M.powered_graph hR p 0 (Nat.zero_le R) x)

private theorem resolvent_powered (hR : 1 ≤ R) (p : κ) (s : ℕ) (hs : s + 1 ≤ R) (x : E) :
    Q (M.powered hR p (s + 1) hs x) = M.powered hR p s (by omega) x := by
  apply (generatorPower (M.X 0) s).mem_graph_snd_inj
    (M.power_graph.mpr ?_) (M.powered_graph hR p s (by omega) x) rfl
  rw [← mul_apply_eq_comp, ← pow_succ]
  exact M.power_graph.mp (M.powered_graph hR p (s + 1) hs x)

private theorem ad_bound (hR : 1 ≤ R) (p : κ) (r : ℕ) (hr : r ≤ R) (x : E) :
    ‖∑ j ∈ range (r + 1), ((-1 : ℂ) ^ j * (r.choose j : ℂ)) •
      M.powered hR p (r - j) ((Nat.sub_le _ _).trans hr) ((M.smoothPower ^ j) x)‖ ≤
      M.c r p * ‖(M.smoothPower x : 𝓗)‖ := by
  obtain ⟨v, z, a, w, hv, hg, hn⟩ := M.norm_ad_limitGenerator_le hR p r hr x.prop
  have he := (generatorPower (M.X 0) 1).mem_graph_snd_inj hv (M.smoothPower_graph 1 x) rfl
  rw [pow_one] at he
  have hw (j : ℕ) (hj : j ∈ range (r + 1)) :
      w j = M.powered hR p (r - j) ((Nat.sub_le _ _).trans hr) ((M.smoothPower ^ j) x) := by
    obtain ⟨hz, ha, hw⟩ := hg j (by simpa using hj)
    have hze := (generatorPower (M.X 0) j).mem_graph_snd_inj hz (M.smoothPower_graph j x) rfl
    have hae := (stripGenerator (M.X p)).mem_graph_snd_inj ha
      (M.generatorOnSmooth_graph p ((M.smoothPower ^ j) x)) hze
    exact (generatorPower (M.X 0) (r - j)).mem_graph_snd_inj hw
      (M.powered_graph hR p _ _ ((M.smoothPower ^ j) x)) hae
  rw [he] at hn
  convert hn using 2
  exact sum_congr rfl fun j hj ↦ congrArg (_ • ·) (hw j hj).symm

private structure CoreEstimate where
  value : E →ₗ[ℂ] 𝓗
  next : E →ₗ[ℂ] 𝓗
  preimage : ∀ x, Q (next x) = value x
  symmetric : ∀ x y : E, ⟪value x, (y : 𝓗)⟫_ℂ = ⟪(x : 𝓗), value y⟫_ℂ
  constant : ℝ
  bound : ∀ x, ‖value x‖ + ‖next x - value (M.smoothPower x)‖ ≤
    constant * ‖(M.smoothPower x : 𝓗)‖

private noncomputable def CoreEstimate.sum (F : Finset κ) (β : κ → ℝ)
    (b : κ → CoreEstimate M) : CoreEstimate M where
  value := ∑ p ∈ F, (β p : ℂ) • (b p).value
  next := ∑ p ∈ F, (β p : ℂ) • (b p).next
  preimage x := by simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    (b _).preimage]
  symmetric x y := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, (b _).symmetric]
  constant := ∑ p ∈ F, |β p| * (b p).constant
  bound x := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← sum_sub_distrib, ← smul_sub]
    refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
    rw [← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro p _
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((b p).bound x) (abs_nonneg _)

private noncomputable def CoreEstimate.add (b d : CoreEstimate M) : CoreEstimate M where
  value := b.value + d.value
  next := b.next + d.next
  preimage x := by simp only [LinearMap.add_apply, map_add, b.preimage, d.preimage]
  symmetric x y := by simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
    b.symmetric, d.symmetric]
  constant := b.constant + d.constant
  bound x := by
    simp only [LinearMap.add_apply, add_sub_add_comm, add_mul]
    have h := add_le_add (norm_add_le (b.value x) (d.value x))
      (norm_add_le (b.next x - b.value (M.smoothPower x)) (d.next x - d.value (M.smoothPower x)))
    exact h.trans (by rw [add_add_add_comm]; exact add_le_add (b.bound x) (d.bound x))

private theorem CoreEstimate.closure (b : CoreEstimate M) :
    let B : 𝓗 →ₗ.[ℂ] 𝓗 := ⟨E, b.value⟩
    IsSelfAdjoint B.closure ∧ powerDomain (M.X 0) 1 ≤ B.closure.domain := by
  let B : 𝓗 →ₗ.[ℂ] 𝓗 := ⟨E, b.value⟩
  have hP (x : 𝓗) (hx : Q x ∈ B.domain) : x ∈ B.domain := M.preimage_smooth hx
  have hcore (y : 𝓗) (ε : ℝ) (hε : 0 < ε) : ∃ x, Q x ∈ B.domain ∧ ‖x - y‖ < ε := by
    obtain ⟨hi, h0, h1, _⟩ := M.injective_limit 0
    have hc := powerDomain_core (M.X 0) h0 h1 hi 1 1 zero_lt_one
    obtain ⟨ξ, x, hx, hn⟩ := hc.2.2.1 y ε hε
    refine ⟨x, hc.1 ⟨ξ, ?_⟩, hn⟩
    change (M.X 0 ^ (1 : ℝ)) ξ = Q x
    simpa only [pow_one] using hx
  have hres (δ : ℝ) (_ : 0 < δ) (x : 𝓗) (hx : x ∈ B.domain) :
      (Ring.inverse (Q + δ • 1) * Q) x ∈ B.domain := by
    have hc : Commute (Q + δ • 1) Q :=
      (Commute.refl Q).add_left ((Commute.one_left Q).smul_left δ)
    have hci : Commute (Ring.inverse (Q + δ • 1)) Q := by
      by_cases h : IsUnit (Q + δ • 1)
      · obtain ⟨u, hu⟩ := h
        rw [← hu, Ring.inverse_unit]
        exact Commute.units_inv_left (hu ▸ hc : Commute (↑u) Q)
      · rw [Ring.inverse_non_unit _ h]
        exact Commute.zero_left _
    apply mem_smoothDomain.mpr
    intro s
    obtain ⟨w, hw⟩ := mem_powerDomain.mp (smoothDomain_le_powerDomain _ s hx)
    refine mem_powerDomain.mpr ⟨(Ring.inverse (Q + δ • 1) * Q) w, ?_⟩
    rw [← mul_apply_eq_comp, ((hci.mul_left (Commute.refl Q)).pow_right s).symm.eq,
      mul_apply_eq_comp, hw]
  have hbound (x : 𝓗) (hx : Q x ∈ B.domain) (v : 𝓗) (hv : Q v = B ⟨Q x, hx⟩) :
      ‖B ⟨Q x, hx⟩‖ + ‖v - B ⟨x, hP x hx⟩‖ ≤ b.constant * ‖x‖ := by
    let y : E := ⟨Q x, hx⟩
    have he : M.smoothPower y = ⟨x, hP x hx⟩ := by
      apply Subtype.ext
      apply M.resolvent_spec.1
      simpa only [pow_one] using M.power_graph.mp (M.smoothPower_graph 1 y)
    have he' : b.next y = v := M.resolvent_spec.1 ((b.preimage y).trans hv.symm)
    change ‖b.value y‖ + ‖v - b.value ⟨x, hP x hx⟩‖ ≤ b.constant * ‖x‖
    simpa only [he, he'] using b.bound y
  have hQ : B.domain ≤ LinearMap.range (Q).toLinearMap := by
    simpa only [powerDomain, pow_one] using smoothDomain_le_powerDomain (M.X 0) 1
  obtain ⟨hs, hd, _⟩ := CftAnyons.LinearPMap.isSelfAdjoint_closure_of_commutator_bound Q
    M.resolvent_spec.2 M.resolvent_spec.1 B hcore hQ hP hres b.symmetric
    (fun x ↦ ⟨b.next x, b.preimage x⟩) b.constant hbound
  exact ⟨hs, by simpa only [powerDomain, pow_one] using hd⟩

private noncomputable def generatorEstimate (hR : 1 ≤ R) (p : κ) : CoreEstimate M where
  value := M.generatorOnSmooth p
  next := M.powered hR p 1 hR
  preimage x := by rw [M.resolvent_powered hR p 0 hR, M.powered_zero]
  symmetric := M.generatorOnSmooth_symmetric p
  constant := M.c 0 p + M.c 1 p
  bound x := by
    have h₀ := M.ad_bound hR p 0 (Nat.zero_le R) x
    have h₁ := M.ad_bound hR p 1 hR x
    norm_num [Finset.sum_range_succ, M.powered_zero] at h₀
    norm_num [Finset.sum_range_succ, M.powered_zero, sub_eq_add_neg] at h₁
    rw [add_mul]
    exact add_le_add h₀ (by simpa only [sub_eq_add_neg] using h₁)

private noncomputable def currentEstimate (hR : 2 ≤ R) (p : κ) : CoreEstimate M where
  value := Complex.I • (M.powered (by omega) p 1 (by omega) -
    (M.generatorOnSmooth p).comp M.smoothPower)
  next := Complex.I • (M.powered (by omega) p 2 hR -
    (M.powered (by omega) p 1 (by omega)).comp M.smoothPower)
  preimage x := by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
      M.resolvent_powered (by omega : 1 ≤ R) p 1 hR,
      M.resolvent_powered (by omega : 1 ≤ R) p 0 (by omega : 1 ≤ R), M.powered_zero]
  symmetric x y := by
    let a := M.generatorOnSmooth p
    let d := M.powered (by omega) p 1 (by omega)
    let P := M.smoothPower
    have hQx : Q (P x : 𝓗) = (x : 𝓗) := by
      simpa only [pow_one] using M.power_graph.mp (M.smoothPower_graph 1 x)
    have hQy : Q (P y : 𝓗) = (y : 𝓗) := by
      simpa only [pow_one] using M.power_graph.mp (M.smoothPower_graph 1 y)
    have hda (z : E) : Q (d z) = a z := by
      have h := M.resolvent_powered (by omega : 1 ≤ R) p 0 (by omega : 1 ≤ R) z
      rwa [M.powered_zero] at h
    have hQ := IsSelfAdjoint.of_nonneg M.resolvent_spec.2
    have h₁ : ⟪d x, (y : 𝓗)⟫_ℂ = ⟪(x : 𝓗), a (P y)⟫_ℂ := calc
      _ = ⟪a x, (P y : 𝓗)⟫_ℂ := by
        rw [← hQy, ← hda x]
        exact (hQ.isSymmetric _ _).symm
      _ = _ := M.generatorOnSmooth_symmetric p x (P y)
    have h₂ : ⟪a (P x), (y : 𝓗)⟫_ℂ = ⟪(x : 𝓗), d y⟫_ℂ := calc
      _ = ⟪(P x : 𝓗), a y⟫_ℂ := M.generatorOnSmooth_symmetric p (P x) y
      _ = _ := by
        rw [← hda y, ← hQx]
        exact (hQ.isSymmetric _ _).symm
    change ⟪Complex.I • (d x - a (P x)), (y : 𝓗)⟫_ℂ =
      ⟪(x : 𝓗), Complex.I • (d y - a (P y))⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, h₁, h₂, Complex.conj_I]
    ring
  constant := M.c 1 p + M.c 2 p
  bound x := by
    have h₁ := M.ad_bound (by omega : 1 ≤ R) p 1 (by omega) x
    have h₂ := M.ad_bound (by omega : 1 ≤ R) p 2 hR x
    norm_num [Finset.sum_range_succ, M.powered_zero] at h₁ h₂
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, ← smul_sub,
      norm_smul, Complex.norm_I, one_mul, add_mul]
    refine add_le_add ?_ ?_
    · simpa only [sub_eq_add_neg] using h₁
    · convert h₂ using 1
      congr 1
      simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, two_smul]
      abel

private theorem current_values (hR : 2 ≤ R) (p : κ) (x : E) :
    ∃ a₀ a u v : 𝓗, ((x : 𝓗), a₀) ∈ (stripGenerator (M.X 0)).graph ∧
      ((x : 𝓗), a) ∈ (stripGenerator (M.X p)).graph ∧
      (a, u) ∈ (stripGenerator (M.X 0)).graph ∧
      (a₀, v) ∈ (stripGenerator (M.X p)).graph ∧
      (M.currentEstimate hR p).value x = Complex.I • (u - v) := by
  let a := M.generatorOnSmooth p x
  have h : (a, M.powered (by omega : 1 ≤ R) p 1 (by omega) x) ∈
      (generatorPower (M.X 0) 1).graph := M.powered_graph (by omega) p 1 (by omega) x
  obtain ⟨hd, he⟩ := (mem_graph_generatorPower_one M.resolvent_spec.1).1 h
  let y := M.smoothPower x - x
  have hx := M.smoothPower_graph 1 x
  rw [pow_one] at hx
  obtain ⟨hx₀, he₀⟩ := (mem_graph_generatorPower_one M.resolvent_spec.1).1 hx
  refine ⟨(y : 𝓗), a, stripGenerator (M.X 0) ⟨a, hd⟩, M.generatorOnSmooth p y, ?_,
    M.generatorOnSmooth_graph p x, (stripGenerator (M.X 0)).mem_graph ⟨a, hd⟩,
    M.generatorOnSmooth_graph p y, ?_⟩
  · rw [show (y : 𝓗) = stripGenerator (M.X 0) ⟨x, hx₀⟩ by
      simp only [y, Submodule.coe_sub, he₀, add_sub_cancel_left]]
    exact (stripGenerator (M.X 0)).mem_graph ⟨x, hx₀⟩
  · change Complex.I • (M.powered (by omega : 1 ≤ R) p 1 (by omega) x -
      M.generatorOnSmooth p (M.smoothPower x)) = _
    rw [he, show M.generatorOnSmooth p y = _ from map_sub _ _ _]
    congr 1
    dsimp [a]
    abel

/-- A real finite combination of limit strip generators on the reference smooth domain is
essentially self-adjoint, and the closure contains the first power domain.
`module: strip-combinations.combinations` -/
theorem isSelfAdjoint_closure_combination (hR : 1 ≤ R) (F : Finset κ) (β : κ → ℝ) :
    ∃ B : 𝓗 →ₗ.[ℂ] 𝓗, B.domain = smoothDomain (M.X 0) ∧
      (∀ x : B.domain, ∃ a : κ → 𝓗,
        (∀ p ∈ F, ((x : 𝓗), a p) ∈ (stripGenerator (M.X p)).graph) ∧
        B x = ∑ p ∈ F, (β p : ℂ) • a p) ∧
      IsSelfAdjoint B.closure ∧ powerDomain (M.X 0) 1 ≤ B.closure.domain := by
  let b := CoreEstimate.sum M F β (M.generatorEstimate hR)
  refine ⟨⟨E, b.value⟩, rfl, ?_, b.closure⟩
  intro x
  exact ⟨fun p ↦ M.generatorOnSmooth p x, fun p _ ↦ M.generatorOnSmooth_graph p x, by
    simp only [b, CoreEstimate.sum, LinearPMap.mk_apply, generatorEstimate,
      LinearMap.sum_apply, LinearMap.smul_apply]⟩

/-- The same closure result holds after adding real finite combinations of the currents
given by the imaginary unit times the generator commutator.
`module: strip-combinations.currents` -/
theorem isSelfAdjoint_closure_currents (hR : 2 ≤ R) (F G : Finset κ) (β γ : κ → ℝ) :
    ∃ B : 𝓗 →ₗ.[ℂ] 𝓗, B.domain = smoothDomain (M.X 0) ∧
      (∀ x : B.domain, ∃ (a : κ → 𝓗) (a₀ : 𝓗) (b u v : κ → 𝓗),
        (∀ p ∈ F, ((x : 𝓗), a p) ∈ (stripGenerator (M.X p)).graph) ∧
        ((x : 𝓗), a₀) ∈ (stripGenerator (M.X 0)).graph ∧
        (∀ q ∈ G, ((x : 𝓗), b q) ∈ (stripGenerator (M.X q)).graph ∧
          (b q, u q) ∈ (stripGenerator (M.X 0)).graph ∧
          (a₀, v q) ∈ (stripGenerator (M.X q)).graph) ∧
        B x = (∑ p ∈ F, (β p : ℂ) • a p) +
          ∑ q ∈ G, ((γ q : ℂ) * Complex.I) • (u q - v q)) ∧
      IsSelfAdjoint B.closure ∧ powerDomain (M.X 0) 1 ≤ B.closure.domain := by
  let b := CoreEstimate.add M (CoreEstimate.sum M F β (M.generatorEstimate (by omega)))
    (CoreEstimate.sum M G γ (M.currentEstimate hR))
  refine ⟨⟨E, b.value⟩, rfl, ?_, b.closure⟩
  intro x
  choose a₀ a u v h₀ ha hu hv he using fun q ↦ M.current_values hR q x
  let a₀' := M.generatorOnSmooth 0 x
  have ha₀ (q : κ) : a₀ q = a₀' := (stripGenerator (M.X 0)).mem_graph_snd_inj
    (h₀ q) (M.generatorOnSmooth_graph 0 x) rfl
  refine ⟨fun p ↦ M.generatorOnSmooth p x, a₀', a, u, v,
    fun p _ ↦ M.generatorOnSmooth_graph p x, M.generatorOnSmooth_graph 0 x,
    fun q _ ↦ ⟨ha q, hu q, ha₀ q ▸ hv q⟩, ?_⟩
  simp only [b, CoreEstimate.add, CoreEstimate.sum, LinearPMap.mk_apply, LinearMap.add_apply,
    generatorEstimate, LinearMap.sum_apply, LinearMap.smul_apply, he, smul_smul]

end CftAnyons.StripSystem
