import G20Extra
import G20Step3
import CftAnyons.Results.Nets.DisjointEndomorphismBound
import CftAnyons.Results.Nets.IntertwinerSlices
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.SpatialSplit
import CftAnyons.Results.Nets.SplitArcAlgebras
import CftAnyons.Results.Nets.CircleNetConsequences
open ContinuousLinearMap Set
namespace CftAnyons

namespace CircleNet
/-- conjugate a relation `u a = b u` by the unitary `u` -/
theorem conj_rel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u a b : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H)) (h : u * a = b * u) : a * star u = star u * b := by
  calc a * star u = star u * (u * a) * star u := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
    _ = star u * b := by rw [h, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]

/-- duality on the line: what commutes with all bounded arcs off `I₂` lies in `A(I₂)`. -/
theorem mem_of_commute_line {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) {I₂ : ProperArc} {X : H →L[ℂ] H}
    (hX : ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I₂ → ∀ a ∈ A.algebras J, Commute X a) :
    X ∈ A.algebras I₂ := by
  have hin := hadd.isInnerContinuous hR
  rw [← ProperArc.compl_compl I₂, hH, VonNeumannAlgebra.mem_commutant_iff]
  intro a ha
  have h1 (K : ProperArc) (hK : K ≤ I₂.compl) (hinf : OnePoint.infty ∉ (K : Set (OnePoint ℝ))) :
      ∀ b ∈ A.algebras K, b * X = X * b := by
    intro b hb
    have hb' : b ∈ (A.algebras K : Set (H →L[ℂ] H)) := hb
    rw [hin K] at hb'
    refine (hb' X fun d hd ↦ ?_).symm
    simp only [mem_iUnion] at hd
    obtain ⟨J, hJ, hd⟩ := hd
    exact (hX J (fun h ↦ hinf (hJ h)) ((ProperArc.disjoint_compl I₂).symm.mono_left
      ((subset_closure.trans hJ).trans hK)) d hd).eq.symm
  have ha' : a ∈ (A.algebras I₂.compl : Set (H →L[ℂ] H)) := ha
  rw [hadd.generated_off_finite I₂.compl (finite_singleton OnePoint.infty)] at ha'
  refine (ha' X fun d hd ↦ ?_).symm
  simp only [mem_iUnion] at hd
  obtain ⟨K, hd⟩ := hd
  exact h1 K.1 K.2.1 (disjoint_singleton_right.1 K.2.2) d hd

theorem card_add_one_mul_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1)
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → c • x ≤ E x) {ι : Type*} {ρ : ι → (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hρ : ∀ i, A.IsTransportable (ρ i)) (hd : Pairwise fun i j ↦ A.AreDisjoint (ρ i) (ρ j)) (i₀ : ι)
    (hirr : ∀ T : H →L[ℂ] H, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, Commute T (ρ i₀ a)) →
      ∃ z : ℂ, T = z • 1)
    (hx : ∃ x : H →L[ℂ] H, (∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I₂ →
      ∀ a ∈ A.algebras J, Commute x (ρ i₀ a)) ∧ ∀ a ∈ A.algebras I₂, x ≠ ρ i₀ a) :
    Finite ι ∧ (Nat.card ι + 1) * c ≤ 1 := by
  classical
  have hfin := (finite_and_card_mul_le_one hR hH hadd hs h₁ h₂ h₁₂ hE hc hb hρ hd).1
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  have hI := h₁₂.mono subset_closure subset_closure
  have hsp := hs.hasSpatialSplit A hR hadd hH
  choose σ u hσ hu hi using fun i ↦ hρ i I₁ h₁
  choose τ v hτ hv hi' using fun i ↦ hρ i I₂ h₂
  let w i := v i * star (u i)
  have hw i : w i ∈ unitary (H →L[ℂ] H) := mul_mem (hv i) (Unitary.star_mem (hu i))
  have key i (J : ProperArc) (hJ : J.IsBounded) (a) (ha : a ∈ A.algebras J) : w i * σ i a = τ i a * w i := by
    have h := conj_rel (hu i) (hi i J hJ a ha)
    change v i * star (u i) * σ i a = τ i a * (v i * star (u i))
    rw [mul_assoc, ← h, ← mul_assoc, hi' i J hJ a ha, mul_assoc]
  have hwM i : w i ∈ A.twoArcDual I₁ I₂ := mem_twoArcDual_iff.2 fun J hJ hJ₁ hJ₂ a ha ↦ by
    have h := key i J hJ a ha
    rw [(hσ i).localised J hJ hJ₁ a ha, (hτ i).localised J hJ hJ₂ a ha] at h
    exact h.symm
  have hdσ (i j : ι) (hij : i ≠ j) : A.AreDisjoint (σ i) (σ j) := by
    intro T hT
    have h := hd hij (star (u j) * T * u i) fun J hJ a ha ↦ by
      have h' := conj_rel (hu j) (hi j J hJ a ha)
      have hT' : T * σ i a = σ j a * T := hT J hJ a ha
      change star (u j) * T * u i * ρ i a = ρ j a * (star (u j) * T * u i)
      rw [mul_assoc, hi i J hJ a ha, ← mul_assoc, mul_assoc (star (u j)), hT', ← mul_assoc, ← h']
      simp only [mul_assoc]
    calc T = u j * (star (u j) * T * u i) * star (u i) := by
          simp only [mul_assoc]
          rw [Unitary.mul_star_self_of_mem (hu i), mul_one, ← mul_assoc,
            Unitary.mul_star_self_of_mem (hu j), one_mul]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  -- on `A(I₁)`: `w σ(a) = a w`
  have hw₁ i (a) (ha : a ∈ A.algebras I₁) : w i * σ i a = a * w i := by
    rw [key i I₁ h₁ a ha, (hτ i).localised I₁ h₁ hI a ha]
  have hN₁ {a} (ha : a ∈ A.algebras I₁) : a ∈ A.twoArcAlgebra I₁ I₂ := A.left_le_twoArcAlgebra I₁ I₂ ha
  have hN₂ {a} (ha : a ∈ A.algebras I₂) : a ∈ A.twoArcAlgebra I₁ I₂ := A.right_le_twoArcAlgebra I₁ I₂ ha
  have hle := A.twoArcAlgebra_le_twoArcDual I₁ I₂
  -- the expectation of `w i* b w j` vanishes for `b ∈ A(I₂)`, `i ≠ j`
  have hvan (i j) (hij : i ≠ j) (b) (hbI : b ∈ A.algebras I₂) : E (star (w i) * (b * w j)) = 0 := by
    have hx := mul_mem (star_mem (hwM i)) (mul_mem (hle (hN₂ hbI)) (hwM j))
    refine (hdσ j i hij.symm).eq_zero_of_mem_twoArcAlgebra hadd hsp h₁₂ (hσ j) (hσ i) (hE.mem _ hx)
      fun a ha ↦ ?_
    have ha' k := hN₁ ((hσ k).endo I₁ h₁ le_rfl a ha)
    have h₃ := hE.bimodule 1 (one_mem _) _ hx _ (ha' j)
    have h₄ := hE.bimodule _ (ha' i) _ hx 1 (one_mem _)
    rw [one_mul, one_mul] at h₃
    rw [mul_one, mul_one] at h₄
    have hc' : b * a = a * b := (A.locality hI a ha b hbI).eq.symm
    have hwi := conj_rel (hw i) (hw₁ i a ha)
    rw [← h₃, ← h₄, mul_assoc, mul_assoc, hw₁ j a ha, ← mul_assoc b, hc', ← mul_assoc (σ i a), hwi]
    simp only [mul_assoc]
  obtain ⟨s, hsI, hss, -⟩ := hs.exists_isometries A hA I₁
  let e : Option ι ↪ ℕ := (Fintype.equivFin (Option ι)).toEmbedding.trans Fin.valEmbedding
  by_cases hstep : ∃ b ∈ A.algebras I₂, star (w i₀) * (b * w i₀) ∉ A.twoArcAlgebra I₁ I₂
  · obtain ⟨b, hbI, hbn⟩ := hstep
    exact extra_place hE hc hb hwM hw (fun i j hij ↦ by simpa using hvan i j hij 1 (one_mem _)) i₀ (hN₂ hbI)
      (fun j hj ↦ hvan j i₀ hj b hbI) hbn (s := fun o ↦ s (e o)) (fun o ↦ hN₁ (hsI _))
      (fun o ↦ by simp [hss]) fun o o' h ↦ by simp [hss, e.injective.ne h]
  · push Not at hstep
    exfalso
    obtain ⟨x, hxc, hxn⟩ := hx
    -- irreducibility goes to `σ i₀`
    have hirr' : ∀ T : H →L[ℂ] H, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, Commute T (σ i₀ a)) →
        ∃ z : ℂ, T = z • 1 := by
      intro T hT
      obtain ⟨z, hz⟩ := hirr (star (u i₀) * T * u i₀) fun J hJ a ha ↦ by
        change star (u i₀) * T * u i₀ * ρ i₀ a = ρ i₀ a * (star (u i₀) * T * u i₀)
        have h' := conj_rel (hu i₀) (hi i₀ J hJ a ha)
        rw [mul_assoc, hi i₀ J hJ a ha, ← mul_assoc, mul_assoc (star (u i₀)), (hT J hJ a ha).eq, ← mul_assoc,
          ← h']
        simp only [mul_assoc]
      refine ⟨z, ?_⟩
      calc T = u i₀ * (star (u i₀) * T * u i₀) * star (u i₀) := by
            simp only [mul_assoc]
            rw [Unitary.mul_star_self_of_mem (hu i₀), mul_one, ← mul_assoc,
              Unitary.mul_star_self_of_mem (hu i₀), one_mul]
        _ = z • 1 := by
            rw [hz, mul_smul_comm, mul_one, smul_mul_assoc, Unitary.mul_star_self_of_mem (hu i₀)]
    -- `x` conjugated to the endomorphism localised in `I₂` lies in `A(I₂)`
    have hX : v i₀ * x * star (v i₀) ∈ A.algebras I₂ := by
      refine mem_of_commute_line hR hH hadd fun J hJ hJ₂ a ha ↦ ?_
      have h₀ := hi' i₀ J hJ a ha
      rw [(hτ i₀).localised J hJ hJ₂ a ha] at h₀
      have h' := conj_rel (hv i₀) h₀
      change v i₀ * x * star (v i₀) * a = a * (v i₀ * x * star (v i₀))
      rw [mul_assoc, ← h', mul_assoc, ← mul_assoc x, (hxc J hJ hJ₂ a ha).eq, ← mul_assoc, ← mul_assoc,
        h₀]
      simp only [mul_assoc]
    set b := v i₀ * x * star (v i₀) with hbdef
    have hb' : star (w i₀) * (b * w i₀) ∈ A.algebras I₂ := by
      refine mem_right_of_commute hadd hsp h₁₂ (hσ i₀) hirr' (hstep b hX) fun a ha ↦ ?_
      have hc' : b * a = a * b := (A.locality hI a ha b hX).eq.symm
      have hwi := conj_rel (hw i₀) (hw₁ i₀ a ha)
      rw [mul_assoc, mul_assoc, hw₁ i₀ a ha, ← mul_assoc b, hc', ← mul_assoc (σ i₀ a), hwi]
      simp only [mul_assoc]
    -- `b = τ (w* b w)`, so `x = ρ (w* b w)`
    set b' := star (w i₀) * (b * w i₀) with hb'def
    have h1 : w i₀ * b' = b * w i₀ := by
      rw [hb'def, ← mul_assoc, Unitary.mul_star_self_of_mem (hw i₀), one_mul]
    have h2 := key i₀ I₂ h₂ b' hb'
    rw [(hσ i₀).localised I₂ h₂ hI.symm b' hb', h1] at h2
    have h3 : b = τ i₀ b' := by
      have := congrArg (· * star (w i₀)) h2
      simpa only [mul_assoc, Unitary.mul_star_self_of_mem (hw i₀), mul_one] using this
    refine hxn b' hb' ?_
    have h4 := hi' i₀ I₂ h₂ b' hb'
    rw [← h3, hbdef, mul_assoc, Unitary.star_mul_self_of_mem (hv i₀), mul_one] at h4
    have := congrArg (star (v i₀) * ·) h4
    simpa only [← mul_assoc, Unitary.star_mul_self_of_mem (hv i₀), one_mul] using this.symm

end CircleNet
end CftAnyons
#print axioms CftAnyons.CircleNet.mem_of_commute_line
#print axioms CftAnyons.CircleNet.card_add_one_mul_le_one
