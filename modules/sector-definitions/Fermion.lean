/- Draft of the application of uniform-inverse-sectors to the real free fermion with its odd part, on the graded
Hilbert spaces of the group of two elements. Not library code. Checked on 2026-12-22 against the stated outputs of
majorana-odd-sector.two_sectors, graded-minus-one-puncture.data and uniform-inverse-sectors.chiral, with `sorry` for
all inputs that are not verified. It becomes a module of its own after uniform-inverse-sectors. -/
open CategoryTheory CategoryTheory.Center

theorem exists_sectorsRealised_majorana :
    ∃ (u : UnitSite (GradedHilb ℤˣ)) (D' : (Center.isUnitary (GradedHilb ℤˣ)).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (z : Puncture (GradedHilb ℤˣ)), IsGeneratingSite u.unitaryObj.obj.1 ∧
      IsCentralPairing u.unitaryObj D' ∧ inverseTwist z.obj.obj z.dual = -𝟙 z.obj.obj.1 ∧
      ∀ {F H K : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}, IsFockRep c Ω →
        ∀ {j : H →ₗᵢ[ℂ] F}, IsEvenPart c Ω j → ∀ {j₁ : K →ₗᵢ[ℂ] F},
        LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ →
        ∃ (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (S : SectorData H) (V : S.K ≃ₗᵢ[ℂ] K),
          (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
          IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X₀ ∧
          S.IsSectorOf A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) ∧ S.spin = 1 / 2 ∧
          (∀ T : S.K →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L S.π I a = a ∘L T) → T = 0) ∧
          SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
            (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X₀ (fun _ : Unit ↦ S) (fun _ ↦ z) := by
  obtain ⟨u, ζ, hu, h0, hζ⟩ := exists_site_matching_gradedHilb
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse_sectors_chiral u hu
  refine ⟨u, D', P, hP, ζ (some ()), hu, hD, ?_, ?_⟩
  · have h1 := hζ.twist (some ())
    have h2 : (2 * Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; ring
    simp only [Option.elim] at h1
    rw [h2, Complex.exp_pi_mul_I, neg_one_smul] at h1
    exact neg_eq_iff_eq_neg.1 h1
  · intro F H K _ _ _ _ _ _ _ _ _ c Ω hc j hj j₁ hj₁
    obtain ⟨A, X₀, π, U, X, hA, hr, -, hs, hU₀, hU, hT⟩ :=
      exists_isCovariantSector_vacuum_majoranaOdd hc hj hj₁
    refine ⟨A, X₀, ⟨K, π, U, X, 1 / 2⟩, .refl ℂ K, hA, hr, hs, rfl, hT, ?_⟩
    refine h A X₀ hr _ _ (fun _ ↦ hs) ?_ ?_
    · rintro (_ | _) x
      exacts [hU₀ x, hU x]
    · convert hζ using 1
      · funext o
        obtain _ | _ := o
        exacts [h0.symm, rfl]
      · funext o
        obtain _ | _ := o <;> rfl
