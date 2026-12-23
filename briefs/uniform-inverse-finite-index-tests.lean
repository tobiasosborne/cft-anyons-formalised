/- Tests of module uniform-inverse-finite-index on two known nets: the even part of the real free fermion and the even
part of finitely many free fermions. Not part of the library: nothing imports this file. It was checked on 2026-12-23
from inside lean/ with `CFTAF_ORCH=1 scripts/lake.sh env lean ../briefs/uniform-inverse-finite-index-tests.lean`. -/
import CftAnyons.Results.Fusion.UniformInverseFiniteIndex
import CftAnyons.Results.Nets.ConformalNetExample
import CftAnyons.Results.Nets.MultipletCompletelyRational
open CategoryTheory MonoidalCategory ExactPairing Center CftAnyons
universe v u w
/- the even part of the free fermion -/
example {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C)
    {F H : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P) (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
        (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨D', P, hP, -, h⟩ := uniformInverse_finiteIndex.{v, u, w} u
  obtain ⟨A, hA, -, h₁, h₂, h₃, h₄, -⟩ := exists_conformalNet_majorana hc hj
  obtain ⟨X, -, -, hX⟩ := h A h₁ h₂ h₃.index h₄
  exact ⟨D', P, hP, A, X, hA, hX⟩
/- n fermions -/
example (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F H : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ A : LocalMobiusNet H, (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
      A.IsCompletelyRational := by
  obtain ⟨A, X, -, hA, -, -, -, -, -, hX, ht, hvac, hdiff, -⟩ :=
    exists_isCompletelyRationalVacuumNet_multiplet ι hc hj
  exact ⟨A, hA, LocalMobiusNet.isCompletelyRational_of_heat hvac hdiff hX.index.hasFiniteIndexPair
    (hX.dynamics.hasTraceClassRotationHeat ht)⟩
#print axioms uniformInverse_finiteIndex
#print axioms LocalMobiusNet.separableSpace_of_heat
