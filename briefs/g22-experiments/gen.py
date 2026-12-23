import re
D='/home/tobiasosborne/Projects/cft-anyons-formalised/lean/CftAnyons/Results/Nets/'
O='/home/tobiasosborne/Projects/cft-anyons-formalised/scratch/law/G22/reader/'
PRE='''
/-! A net on the circle with the data of the two predicates of the plan and NO positivity field. The derived facts are fields. -/
namespace CftAnyons
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure GNet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  algebras : ProperArc →o VonNeumannAlgebra H
  locality {I J : ProperArc} : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ a ∈ algebras I, ∀ b ∈ algebras J, Commute a b
  U : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ →* unitary (H →L[ℂ] H)
  stronglyContinuous : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ
  covariance (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) (I : ProperArc) :
    (fun T : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * T * (U g⁻¹ : H →L[ℂ] H)) ''
      (algebras I : Set (H →L[ℂ] H)) = (algebras (g • I) : Set (H →L[ℂ] H))
  vacuum : H
  vacuum_norm : ‖vacuum‖ = 1
  vacuum_invariant : ∀ g, (U g : H →L[ℂ] H) vacuum = vacuum
  cyc : ∀ I : ProperArc, Dense ((fun T : H →L[ℂ] H ↦ T vacuum) '' (algebras I : Set (H →L[ℂ] H))) ∧
      ∀ a ∈ algebras I, a vacuum = 0 → a = 0
  dual : ∀ I : ProperArc, algebras I.compl = (algebras I).commutant
def GNet.toCircleNet (A : GNet H) : CircleNet H := ⟨A.algebras, A.locality, A.vacuum, A.vacuum_norm⟩
theorem GNet.hasCyclicSeparatingVacuum (A : GNet H) : A.toCircleNet.HasCyclicSeparatingVacuum := A.cyc
theorem GNet.isHaagDual (A : GNet H) : A.toCircleNet.IsHaagDual := A.dual
/-- here: the hypothesis that the arc algebras are factors -/
def GNet.HasUniqueVacuum (A : GNet H) : Prop := ∀ (I : ProperArc) (z : H →L[ℂ] H), z ∈ A.algebras I →
  z ∈ (A.algebras I).commutant → ∃ c : ℂ, z = c • 1
theorem GNet.HasUniqueVacuum.exists_eq_smul_one {A : GNet H} (h : A.HasUniqueVacuum) (I : ProperArc)
    {z : H →L[ℂ] H} (hz : z ∈ A.algebras I) (hz' : z ∈ (A.algebras I).commutant) :
    ∃ c : ℂ, z = c • 1 := h I z hz hz'
def GNet.IsDiffeomorphismCovariant (A : GNet H) : Prop :=
  ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A.toCircleNet circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), (∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) →
      (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant) ∧
    ∀ m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ, ∃ g : circleDiffeoGroup,
      (∀ p, g.val p = m • p) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (U g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)
/-- `nonscalar` from cyclicity alone. -/
theorem GNet.exists_forall_ne_smul_one (A : GNet H) (hH : Module.finrank ℂ H ≠ 1) (I : ProperArc) :
    ∃ b ∈ A.algebras I, ∀ z : ℂ, b ≠ z • 1 := by
  by_contra hc
  push Not at hc
  refine hH ?_
  have h0 : A.vacuum ≠ 0 := norm_ne_zero_iff.mp (by simp [A.vacuum_norm])
  refine (finrank_eq_one_iff_of_ne_zero' _ h0).mpr fun w ↦ ?_
  have hs : ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))) ⊆
      (Submodule.span ℂ {A.vacuum} : Set H) := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨z, rfl⟩ := hc T hT
    exact Submodule.mem_span_singleton.mpr ⟨z, by simp⟩
  have := (Submodule.isClosed_of_finiteDimensional (Submodule.span ℂ {A.vacuum})).closure_subset_iff.mpr hs
    ((A.cyc I).1 w)
  exact Submodule.mem_span_singleton.mp this
end CftAnyons
'''
def split(f):
    s=open(D+f+'.lean').read()
    imps=re.findall(r'^(?:public )?import (\S+)',s,re.M)
    body=re.sub(r'^(?:public )?import \S+\n','',s,flags=re.M)
    body=re.sub(r'^module\n','',body,flags=re.M).replace('@[expose] public section\n','')
    return imps,body.replace('LocalMobiusNet','GNet')
def stmt(body,name):       # the public theorem `name` with sorry in place of its proof
    i=body.index('theorem '+name); 
    j=body.index(':= by',i); return body[i:j]+':= sorry\n'
files={f:split(f) for f in ['TwoArcGapIndex','PointDilation','PointChargeTrivial','StrongAdditivityFromFiniteIndex']}
skip=({'CftAnyons.Results.Nets.'+f for f in files}-{'CftAnyons.Results.Nets.TwoArcGapIndex'})|{'CftAnyons.Results.Nets.ReehSchlieder','CftAnyons.Results.Nets.MobiusNetHaagDuality','CftAnyons.Results.Nets.ArcAlgebraFactor'}
VAR='open Set Filter Topology\nnamespace CftAnyons\nlocal notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ\nvariable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]\n'
gap=stmt(files['TwoArcGapIndex'][1],'GNet.IsDiffeomorphismCovariant.hasFiniteIndex_gaps')
dil=stmt(files['PointDilation'][1],'GNet.IsDiffeomorphismCovariant.exists_point_dilation')
chg=stmt(files['PointChargeTrivial'][1],'GNet.mem_algebras_of_finiteDimensional')
deps={'TwoArcGapIndex':[], 'PointDilation':[], 'PointChargeTrivial':[gap,dil],'StrongAdditivityFromFiniteIndex':[gap,chg]}
for f,(imps,body) in files.items():
    im=[i for i in imps if i not in skip]+['CftAnyons.Defs.DiffeomorphismCovariantNet','CftAnyons.Defs.CompletelyRationalMobiusNet']
    d='section\n'+VAR+'\n'.join(deps[f])+'end CftAnyons\nend\n' if deps[f] else ''
    open(O+'NoPos_'+f+'.lean','w').write('\n'.join('import '+i for i in dict.fromkeys(im))+'\n'+PRE+d+body)
