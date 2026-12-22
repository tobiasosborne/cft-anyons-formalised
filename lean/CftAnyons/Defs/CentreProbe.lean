/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BendMap
public import CftAnyons.Defs.TraceFormCore
public import CftAnyons.Defs.UnitaryCentre

/-!
# The probe that tests for a morphism of the centre

Let `z = (a, e)` and `q = (b, e')` be objects of the centre and `c` an object with dual `c'` and a
weight `κ : c ⟶ c`. A weighted pair of `c` and its dual is created next to the mark `b`, on either
side of it. A morphism `a ⟶ b` followed by the pair on the right is the start map. Followed by the
pair on the left, whose line `c` is then bent round the puncture `a`, it is the return map. The
adjoint of the pair on the right closes the return map to an operator on `a ⟶ b`, the centre
average. If `c` is the sum of all simple objects and `κ` has the weights
`(d_i / ∑ d_j ^ 2) ^ (1/2)`, the centre average is the orthogonal projection onto the morphisms
`z ⟶ q`, see `CftAnyons.Results.Carrier.CentreAveraging`.

## Main definitions

* `CategoryTheory.IsDimensionWeightedProbe`: `c` is the orthogonal sum of all simple objects, each
  once, and `κ` has the weights above.
* `CategoryTheory.Center.probeAfter`, `CategoryTheory.Center.probeBefore`: the weighted pair created
  after and before the mark.
* `CategoryTheory.Center.probeStart`, `CategoryTheory.Center.probeReturn`: the start and the return
  map.
* `CategoryTheory.Center.centreAverage`: the centre average.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The object `c` is the orthogonal direct sum of all simple objects `S i`, each once, and `κ` is
the sum of the projections `p i` onto the summands with the weights `(d i / ∑ j, d j ^ 2) ^ (1/2)`.
Here `d i` is the trace form of `p i` with itself. For a standard pairing it is the dimension of
`S i`. `db: dimension-weighted-probe` -/
def IsDimensionWeightedProbe (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) : Prop :=
  ∃ (n : ℕ) (S : Fin n → C) (v : ∀ i, S i ⟶ c),
    (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
    (∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) ∧
    (∀ i, v i ≫ (v i)† = 𝟙 _) ∧ (∀ i j, i ≠ j → v i ≫ (v j)† = 0) ∧
    ∑ i, (v i)† ≫ v i = 𝟙 c ∧
    κ = ∑ i, ((√((traceForm c' ((v i)† ≫ v i) ((v i)† ≫ v i)).re /
      ∑ j, (traceForm c' ((v j)† ≫ v j) ((v j)† ≫ v j)).re ^ 2) : ℝ) : ℂ) • ((v i)† ≫ v i)

namespace Center

/-- The probe cup after the mark: the pair of `c'` and `c` with the weight `κ` on `c`, created to
the right of the mark `q.1`. The half-braiding of `q` is not used. `db: probe-cup-after` -/
def probeAfter (q : Center C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) :
    q.1 ⟶ (q.1 ⊗ c') ⊗ c :=
  (ρ_ q.1).inv ≫ q.1 ◁ ((ε_ c c')† ≫ c' ◁ κ) ≫ (α_ q.1 c' c).inv

/-- The probe cup before the mark: the pair of `c` and `c'` with the weight `κ` on `c`, whose line
`c` is moved to the left of the mark `q.1` by the half-braiding of `q`. `db: probe-cup-before` -/
def probeBefore (q : Center C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) :
    q.1 ⟶ c ⊗ (q.1 ⊗ c') :=
  (ρ_ q.1).inv ≫ q.1 ◁ (η_ c c' ≫ κ ▷ c') ≫ (α_ q.1 c c').inv ≫ (q.2.β c).hom ▷ c' ≫
    (α_ c q.1 c').hom

/-- The start map: composition with the probe cup after the mark. `db: probe-start` -/
def probeStart (z q : Center C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) :
    (z.1 ⟶ q.1) →ₗ[ℂ] (z.1 ⟶ (q.1 ⊗ c') ⊗ c) := Linear.rightComp ℂ z.1 (probeAfter q c c' κ)

/-- The return map: composition with the probe cup before the mark, then the bend map of `z`, which
carries the line `c` round the puncture `z.1` to the end of the word. `db: probe-return` -/
def probeReturn (z q : Center C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) :
    (z.1 ⟶ q.1) →ₗ[ℂ] (z.1 ⟶ (q.1 ⊗ c') ⊗ c) :=
  bend ℂ z c c' (q.1 ⊗ c') ∘ₗ Linear.rightComp ℂ z.1 (probeBefore q c c' κ)

/-- The centre average: the return map followed by the adjoint of the probe cup after the mark.
`db: centre-average` -/
def centreAverage (z q : Center C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) :
    (z.1 ⟶ q.1) →ₗ[ℂ] (z.1 ⟶ q.1) :=
  Linear.rightComp ℂ z.1 (probeAfter q c c' κ)† ∘ₗ probeReturn z q c c' κ

end Center

end CategoryTheory
