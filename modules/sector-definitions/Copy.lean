import CftAnyons.Results.Nets.SingleCellTransport
import CftAnyons.Defs.VacuumIntertwiner

/-! Scratch for `briefs/l68.md`, point 2: the sector copy from one vacuum copy, and the abstract
step of the joint upper bound. Not library code. -/

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons.L68

variable {H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- `S` is a vacuum copy in `lam`, `u` transports the localised `ρ` out of the cell, `V` carries the
sector `π` to `ρ` on the line. Then `ι(u) S V` is a copy of `π` in the same `lam`. The first two
hypotheses are the outputs `single-cell-transport.transport` and `reference-vacuum-copy.vacuum`. -/
theorem sector_copy (ι : (H →L[ℂ] H) →⋆ₐ[ℂ] (G →L[ℂ] G)) (lam : (H →L[ℂ] H) → (G →L[ℂ] G))
    (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (π : (H →L[ℂ] H) → (K →L[ℂ] K)) (u : H →L[ℂ] H)
    (hu : u ∈ unitary (H →L[ℂ] H)) (S : H →L[ℂ] G) (V : K →L[ℂ] H) (a : H →L[ℂ] H)
    (htr : ι (star u) * lam a * star (ι (star u)) = lam (ρ a))
    (hS : lam (ρ a) ∘L S = S ∘L ρ a) (hV : V ∘L π a = ρ a ∘L V) :
    lam a ∘L (ι u ∘L S ∘L V) = (ι u ∘L S ∘L V) ∘L π a := by
  have huu : ι u * ι (star u) = 1 := by rw [← map_mul, hu.2, map_one]
  have h1 : lam a * ι u = ι u * lam (ρ a) := by
    rw [← htr, ← map_star, star_star, ← mul_assoc, ← mul_assoc, huu, one_mul]
  calc lam a ∘L (ι u ∘L S ∘L V) = (lam a * ι u) ∘L S ∘L V := rfl
    _ = ι u ∘L (lam (ρ a) ∘L S) ∘L V := by rw [h1]; rfl
    _ = ι u ∘L S ∘L (ρ a ∘L V) := by rw [hS]; rfl
    _ = _ := by rw [← hV]; rfl

/-- The abstract step of the joint upper bound: `D` commutes with `Z`, and `Z` acts on the copies
`J₀` of the vacuum and `J₁` of a sector as `a₀` and `a₁`. Then `J₁† D J₀` intertwines `a₀`, `a₁`. -/
theorem compare (Z D : G →L[ℂ] G) (J₀ : H →L[ℂ] G) (J₁ : K →L[ℂ] G) (a₀ : H →L[ℂ] H)
    (a₁ : K →L[ℂ] K) (hD : Z ∘L D = D ∘L Z) (h₀ : Z ∘L J₀ = J₀ ∘L a₀)
    (h₁ : J₁† ∘L Z = a₁ ∘L J₁†) :
    a₁ ∘L (J₁† ∘L D ∘L J₀) = (J₁† ∘L D ∘L J₀) ∘L a₀ := by
  calc a₁ ∘L (J₁† ∘L D ∘L J₀) = (a₁ ∘L J₁†) ∘L D ∘L J₀ := rfl
    _ = J₁† ∘L (Z ∘L D) ∘L J₀ := by rw [← h₁]; rfl
    _ = J₁† ∘L D ∘L (Z ∘L J₀) := by rw [hD]; rfl
    _ = _ := by rw [h₀]; rfl

end CftAnyons.L68
