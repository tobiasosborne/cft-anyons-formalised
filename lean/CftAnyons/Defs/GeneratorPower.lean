/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PowerDomain
public import CftAnyons.Defs.StripGenerator

/-! # Powers of one plus a strip generator -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The power of one plus a strip generator from the graph of `v ↦ (L ^ s v, v)` for
`L = logResolvent X`. If `L ^ s` is noninjective, the graph construction returns the zero map
on `powerDomain X s` as a junk value. In particular, if `L` is the junk log-resolvent `0`,
the map for positive `s` has the bottom submodule as domain. `db: generator-power` -/
noncomputable def generatorPower (X : H →L[ℂ] H) (s : ℕ) : H →ₗ.[ℂ] H :=
  (LinearMap.range ((logResolvent X ^ s).toLinearMap.prod LinearMap.id)).toLinearPMap

/-- The domain of a generator power. `db: generator-power` -/
@[simp] theorem generatorPower_domain (X : H →L[ℂ] H) (s : ℕ) :
    (generatorPower X s).domain = powerDomain X s := by
  rw [generatorPower, Submodule.toLinearPMap_domain, ← LinearMap.range_comp, LinearMap.fst_prod]
  rfl

/-- The first power has the same domain as the strip generator. `db: generator-power` -/
theorem generatorPower_one_domain (X : H →L[ℂ] H) :
    (generatorPower X 1).domain = (stripGenerator X).domain := by
  simp [powerDomain, stripGenerator_domain]

/-- The zeroth generator power is the identity on its domain. `db: generator-power` -/
@[simp] theorem generatorPower_zero_apply (X : H →L[ℂ] H)
    (x : (generatorPower X 0).domain) : generatorPower X 0 x = x := by
  let g := LinearMap.range ((logResolvent X ^ 0).toLinearMap.prod (LinearMap.id : H →ₗ[ℂ] H))
  have hg (y : H × H) (hy : y ∈ g) (hy₀ : y.1 = 0) : y.2 = 0 := by
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    simpa [pow_zero] using hy₀
  obtain ⟨v, hv⟩ :=
    LinearMap.mem_range.mp (g.mem_graph_toLinearPMap hg x)
  exact (congrArg Prod.snd hv).symm.trans (by
    simpa [pow_zero] using congrArg Prod.fst hv)

end CftAnyons
