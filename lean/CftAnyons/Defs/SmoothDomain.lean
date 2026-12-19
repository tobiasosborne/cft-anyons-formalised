/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PowerDomain

/-! # The smooth domain of a strip generator -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The intersection of all power domains. In particular, if the calculus gives the junk
log-resolvent `0`, the smooth domain is the bottom submodule. `db: smooth-domain` -/
noncomputable def smoothDomain (X : H →L[ℂ] H) : Submodule ℂ H :=
  ⨅ s, powerDomain X s

/-- A smooth vector belongs to every power domain. `db: smooth-domain` -/
theorem mem_smoothDomain {X : H →L[ℂ] H} {x : H} :
    x ∈ smoothDomain X ↔ ∀ s, x ∈ powerDomain X s :=
  Submodule.mem_iInf _

/-- The smooth domain is contained in each power domain. `db: smooth-domain` -/
theorem smoothDomain_le_powerDomain (X : H →L[ℂ] H) (s : ℕ) :
    smoothDomain X ≤ powerDomain X s :=
  iInf_le _ s

end CftAnyons
