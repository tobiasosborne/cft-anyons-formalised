# Review 1 of majorana-split

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

1. **Minor**, interface notes and statement. Record the shared universe of `F` and `H` as a condition inherited from `even-split.split`. Its construction uses `F` as a tensor factor in the universe of `H`. `IsTypeIFactor` itself mentions the universe of `H` and of its two witness spaces. The listed Lean output already has the required shared binder.

## Checked

- The output agrees with `CircleNet.HasSplitProperty`, which quantifies over proper arcs `J, I` with `closure J ⊆ I` and asks for a spatial type I factor on `H` between `A(J)` and `A(I)`. The equality of the local algebras suffices for the application. The distinguished unit vector of `CircleNet` need not be identified with the Fock vacuum. This is the arc application in M15 of the proposal. [Split predicate](/home/tobiasosborne/Projects/cft-anyons-formalised/lean/CftAnyons/Defs/SplitProperty.lean:21), [spatial type I predicate](/home/tobiasosborne/Projects/cft-anyons-formalised/lean/CftAnyons/Defs/TypeIFactor.lean:34).
- In ⟨1⟩1–3, for each proper `K`, its complementary arc is open and nonempty, and its set complement contains the open nonempty `K`. These are the two interior hypotheses of `standard`. Standardness forces `V_(J.compl)` to be nonzero in `ℓ²(ℕ)`. Normalizing a nonzero vector by a real scalar gives the required unit vector. The real orthogonal complement identity for `J` gives precisely the inner product condition on `g₀` in `even-split.split`. [One-particle interface](/home/tobiasosborne/Projects/cft-anyons-formalised/modules/majorana-one-particle/module.toml:102).
- In ⟨1⟩4–5, instantiate the draft `split-rotation.exists` with `J ⋐ I`. Its second slot is `V = V_J` and its first slot is `W = V_(I.compl)`, as required by `even-split.split`. The summability formulas agree, including the sign and factor. The unit vectors have index type `ℕ : Type`, which is in the index universe quantified over by the rotation input. The output's common universe for `F` and `H` meets the split input's binder. The rotation is taken as given at its current draft status. The stated slot constraints are consistent with real orthogonality of the disjoint localization spaces. [Rotation interface](/home/tobiasosborne/Projects/cft-anyons-formalised/modules/split-rotation/module.toml:156), [split input](/home/tobiasosborne/Projects/cft-anyons-formalised/modules/even-split/module.toml:99).
- In ⟨1⟩6–7 and QED, `standard` supplies a `StandardSubspace` with underlying closed real space `W`. Applying `even-duality.duality` to it gives the commutant as the even algebra of `Wᗮ`. The complementary arc identity applied to `I.compl` and involutivity give `Wᗮ = V_I`. The hypotheses on `A` at `J` and `I` now give both inclusions. This also covers arcs through infinity, since the argument uses complementary proper arcs and no boundedness hypothesis. The prose follows the same steps. [Even duality input](/home/tobiasosborne/Projects/cft-anyons-formalised/modules/even-duality/module.toml:100).
