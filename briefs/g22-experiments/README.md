# Experiments of the reader of G22 (2026-12-23)

Not part of the library, nothing here is a result. Saved from `scratch/law/G22/reader/` for the next session; see `audits/2026-12-23-full-nets-review.md`.

- `Chiral.lean`, `ChiralDiffeo.lean`: a chiral net with trivial right part satisfies `MobiusCylinderNet`, with heat and diffeomorphisms. Some facts are `sorry`.
- `Compose.lean`: module 12 from the statements of the plan, up to step 7 and one continuity field (`sorry`).
- `gen.py`: writes copies of the four Lean files of G18 (`PointDilation`, `TwoArcGapIndex`, `PointChargeTrivial`, `StrongAdditivityFromFiniteIndex`) for a net
  without positive energy. According to the reader the proofs compile unchanged, with the inputs of the energy (cyclic vacuum, Haag duality, factors) as `sorry`. Start module 11 from it.
- `check.py`: the numerical checks of the signs.
