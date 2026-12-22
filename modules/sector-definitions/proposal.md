# Shared definitions for charged sectors: proposal for the independent reading

Purpose: `briefs/l68.md`. One lattice for a finite list of sectors of a net. The net side (tranche N)
produces D4 and D5, the lattice side (tranches L, G) consumes D4 to D6. The text is
`Definitions.lean` in this folder. It elaborates, and the examples in it are proved. D2 is landed by
tranche N as `net-intertwiner` with the text of this file.

| | Declaration | Says |
|---|---|---|
| D1 | `CircleNet.IsCovariantSector A R π U X spin` | `π` is an irreducible, locally normal, locally vacuum-equivalent family; `U` implements the rotations and has full turn `e^{2πi spin}`; `X` is a trace-class heat that commutes with `U` |
| D2 | `CircleNet.IsNetIntertwiner A ρ π S` | `π I a ∘ S = S ∘ ρ I a` on every arc algebra |
| D3 | dropped | a list of sectors is a finite family of D1 |
| D4 | `SectorVectorCode C π U spin` | encodings of the sector on the bins, circuits and lifts of the vector code `C` of the vacuum |
| D5 | `SectorSpins F π U X spin` | finite spins of the sector on the sizes, circuits and lifts of the finite spin tower `F` of the vacuum |
| D6 | `Center.IsTwistMatching ζ spin` | the punctures `ζ s` are simple, pairwise different, and have twist `e^{2πi spin s}` |

## Intended reading

1. `spin` counts modulo one in D1 and D6. In D4 and D5 it is a chosen real number, because the phase
   `e^{-2πi spin/n}` of the shift depends on it. Tranche N proves existence for every real number with
   the right turn, so the lattice side fixes it once.
2. In D1 nothing ties `U` to `X` but the commutation, as in `NetDynamics` for the vacuum. For a chiral
   net the theorem adds `U x = stripUnitary X (2πx)` for every member, the vacuum included.
3. A list may contain equivalent sectors, and the vacuum representation may sit at every puncture:
   `exists_vacuum_matching`. This is on purpose, and the docstring of the main theorem will say it.
   Nothing here says that fusion or braiding of the sectors matches the centre.
4. The first genuine charged example is planned: the odd part of the real free fermion over its even
   part (`briefs/chiral-example.md`), energies n + 1/2, turn −1, the localisation given by a unit
   field. D1 must admit it.

## Questions for the reader

1. Is each definition what its docstring says? Which fields follow from others, which contradict?
2. Degenerate cases: `K` of dimension one, `spin` not reduced, an empty list, `n k` small, `d k = 0`.
3. D1 against the example of point 4: is every field true there, with `spin = 1/2`?
4. The signs. In D1 `U 1 = e^{2πi spin}`. D4 and D5: shift composed with the code is
   `e^{-2πi spin/n}` times the code composed with `U(1/n)`, so that the n-th power of the shift is
   one. D6: `e^{2πi spin} • inverseTwist = 𝟙`. In the library `U^M` on the ring satisfies
   `inverseTwist ≫ U^M f = f`, with `U` the positive rotation (`Results/Fusion/RingRotation.lean`).
   Do these fit together, so that the ring rotation at `ζ s` goes to `U(1/N)` of the sector and not
   to its inverse or its conjugate?
5. D4 and D5 against `Defs/CyclicVectorCode.lean`, `Defs/FiniteSpinTower.lean`: is a clause missing
   that the vacuum theorem used and the charged one will need?
6. Can D6 hold for no family, or for families that are not meant?
