# G17: sectors of the even part of n real free fermions

*multiplet*, 2026-12-23. **Section 1 is proved in Lean (branch `t3/localised-odd-lean`, in the gate). Section 2 has statements, no proofs.** Wording: "sectors", with
their weights. Not: "all sectors", fusion, so(n), or the category.

## 1. The odd part, weight 1/2 (stage 1)

| Module | Output |
|---|---|
| `localised-odd-sector` | `sector`: for a fermionic localisation V with a representation u of SL(2,ℝ) as in localised-even-net.net, energies E ≥ 0 with a least one, and a finite partition function, the odd part is a Möbius covariant sector with trace-class heat and weight min E. `intertwiner`: no operator other than 0 intertwines it with the vacuum. |
| `multiplet-odd-sector` | `odd`: n copies, weight 1/2, every net with the algebras and the hypothesis below. |

majorana-odd-weight and majorana-odd-sector are now the case of one fermion, with unchanged outputs.

**The one difference to majorana-odd-weight beyond the multiplicity** is the hypothesis on U. For n ≥ 2 "every r that moves the localised spaces like m" is satisfied by no net,
because a matrix of O(n) that mixes the copies moves no localised space but has another implementer. So r must be one operator s on every copy, where s moves the localised spaces of one fermion like m.
For n = 1 this is the old hypothesis. `multiplet-completely-rational.net` has this clause since 2026-12-23, so one net has everything.

## 2. The periodic modes, weight n/16 (stage 2)

The advisor approved the statements on 2026-12-23. Later changes: the outputs `missing` and `extension` of `ramond-frame-rules` and `pairs` of `ramond-multiplet-irreducible`; the helper modules `cover-weight-basis`,
`fock-rotation-basis` and `ramond-tensor-power`, split from `ramond-multiplet-representation`; and `sector` lost the hypothesis "σ = 1 or n even", which its proof does not use.

**The change against the first plan: choose the complex structure first, then nothing has to be cut.** The real periodic functions of n fermions have n mean values. Pair them up to complex numbers. For n even
the real periodic functions then *are* a complex Hilbert space h₂, for n odd they are h₂ without one real direction. In the Fock representation of h₂ the two sectors are the even part and the
odd part. For n = 1 this is the construction of G12 with the direction iδ₀.

New definition `ramond-frame`: a real-linear map B from n copies of ℓ²(ℕ) to h₂ that is isometric on the vectors with real mean values, complex linear on the vectors with mean values 0, and leaves out at most
one real direction. This covers every choice of the pairing, and no particular one is written into a statement.

| Module | Output | Proof in one line |
|---|---|---|
| `ramond-frame-rules` | `exists`; `parity`: B reaches all of h₂ iff n is even; `missing`: for n odd one direction is left out; `extension`: B extends to a real isometry of the n copies onto ⌊n/2⌋ modes and h₂; `independent`: for two frames there is a unitary between the Fock spaces that carries fields to fields and maps parity to plus or minus parity, plus for n odd | dimension of the mean values; a real isometry that is complex linear up to finite rank has an implementer (shale-stinespring) |
| `ramond-multiplet-representation` | `exists`: V of the covering group on the whole Fock space of h₂, moves the fields as the Möbius maps do, commutes with the parity, trace-class heat, weight n/16, attained at the vacuum vector | V⊗…⊗V of `ramond-mobius-representation.whole`; the n copies of ℓ²(ℕ) are h₂ and ⌊n/2⌋ further modes up to finite rank; V commutes with those, so it is V₂⊗1 |
| `ramond-multiplet-localisation` | `one_particle`: for an arc, a real isometry of the n copies onto h₂ that takes x to B of its periodic vectors, Hilbert–Schmidt close to complex linear | copy by copy as in G12 this gives h₂ plus ⌊n/2⌋ modes; hilbert-schmidt-absorption on both sides, with split-rotation.pairs, absorbs the modes |
| `ramond-multiplet-irreducible` | `pairs`: the pairs of fields of the arcs give all pairs; `commutant`: an operator that commutes with the parity and with the pairs of fields of every arc is z + wP | arcs give all pairs, as in ramond-irreducible, then odd-part-rules.commutant |
| `ramond-multiplet-sector` | `sector`: the even part and the odd part of the Fock space of h₂ are Möbius covariant sectors (for n odd they are equivalent, so they count as one) of the even net of n fermions, trace-class heat, weight n/16, with the formula on the generators | the four above, `exists_even_localisation`, ramond-sector.covariance |
| `ramond-multiplet-inequivalent` | `circle_sign`: 0 is the only operator that intertwines a periodic sector with the vacuum or the odd part, every n; `parts`: the same between the two periodic sectors, n even | product of three pairs around the circle is 1 on one side and −1 on the other; `commutant` with an operator that exchanges the parts |
| `multiplet-sectors-realised` | `realised`, `example`: weights 1/2 and n/16 (twice for n even), one lattice model for the list with the vacuum | multiplet-odd-sector, the two above, cyclic-punctures.matching, mobius-sectors-realised |

- **ℤ/16 for every n.** Degree 8 for weight 1/2; degree 1 and, for n even, degree 15 for n/16, with characters 1, n and −n. The degrees are different, so the punctures are, also where weights agree (n = 8) or
  n/16 is an integer (n = 16).
- **The choice of the pairing** is covered: every statement holds for every frame, and `independent` says that the pair of sectors does not depend on it. For n even another pairing may exchange the two.
- **Inequivalence is not a matter of weights.** For n = 8 the odd part and both periodic sectors have weight 1/2.
- **Not claimed:** all sectors, fusion, braiding, so(n), a relation to the centre beyond the twists.

Weak points: the tensor power over a finite set in Lean, and that V commutes with the further modes for a parity-graded tensor product. Both are finite-dimensional bookkeeping, no analysis.

### State on 2026-12-23, evening, and next steps

- **Paper.** All ten modules have a prose and a Lamport proof, one review each by a fresh Opus (all ACCEPT, the repairs are made), and are `accepted` on main.
- **Lean.** Nothing is proved yet. The branch `t3/ramond-multiplet` has the definition `ramond-frame` in Lean (`Defs/RamondFrame.lean`) and one file per module with the final statements and `sorry`. On main the
  definition is `todo`; the branch sets it to `project`. `briefs/g17-stage2-statements.lean` has all statements in one file, generated from the interfaces; it elaborates on that branch.
- **Order of the Lean work, three provers in parallel.** (1) `fock-rotation-basis`, `ramond-tensor-power`, `ramond-multiplet-representation`. (2) `ramond-frame-rules`, `ramond-multiplet-localisation`.
  (3) `ramond-multiplet-irreducible`, `ramond-multiplet-inequivalent`, `ramond-multiplet-sector`, `multiplet-sectors-realised`. Each works from the statements of the others. `cover-weight-basis` follows from the shared
  file `Defs/CoverWeightBasis.lean`, once *sectors* has it on main.
- **What waits for it.** `multiplet-sector-list` and `centre-matched-sectors` of G20 (*sectors*).
- The notes of each module say what is missing there.
