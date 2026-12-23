# G17: sectors of the even part of n real free fermions

*multiplet*, 2026-12-23. **A plan. Section 1 elaborates in Lean with `sorry`, section 2 is a sketch, not a written proof.** Wording: "sectors", with
their weights. Not: "all sectors", fusion, so(n), or the category.

## 1. The odd part, weight 1/2 (stage 1)

| Module | Output |
|---|---|
| `localised-odd-sector` | `sector`: for a fermionic localisation V with a representation u of SL(2,ℝ) as in localised-even-net.net, energies E ≥ 0 with a least one, and a finite partition function, the odd part is a Möbius covariant sector with trace-class heat and weight min E. `intertwiner`: no operator other than 0 intertwines it with the vacuum. |
| `multiplet-odd-sector` | `odd`: n copies, weight 1/2, every net with the algebras and the hypothesis below. |

majorana-odd-weight becomes a corollary with its output unchanged. majorana-odd-sector (covariant-sector, one fermion) stays as it is; only its private lemmas on arcs are stated once for V.

**The one difference to majorana-odd-weight beyond the multiplicity** is the hypothesis on U. For n ≥ 2 "every r that moves the localised spaces like m" is satisfied by no net,
because a matrix of O(n) that mixes the copies moves no localised space but has another implementer. So r must be one operator s on every copy, where s moves the localised spaces of one fermion like m.
For n = 1 this is the old hypothesis. `multiplet-completely-rational.net` does not state this clause yet; one new clause is needed there, so that one net has everything.

## 2. The periodic modes, weight n/16 (stage 2)

Let F₂ be the Fock space of n copies of ℓ²(ℕ), read with the energies k ≥ 0, and η_i = iδ₀ in copy i, the n extra modes that belong to no function. P is the parity.

- **The even part of F₂ is reducible for n ≥ 2.** The operators that commute with all products c₂(y)c₂(y′) of real periodic functions are spanned by the products of P and η₁,…,η_n: dimension 2^(n+1).
- **The cut.** K_± is the space with iη₁η₂ = iη₃η₄ = … = 1 (⌊n/2⌋ conditions) and P = ±1. It is irreducible. For n even K₊ and K₋ are inequivalent, for n odd η_n exchanges them and one sector remains.
  Checked numerically in a finite model (n zero modes, one further mode): commutants of dimension 4, 8, 16 for n = 1, 2, 3; K_± irreducible for n ≤ 4; intertwiners of dimension 1, 0, 1, 0.
- **Weight.** V⊗…⊗V for the one-fermion V on the whole of F₂. It commutes with P and the η_i, so it restricts to K_±. The least weight is n/16, with multiplicity 2^(⌈n/2⌉−1).
- **Arcs.** S of ramond-local-equivalence, copy by copy, carries the η_i to vectors z_i outside the arc. A real isometry of the one-particle space that fixes the vectors of the arc and takes up
  the pairs (z₁,z₂), … (hilbert-schmidt-absorption with split-rotation.pairs) gives the unitary from H to K_±.
- **Inequivalence is not a matter of weights.** For n = 8 the odd part and both K_± have weight 1/2. Around the circle, with unit vectors e₁, e₂, e₃ and arcs that contain two of them each, the product
  (e₁e₂)(e₂e₃)(e₃e₁) is represented by 1 on the vacuum and on the odd part, and by −1 on K_±. So an operator that intertwines is 0, for every n.

| Module | Rests on |
|---|---|
| `ramond-multiplet-representation`: V on n copies | ramond-mobius-representation (on the whole of F₂), graded-tensor-fock |
| `ramond-multiplet-cut`: commutant, irreducible, n even and odd | ramond-one-particle, fock-representation-rules |
| `ramond-multiplet-local-equivalence` | ramond-local-equivalence.one_particle, absorption, pairs, shale-stinespring |
| `ramond-multiplet-sector`: weight n/16, trace-class heat, formula on generators, inequivalence | the three above, ramond-sector.covariance |
| `multiplet-sectors-realised`: 1/2 and n/16 (twice for n even) | the one above, multiplet-odd-sector, cyclic-punctures.matching, mobius-sectors-realised |

ℤ/16 suffices for every n: with (degree, exponent of the character) take (8, 1) for 1/2, (1, n) and, for n even, (15, −n) for n/16. The three are different and none is (0, 0).

**What G12 has to change: no statement.** One additional output in `ramond-mobius-representation`, V on the whole of F₂ before the cut to the even part. Asked of *sectors* on 2026-12-23. Another complex
structure for the zero modes would have changed most of the G12 modules, and is not needed.

Weak points: the isometry of the arcs (codimension 2⌊n/2⌋, Hilbert–Schmidt), and the tensor power over a finite index set in Lean.
