# Definitions of the ring with a seam (G7, L3): independent reading

Reader: Claude Opus 5.6, 2026-12-23, without the author's context. I read definitions and statements, not proofs.

- **Read.** Branch `t3/seam-paths` at 2e7d6e61: `db/definitions/seam.toml`, `Defs/SeamSpace.lean`, the statements in `Results/Fusion/{CentreMultiplicity,SeamPath,SeamMove,TubeAction}.lean`, the four interfaces, and the older definitions they use.
  Upstream L3 (`research/tube-paths.md`, unchanged since a209bdb) with its review, and A1, A2.
- **The branch moved while I read**, to ebefe932. It proves the count and drops "with standard solutions" from its text. The Lean statement of the count is the same, and nothing else changed. I did not read that proof.
- **Not done.** No `lake`. The `.olean` files of the branch are newer than the sources, so the statements were elaborated by the author's build; I did not repeat it. Lean code proposed below is not compiled.
- **"Numbers"** means my own floating-point script in Rep(S₃), described at the end. It proves nothing. Everything else is a paper argument.

## Verdict

**ACCEPT.** All ten definitions say what their entries and L3 say. All lemmas are true as stated, also in the degenerate cases. The final theorem follows L3, is not vacuous, and its unitary is pinned.
No blocker and no major. Three minor findings, all on the interfaces and on the final theorem, and best repaired before the interfaces are locked.

| Declaration | Verdict |
|---|---|
| `objDim`, `SeamSpace`, `seamPost`, `seamMove`, `seamTurn`, `seamTube` | accept |
| `seamHamiltonian`, `Center.seamMap` | accept, nits 5 and 6 |
| `Center.seamInsert`, `Center.tubeCharge` | accept |
| `centre-multiplicity-count.count` | accept, finding 3 |
| `seam-path-unitary.{formula, natural, single, isometric, unitary}` | accept, nit 4 |
| `seam-move.{formula, bend, unitary, compose, turn_unitary, turn, full_turn, hamiltonian}` | accept, finding 3, nit 4 |
| `tube-action.{formula, charge, commute}` | accept, finding 3, nit 4 |
| `tube-action.sectors` (`Center.ring_sectors`) | accept, findings 1 and 2 |

## Findings

**1. Minor. The title of `tube-action` says more than the theorem.** "The sectors of an anyon ring are the simple objects of the Drinfeld centre."

- For one seam d only the z with Hom(d, z) ≠ 0 occur. The ring without a seam, d = 1, sees only the z that contain 1. In Rep(S₃) these are 3 of 8, for the sign representation also 3, for the two-dimensional one 5. The other summands of the theorem are zero.
- That the summands are irreducible or pairwise inequivalent under words, turn, Hamiltonian and tubes is not proved. The notes disclaim only that the ρ_z(t) exhaust the operators on the multiplicity spaces.
- The objects are those of the unitary centre. `centre-semisimple` says that the comparison with the Drinfeld centre is not proved.

*Repair.* Title: "The ring with a seam is the sum of the punctured rings over the simple objects of the unitary centre". Add to the notes and to the docstring of `ring_sectors`: "A summand is zero if Hom(d, z) = 0. It is not claimed that the summands are irreducible or inequivalent."

**2. Minor. `Center.ring_sectors` leaves out L3 item 3, but the notes say "all of L3 in one theorem".** The theorem has the turn of Y^M only. The seam move T_Y from Y ⊗ V to V ⊗ Y for arbitrary Y and V, which acts as the bend map, is missing. It does not follow from the clauses that are there. It is in `seam-move.bend`, so nothing is lost for the library.
*Repair.* Add a clause next to the one on words. It is `seamMove_seamInsert` as it stands:

```lean
(∀ (Y Y' V : C) [ExactPairing Y Y'] [IsStandard Y Y'] (k : (Z j).obj.1 ⟶ Y ⊗ V),
  seamMove S S' d d' Y V (Ψ d d' (Y ⊗ V)
      (PiLp.single 2 j ((k : HomSpace (Z j).obj.1 (Z' j) (Y ⊗ V)) ⊗ₜ[ℂ] ψ))) =
    Ψ d d' (V ⊗ Y) (PiLp.single 2 j
      ((bend ℂ (Z j).obj Y Y' V k : HomSpace (Z j).obj.1 (Z' j) (V ⊗ Y)) ⊗ₜ[ℂ] ψ))) ∧
```

Or write in the notes: "all of L3 except the seam move of a general strand (`seam-move.bend`) and its composition (`seam-move.compose`)".

**3. Minor. `standard-duals-exist.exists` is used but not declared.** These statements have no dual for an object whose standard solution the proof needs:

- `seam-move.{unitary, compose, turn_unitary, full_turn}`: the strands X, Y;
- `tube-action.commute`: c and Y;
- `centre-multiplicity-count.count`: the S_i. The proof at ebefe932 calls `hasStandardDuals`.

`db.py check` does not see it, because the theorem arrives through `CentreFusion`. *Repair.* Add the input to the three interfaces now; after acceptance the change would reopen them.

**4. Nit. Idle hypotheses.** All harmless. Each was argued on paper and checked with numbers.

- `hz : z.2.IsUnitary` in `seamMove_seamInsert`, `seamTurn_seamInsert`, `seamTurn_pow_seamInsert`, `seamHamiltonian_seamInsert` and `seamTube_seamInsert`. The argument uses only e⁻¹, naturality and multiplicativity. `bend_bend` and others keep it as `_hz`. Unitarity is needed for the isometry, where it comes from the unitary centre.
- `[IsStandard d d']`, and for d₂, wherever it stands. Another pairing of d changes the inner product by a positive ρ in End(d), Tr(f†g) to Tr(f†gρ). Precomposition with ρ^{1/2} commutes with the insertion, the move and the turn. For `compose` the pairing of d does not enter at all.
- `0 < M` in `full_turn` and in `ring_sectors`. For M = 0 and k : a → 1 one has k τ = L₁k = k.
- `[∀ i, IsStandard (S i) (S' i)]` in the two `formula`s: only simplicity of S_j is used. Use `omit`, as `SeamPath.lean` does, or the linter complains.

*Not* idle, each with a numerical counterexample: standard solutions of the S_i and of Y in `bend`, of c in `charge`, of the z_i in `isometric`.

**5. Nit. Docstring of `seamHamiltonian`**: "the turn is unitary" holds for a complete family of simple objects, as the database note says. Add this.

**6. Nit. Database and generated files.** The statements of `seam-turn`, `seam-hamiltonian` and `seam-map` cite `seam-space`, which is not in their `uses`. `tex/all.tex` and `dag.md` are stale on the branch; run `db.py build` before landing.

**7. Nit. Texts weaker than the Lean.** The two `formula` statements ask for a complete list of pairwise non-isomorphic simple objects. The Lean asks only that the S_i are simple.

**8. Nit. Order of quantifiers in `ring_sectors`.** ω is chosen after d. It does not depend on d, since ω • inverseTwist = 𝟙 and z_j ≠ 0 fix it, so nothing is lost.

## 1. The definitions against L3

Compositions are written gf here, "first f". Lean writes f ≫ g.

- **`objDim`.** Tr_X(1) = R†R, real and ≥ 0 by positivity, so `.re` loses nothing. It is the same for all standard solutions, by cyclicity.
- **`SeamSpace`.** Hom(d ⊗ S_i, S_i ⊗ X) with the trace over d ⊗ S_i for the nested pairing, dual S_i' ⊗ d'. This is Σ_a Tr_{da}(f_a* f'_a).
- **Weight of the move and of the tube.** For simple S_j, γ†γ' is a scalar c with c·d_j = Tr_j(γ†γ'). A trace-orthonormal γ is therefore an isometric one divided by √d_j, and √(d_i d_j)·(1/√d_j)² = √(d_i/d_j), as in L3.
- **Weight of the insertion.** φ = √d_z ψ is an isometry from Tr_d(ψ*ψ') to upstream's Tr_d(φ*φ')/d_z. It turns √d_a/D into √(d_a d_z)/D. Directly: the inner product of two insertions is d_z Tr_d(ψ*E(k*k')ψ') = Tr(k*k') Tr_d(ψ*ψ'), with E(x) = Tr(x)/d_z.
- **Direction of the move.** With m = (k ⊗ 1_Y) e_Y⁻¹, naturality at γ and the fusion-trace lemma give the component √(d_j d_z)/D (1 ⊗ ptrᴸ_Y m) e_j (ψ ⊗ 1), and ptrᴸ_Y m = L_Y k for `bend`: the strand goes down on the left, past z by e, and up on the right. Same direction.
- **Turn.** The regrouping in `seamTurn` is literally that of `ringRotation_succ_symm_apply`. So the turn is U⁻¹, and the full turn is the inverse twist of A1 item 4.
- **Hamiltonian.** T corresponds to U⁻¹ and T† = T⁻¹ to U. So T†ʲ B₁ Tʲ corresponds to Uʲ B₁ U⁻ʲ = `arcOp` at j. The sums run over the same 0 ≤ j < M. L3 has T⁻ʲ B₁ Tʲ.
- **`tubeCharge`.** The morphism e_c⁻¹(1_c ⊗ ψ)t : d₂ ⊗ c → a ⊗ c is closed on the right with η : 1 → c ⊗ c' and η†. This is ptrᴿ_c with R̄_c, as in L3. From (1_c ⊗ e_i) = e_{ci}(e_c⁻¹ ⊗ 1_i) and the mirror lemma one gets `charge`. Upstream's e_c* is e_c⁻¹ for a unitary e.

## 2. Degenerate cases

- **M = 0.** Turn and rotation are the identity, both Hamiltonians are empty sums, and `full_turn` would still hold (nit 4).
- **k = 0 and k = M.** B is a scalar, or acts on the whole ring. The conjugation formula does not care, and L3's 2k < N and B = B* are rightly dropped.
- **Zero objects X, Y, d, c, z.** All spaces concerned are zero, or the word is 1 for Y = 0 and M = 0. The weight for z = 0 is 0.
- **n = 0** is excluded by `hall`, since 1 is simple. In the statements without `hall` there are no components. **m = 0** is excluded by `hZall`, and `isometric` is trivial for it.
- **Arbitrary pairings** where `IsStandard` is not asked (d; z in `bend`, `turn`, `hamiltonian`, `charge`): the same factor √d_z stands on both sides, or the pairing does not enter.
- **Non-simple z** in `bend`, `turn`, `full_turn`, `hamiltonian`, `charge`: fine, simplicity is not used.

## 3. The final theorem

- **Not vacuous.** Lists as asked for exist by `exists_standard_representatives` and `exists_simple_objects`, duals by `hasStandardDuals`.
- **Pinned.** Ψ equals `seamMap` for every x, so the existential hides nothing.
- **Item 1**: Ψ. **Item 2**: words. **Item 3**: missing here (finding 2); in `seam-move.{bend, unitary, compose}`. **Item 4**: turn, full turn, Hamiltonian. **Item 5**: tubes, for any c in place of a simple one. That tubes commute with the rest is `commute`, and also follows from the clauses.
- **Named as not claimed**, and rightly: the product of tubes, the exhaustion by ρ_z(t), a local formula for bonds across the seam, and (at `inverse-twist`) that the inverse twist is the inverse of the ribbon twist. L3 calls ω_z the twist; the theorem does not use the word.

## 4. Duplicates

None in `db/definitions` (586 entries read by script for dimension, trace, seam, tube, bend) or in Mathlib (searched for quantum dimension, partial trace, tube algebra). Two neighbours are different: `fp-dimension` is a homomorphism of a fusion ring, `centre-average` averages over all lines.
The number `objDim` is spelled out in `Defs/ChargedGroupCode.lean` (`Puncture.unitVector`); use `objDim` when that file is next touched.

## Numbers

Rep(S₃) as matrices: simple objects of dimension 1, 1, 2, so the weights √(d_i d_j) are tested, which Vec_G would not do. The centre is given by the 8 simple Yetter–Drinfeld modules (dimensions 1, 1, 2, 2, 2, 2, 3, 3; squares sum to 36) with e(v ⊗ u) = gu ⊗ v for v of degree g.
Every definition was written as in the Lean file, with random k, ψ, t, B, for d, d₂, c, Y, X among 1, sgn, E and 1 ⊕ E, sgn ⊕ E, and M ≤ 3 with all k ≤ M.

- **All lemmas hold**, with errors below 5·10⁻¹⁴: count, isometric, onto, bend, unitary, compose, turn_unitary, full_turn, hamiltonian, charge, commute, and formula for the move. Also for a reducible z, for a non-unitary half-braiding and for non-standard pairings of d where nit 4 says so.
- **The script sees mistakes.** Wrong versions give errors between 0.3 and 0.7: the opposite half-braiding in the bend and in the charge, the twist in place of its inverse, the turn as U, the weight √(d_i/d_j) with a trace-orthonormal basis. Non-standard solutions of S_i, Y, c or z give errors between 0.1 and 6.
- **Not tested:** associators, which are trivial in this model. I compared the regroupings in `compose` and in the turn with the types by hand.
