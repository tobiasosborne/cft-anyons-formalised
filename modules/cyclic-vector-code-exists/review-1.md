# Review 1 of cyclic-vector-code-exists
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT, as a proof conditional on (C1) and (C2)

## Findings
1. **minor**, interface: (C1) and (C2) are not among the inputs, only in the notes and in the proof, so the DAG does not show that the theorem depends on them. Before the module is locked, declare them as inputs of the modules of tranche circuit and replace the
   two paragraphs "assumed here" by `\mref`s. If a final form differs from the one quoted, compare it with ⟨1⟩7 and ⟨1⟩9. Until these modules and the open ones (`moving-vacuum`, `vacuum-move-defect`, `spread-isometry`, `moving-vacuum-data-exists`) are
   verified, the existence of a code is not proved.
2. **nit**, `Contract.lean`: `exists_movingVacuumData` concludes `Nonempty` and orders its arguments differently from the input `moving-vacuum-data-exists.exists`, which gives ∃ D with m = q = 18. The proof uses only existence. The file also carries copies of
   `moveGates`, `insertGates`, `placeAll`, `MovingVacuumData` and `movingVacuum`, which are now in `lean/CftAnyons/Defs`; import them when the file is next touched.

No blocker, no major.

## Checked
- **Fields.** I went through `CyclicVectorCode` in `lean/CftAnyons/Defs/FiniteSpinTower.lean` one by one: n, neZero, n_succ, β, countable, 𝒟 with its instances, basis, shift, isBinShift, code, adjoint_comp_code, shift_comp_code, depth, width, circuit,
  summable, lift, eventually_isBinSupportedOn, norm_lift_le, adjoint_lift, tendsto_lift. Each is supplied. The last four are asked for every k or eventually exactly as ⟨1⟩9 gives them; the zero lift below k₀ satisfies the norm bound and the adjoint law.
- **Order of choices.** Data, then all ℓ_k (each depends on k only), then all g_k, then spaces, codes, circuits. ℓ_(k+1) enters g_(k+1), and ℓ_k is chosen without knowledge of g_(k+1), as `cut-code-error.error` allows. No circle.
- **Grids.** n_0g_0 = 64qℓ_0, n_(k+1)g_(k+1) = 4ℓ_(k+1)·n_kg_k, 2g_(k+1) = M_kg_k. So 64q4^k ∣ n_kg_k, n_kg_k ≥ ℓ_k and g_k ≥ 1 for all k.
- **Universes and countability.** J is a subset of ℕ, so β_k and 𝒟_k = ℓ²(words) are in `Type` whatever the universe of H, as the structure and the quantifiers of `error` and (C2) require. β_k is countable because the labels are finitely many. Ω is a unit vector, so
  it extends to a Hilbert basis, and separability gives countability.
- **Use of (C1).** All hypotheses are met: m even, ξ_0 = 0, the gap bounds and q ≥ 1 are fields of the data; n_k is even and equal to 8·2^k; both divisibilities; R is a homomorphism on the circle and fixes Ω; b_(j₀) = Ω. The conclusion is literally the
  hypothesis on V in `cut-code-error.error`.
- **Use of (C2).** Only strong additivity, n = 8·2^k and 64q4^k ∣ n_kg_k are needed. The intertwining is used only where F_k(x) ≠ 0; the other terms of T_k have coefficient 0. k₀ and the run do not depend on a. A run chosen before the grid implies the form used here.
- **(C1) looks true and is strong enough.** Not proved here; I followed `modules/cut-circuit/proposal.md`. Where F_k(x) ≠ 0 the children have gaps between (15/16)/(q2^k) and 2^(−k)/8 ≤ 1/n, so two neighbours lie in a run of 4 new bins that starts at a
  parent, and the hat around the midpoint lies between them. n even gives two layers of disjoint runs, m even gives two passes of disjoint moves: 2+2+2+2 = 8. The normalisation (Mn'g')^(−N/2) is that of the parent isometry times the creation vectors.
- **(C2) looks true and is strong enough.** Not proved here. The number of labels is fixed and gaps are at most 1/n, so for large k a run inside K contains all cuts near I with neighbours; π_x(a) then acts on the slots of the run only and depends on the
  places in the run only. Setting the operator to 0 on contents of the run that no admissible x shows keeps the bound, the adjoint law and the support. This rests on `moving-vacuum.intertwines` and on `pasted-locality`.
- **net.** Its hypotheses are those of `moving-vacuum-data-exists.exists` plus irreducibility, with the same arc for the tensor commutation. No non-trivial net is known in the library to satisfy them, as the notes say.
- `Contract.lean` elaborates without errors (only `sorry` warnings); both output types occur in it literally.
