# Review 1 of natural-arc-algebra

Reviewer: GPT-6.2 Sol. Prover: GPT-6.2 Sol. Date: 2026-12-21.
Verdict: ACCEPT

## Findings

1. **Nit**, interface notes, line 19. Specify that `cyclicArc` gives the cell set of `cellArc` for **nonempty** proper runs, with `0 < k < M`. The length-zero cases in the outputs use `cyclicArc` alone.

## Checked

- All three interface types elaborate as propositions in Lean and match their statements. I compared the results with A2 (1) and the one-gate step in W18 item 7. The formalized ambient algebra uses a common endomorphism across punctures for each arc family, as confirmed by `mem_arcSubalgebra_iff`.
- In ⟨1⟩1 and the proof of `mono`, each puncture supplies the hypotheses of `periodic` and `plain`. For a positive-length inclusion in a proper target, the first omitted cell of the target forces the source offset plus its length to be at most the target length. This argument uses residues and covers either arc crossing the seam. After rotation, `tensorPowIso_assoc` applied to the two successive regroupings and the left unitor identify the padded postcompositions in ⟨2⟩3. The padding endomorphism is independent of the puncture. At length zero the tensor unit gives one scalar on every diagonal block, and block diagonality gives the scalar identity on the Hilbert sum. The target contains this identity multiple by unitality. The generated-algebra inclusion follows from `StarAlgebra.adjoin`.
- In `commute`, the canonical integer starts cast back to the given residues, so `ring-locality.commute` applies to the two blocks at each puncture. Equality on single-summand vectors gives equality of the bounded products by density. The block adjoint rule and `ring-locality.adjoint` give generator sets closed under adjoints, and both commutant arguments therefore give unital star subalgebras. This also covers a full ring disjoint from an empty arc.
- In `gate`, put `d = g - 1`. An original offset `r` becomes `d + r` in the enlarged arc. If offsets `r` and `s` give a common cell of the original and gate arcs, each gate offset `u` becomes `d + r - s + u`, between `0` and `m + 2d - 1`. Thus isotony applies to both algebras in the meeting case. In the disjoint case commutation and `W * star W = 1` give equality with `A`. This includes `m = 0`, and `g = 1` leaves the arc unchanged. I enumerated all starts and applicable lengths for rings of size 1 through 12 to cross-check the offset and support bounds.
