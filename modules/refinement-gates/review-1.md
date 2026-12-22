# Review 1 of refinement-gates

Reviewer Claude Opus 5.6 (high). Prover Claude Opus 5.6 (high), separate context. 2026-12-22.

Verdict **ACCEPT**.

## Findings

1. **Nit**, `notes`, "16 cuts of the trivial net". The example lives on the one-dimensional space H = ℂ, where every gate is a phase and every
   arc condition on a transition is automatic. It tests the inequalities only. Say "of the trivial net on ℂ".
2. **Nit**, input `change_all` of module.toml. The proof does not use it; only the closing remark and the Lean example do. Say so in the notes, so
   that the edge of the DAG is not read as a logical dependence of `insert_all`.
3. **Nit**, remark in lamport.tex. That V S* and W'W* replace the argument of the source, and that no non-trivial net is checked, stands only in
   the notes. Add one sentence to the remark.

## Checked by own derivation

- Words against types, all three outputs. (C) and (E) agree with hl, hr, hl', hr'; the seam enters through nextCut only. The hypothesis on S_i is on
  the open enlarged cell (x_i-r_i, nextCut x i + r_{i+1}), as in the type. The representation is conjugated after the slot extension, and in
  `family` the filling is applied first. The final data are the interleaved lists, old entries at even places.
- The hypotheses fit together. By (E) the enlarged cell lies in (y_i-1/8, y_i+1/8), which is where transition-gate-rules.absorb_family gives
  S_y a S_y* = a⊗1. So S_i exists for a spatially split net with a rotation group. V_i exists only by hypothesis.
- n ≥ 5: gap + r_i + r_{i+1} ≤ 1/4 by (E), and the gaps add up to 1. This also gives k ≠ i in <2>11.
- <1>1 <2>3. After 2i comes 2i+1 without a turn. After 2i+1 comes 2(i+1), and for i = n-1 it comes 0 with one full turn, so the next cut of the
  interleaved list at 2n-1 is x_0+1 = nextCut x (n-1). Before 0 stands 2n-1 = 2(n-1)+1.
- <2>6, <2>7. Slot 2i is the first leg. S_i a S_i* = a⊗1 on the enlarged cell, so the gate gives V_i a V_i* there: a⊗1 left of the new middle (stays
  in 2i), 1⊗a right of it (moves to 2i+1). The arcs lie in the shoulders of V_i by (E). The other gates act on disjoint pairs.
- <2>9, <2>10. Both new cores and the new middle lie in the old core of cell i by (C), so the old value is the placement in slot i, extended to 2i.
- <2>11. The old middle i has its first leg in cell k = i-1 and its second in cell i. In the lift moved by s_k it lies right of y_k+ρ_k, so the
  first leg moves from 2k to 2k+1. It lies left of y_i-ρ_i, so the second stays in 2i. With U the exchange of 2k and 2k+1, U*G commutes with the
  placements of A(M) in 2k and in 2i, hence with the pair placement of the von Neumann tensor product (A(M) is closed under adjoints).
  Undoing U gives the pair (2k+1, 2i) = (2i-1, 2i), the pair that the definition wants. U fixes 2i because k ≠ i.
- <2>8: the extension is normal and contractive, so bounded sets stay bounded and normality composes.
- Strong additivity is indeed not needed: every new core or middle lies in one old core or old middle.
- `family`: covariance of the product, then R(u)Ω = Ω for the filling. `intertwiner`: direct from tensor-slot-extension.fill.
- No statement claims that passes compose; notes and remark say so. The notes say plainly that W'W* is not the argument of the source, with the
  source gate W_yT_y as the case V S*, and that no non-trivial net is checked.
- Not checked: the Lean files beyond the types in the interface and the statement of the example, and the proofs of the cited modules.
