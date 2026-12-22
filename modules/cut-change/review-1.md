# Review 1 of cut-change

Reviewer Claude Opus 5.6 (high). Prover Claude Opus 5.6 (high), separate context. 2026-12-22.

Verdict **ACCEPT WITH MINORS**.

## Findings

1. **Minor**, `notes` of module.toml, "The last representation depends on the last cuts only". By the definition it depends on the final cuts,
   radii and transitions, and that these determine it on every A(I) uses strong additivity. Repair: "For a strongly additive net the last
   representation is determined on every A(I) by the last data x', r', W' (pasted-representation.unique), but an intertwiner ...".
2. **Nit**, statements of `change_all` and `family`, "each in increasing order". In the Lean type the smallest label is the leftmost factor, so
   within a round the largest label acts first. For odd n this matters, since g_0 and g_{n-1} share slot n-1. Say "in increasing order from
   left to right".
3. **Nit**, <1>3 <2>9 <3>2 and <3>3. <1>1(b) needs a < c, but x'+r' = z_i and y_i = x'-r' are allowed. Then the new core is the old one and only
   the first case occurs. The text hints at this; add half a sentence.
4. **Nit**, `notes`. The inequalities (N) give |x'-x| ≤ r - r': a pass keeps every cut inside its old middle and never enlarges a middle. Say so,
   because the title and "the cut may move" suggest more.
5. **Nit**, remark in lamport.tex. That W'W* is not the argument of the source, and that no non-trivial net is checked, stands only in the notes
   (and, for the first, in transition-gate). One sentence in the remark would keep it with the proof.

## Checked by own derivation

- Words against types, all five outputs. The two forms of (L) agree after moving r_{i-1} and 1/8. Old data: x, r, W, π and all radii in (L) and (R).
  Final data: x', r', W'. In both, G is odd round times even round, so the even round acts first. The words omit no hypothesis. The two
  inequalities in each of (L) and (R) are independent, as x' may lie on either side of x. For `change_all`, i-1 ≠ i follows from n ≥ 9, which
  the proof says.
- Bounds. n = 2: the sum of the first (L) and first (R) is 1+2r_j ≤ 1/4, false. `change_all`: each gap ≤ 1/8 - r_j, and they add up to 1, so n > 8.
- <2>4, <2>5. Slot i-1 is the first leg and carries the left shoulder. y_{i-1}-s_{i-1} ≥ x_i-1/8, x'-1/8 and y_i ≤ x'-r' put the arc in both left
  shoulders. z_i ≥ x'+r' and z_{i+1}+s_i ≤ x_i+1/8, x'+1/8 put the other in both right shoulders. The middles of i-1 and i+1 lie in these
  arcs in the right lift, for i = 0 (s_{i-1} = 1) and i = n-1 (s_i = 1).
- <2>8, n = 3. The middles i-1 and i+1 use the slots (i+1, i-1) and (i, i+1). Slot i+1 is free of the gate; the others are <2>4 and <2>5. The
  commutation rule of tensor-pair-place then covers the von Neumann tensor product; A(M) is closed under adjoints.
- <2>9. New core of cell i: left of z_i it lies in the old middle and in the right shoulder of W' (value 1⊗b in slot i); right of z_i it lies in
  the old core and commutes with G. Cell i-1 is the mirror image, with y_i > z_{i-1}-s_{i-1} > x'-1/8. arc-generation.off_finite asks for
  agreement on proper arcs that avoid the point and for normality on A(I) only. Both are available. It is needed once in each cell.
- <1>4 <2>2. Changed neighbours have ŷ ≥ y and ẑ ≤ z, so (L), (R) and the gaps survive each change. The cut being changed still has its
  old data because the labels are distinct. No step uses that neighbouring gates commute, so odd n is covered.
- `round`: parity of i-1 and i differs also at i = 0 when n is even. `family`, `intertwiner`: direct from the cited outputs.
- Not vacuous: constant algebras A(I) = ℂ1 on an infinite-dimensional H satisfy everything with arbitrary unitaries W, W'. The same net
  confirms the note that two passes do not compose in general, since there the gates are arbitrary unitaries on neighbouring pairs.
- No statement claims that passes compose. The notes say plainly that W'W* is not the argument of the source and that no non-trivial net is
  checked. The existence of W' in a non-trivial net is a hypothesis here.
- Not checked: the Lean files beyond the types in the interface, and the proofs of the cited modules.
