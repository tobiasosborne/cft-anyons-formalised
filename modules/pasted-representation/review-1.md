# Review 1 of pasted-representation
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

All five outputs now have a complete Lean proof of the interface type, against the definitions on this branch (764a967).
`exists` uses the open input `short-arc-extension.extension` as a hypothesis, in the form of its interface. The other four
use nothing open.

## Findings

No blocker, no major, no minor.

1. **nit**, ⟨1⟩7 and ⟨1⟩12 ⟨2⟩3: "the commutation rule of `tensor-pair-place`" and "the von Neumann tensor product of B(H)
   with itself consists of all bounded operators" are in the notes of that entry, not in its statement. Both are proved on the
   branch: `commute_placePair` and `mem_vonNeumannTensor_of_forall_mem`. Nothing to repair for Lean.
2. **nit**, definition before ⟨1⟩14, used in ⟨1⟩15 ("If ρ = κ_i, then I' ⊆ C_i"): admissibility is said of a map, but
   different indices can give the same map. For H = ℂ all κ_i are equal, and ρ = κ_i can then be admissible through another
   index. Read "admissible" as "admissible with a chosen core or chart", and take i to be that choice. The proof is then right as
   written. In Lean: carry the index in a disjunction of two existentials (`Adm` in the file below).
3. **nit**, `module.toml`, notes: "Paper proof only so far for `exists` and `commute_place`" is out of date after this review.
4. **nit**: `scripts/db.py check` reports `tex/all.tex` as stale on the branch. Run `db.py build` before landing.

## Checked

**Lean.** Files in `scratch/review-pasted-1/` of this worktree (not tracked). No `sorry`. `#print axioms`, run on the main theorem
of each output, gave only `propext`, `Classical.choice` and `Quot.sound`. The output types were copied by script from
`module.toml`, and each is proved from the corresponding main theorem.

| Output | File | Assumes |
|---|---|---|
| `exists` | `ExistsCommutePlace.lean`, follows ⟨1⟩13 to ⟨1⟩19 | `extension` for K = H^{⊗n}, as `Extension` |
| `commute_place` | `ExistsCommutePlace.lean`, follows ⟨1⟩12 | nothing open |
| `unique`, `cut_chart`, `commute_middle` | `UniqueChartMiddle.lean`, proofs of the earlier design review, ported | nothing open |

`ext_iface` checks that the interface type of `short-arc-extension.extension` gives `Extension` (H and K in one universe,
which is the case used). The proofs can be taken over. They import only the definitions and `ArcGeneration`, so the declared
inputs suffice, and Mathlib's `CStarAlgebra.span_unitary` replaces ⟨1⟩5.

**The six points of the task.** Each was read on paper first and is covered by the Lean proofs.

1. *Short arcs, ⟨1⟩1 and ⟨1⟩14.* The proof takes any arc over (a, b) with b − a < δ. If it meets an end c of a middle, an
   integer shift puts c in (a, b), and the arc lies in D_i. No bound on a, b or on the length of the cells enters, so n = 2, the
   seam and very short cells are covered. D_i has length 2(r_i + δ) ≤ 1/4, so it does not wrap. By the choice of δ it stays
   within C_{i−1}, the closed middle i and C_i, and so meets no other middle. D_i and D_{i+1} may overlap inside a core. That is
   harmless, by ⟨1⟩16.
2. *Shift and slots, ⟨1⟩3 and ⟨1⟩15.* `nextCut x (i − 1)` is x_i or x_i + 1, and the left shoulder moves by that integer into
   C_{i−1}. The left shoulder gives a ⊗ 1, hence slot i − 1, and the right one 1 ⊗ a, hence slot i. This agrees with the order
   of the arguments of `placePair (i − 1) i`. For l = r_i + δ the three hypotheses are exactly the two bounds of ⟨1⟩13, at i and at
   i − 1.
3. *Commutation on pieces, ⟨1⟩7 and ⟨1⟩8.* `commute_placePair` asks that the operator commute with M in the first slot and with N
   in the second. ⟨1⟩7 uses it with M = N = A(M_k). In middle against middle the rule is used twice, first at k for the operator
   Place_p(e), then at j for τ_k(b). Only locality of A(M_j) and A(M_k) is needed, so shared slots, also both for n = 2, make
   no difference.
4. *From pieces to arcs, ⟨1⟩4, ⟨1⟩5, ⟨1⟩17.* One argument is extended at a time, with a unitary in the other. The unitary
   lies in A(J') and then in A(I), where the map is a unital star homomorphism, so its value is unitary. The order of the
   quantifiers is right.
5. *Compatibility and extension, ⟨1⟩16 to ⟨1⟩19.* Different charts on I ⊆ J are compared on the cut arcs in I, where both are the map
   of the piece. The hypotheses of `extension` are met in the interface form: a family on the arcs shorter than δ, δ > 0, and
   commutation for disjoint short arcs. For longer arcs in a core or a middle, a smaller arc keeps the same admissible map, and
   `arc-generation.short` gives the clause.
6. *`commute_place`, ⟨1⟩12.* J misses C_i, M_i and M_{i+1}, the last one after the integer shift. The remaining pieces are cores
   j ≠ i (slot j) and middles j with j ≠ i and j − 1 ≠ i (slots j − 1 and j). Slot i is not touched. For n = 1 no such J exists,
   so the missing hypothesis n ≥ 2 is right.

**Statements.** The LaTeX statement of each output says the same as its Lean type, including the cyclic indices, the cases where
n ≥ 2 is assumed and the unitaries W_i in `unique` and `commute_place`, where (T) is not assumed. The interface has the same
hypotheses as the statement in `lamport.tex`. The proof of `exists` uses the implementers only through `extension`, as the remark says.

**Source.** L38 §3 at a19ec78, without the vacuum copy. The source has gaps below 1/16, r_x a sixteenth of the smaller gap, and
charts on the doubled middles. The module allows all circle cuts with r_i < 1/8, and `cut_chart` with l = 2r returns the source's
chart. The construction (3) of the source is the input `extension`.

**Not checked.** `short-arc-extension.extension` itself, the existence of W, and any non-trivial net that satisfies all hypotheses
together.
