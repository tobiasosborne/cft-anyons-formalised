# Review 1 of uniform-inverse-mobius-net

Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.

Verdict: ACCEPT

## Findings

1. **nit**, statement of finite_index: "These two are the literature truths" is slightly loose for the second one. The database takes the dual
   of two arcs with bounded arcs only, while the source (Longo and Xu) includes the arc through infinity. The dual here can only be larger, so
   finite index here implies finite index there, and the assumption still follows from the truth. The sentence is taken over from the verified
   `conformal-net-hypotheses.uniform_finite_index`. No change is needed here.

No blocker, no major and no minor.

## Checked

**Both statements against `conformal-net-hypotheses`**, by a word diff of the interfaces and by reading.
- `main` against `uniform`. Type: the only difference is that `A.toCircleNet.IsHaagDual →` is gone. Words: "and Haag dual" and the clause "let
  the net on the circle of A be Haag dual" are gone. The reference to `local-mobius-net-to-circle-net` stood in that clause and has moved to the
  next mention of the net on the circle.
- `finite_index` against `uniform_finite_index`. Type: the only difference is that the hypothesis `∀ B, … → B.toCircleNet.IsHaagDual` is gone.
  Words: "three" is now "two" in both places, "every B is Haag dual" and the truth `mobius-net-modular-structure` are gone, and the same
  reference is added.
- The order of the quantifiers is unchanged: D′ and the solution before the Hilbert space and the net. The remaining hypotheses, the three
  properties of X and the limits (chiral nets, vacuum only, sectors not compared with Z(𝒞)) are unchanged.

**Copies.** The types of the inputs `uniform`, `uniform_finite_index` and `haag_dual` equal the outputs they cite. Both output types occur word
for word in the Lean file of the worktree. The TeX statements equal those of the interface. `scripts/tex.sh` succeeds.

**Proof.** Step 1: `mobius-net-haag-duality.main` holds for every local Möbius-covariant net, so in particular for every local conformal net
on every H. It has no hypothesis that would have to be added here. Steps 2.1 and 2.3 are the two cited outputs, and steps 2.2 and 2.4 discharge
exactly the hypothesis of Haag duality. The two literature truths are named but not used in a step, and the remark says so.

**Input.** `mobius-net-haag-duality.main` is a draft, not accepted yet. I took it as given, and it does not look false. It assumes no unique vacuum, and that
is right in the degenerate case too: if U is trivial, all A(I) coincide and are abelian by locality, and with a cyclic vacuum the algebra is
maximal abelian, so A(I)′ = A(I) = A(I′).
