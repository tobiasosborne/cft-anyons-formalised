# Review of majorana-even-net
Module: majorana-even-net. Commit of the reviewed text: d742ce1c (text of 05191186, worktree diffeo).
Reviewer: Claude Opus 5.6 (high). Date: 2026-12-23.
Review of the additions of 2026-12-23 only: the last sentence of `net` and steps 1.19, 1.23 to 1.26.
Verdict: ACCEPT

## Findings
None.

## Checked
- Old parts. The other claims of `net`, the output `noncommutative` and steps 1.1 to 1.18, 1.20 to 1.22 are unchanged. 1.19 now excludes the last sentence and fixes that the representation is the U of 1.5, which 1.25 needs. The new sentence is about the same net A.
- Statement. It holds for every bounded complex-linear r and bounded W that satisfy the premises. Neither is assumed isometric or invertible.
- 1.23, rigidity. Clause (c) of `spinor-mobius.exists` is for every set S, so T = u(g)^-1 r keeps the space of S for every S, as `majorana-space-rigidity.scalar` asks. Only the direction "x in V_S implies rx in V_mS" is used.
- 1.23, the scalar. c(rf)^2 = |rf|^2 = a^2 for f = δ_0, and W = c(rf)^2 W = a^2 W at Ω gives a^2 = 1. This excludes a = 0 and needs no isometry of r.
- 1.24, both representatives. For a = -1 it passes to -g, with u(-g) = u(-1)u(g) = -u(g) by (a) and [-g] = [g]. So r = u(g) for one of the two representatives of m.
- 1.25, the sign on the even part. W = Γ(u(g)) for that representative, and 1.5 holds for every representative, because Γ(u(-1)) is 1 on the range of j. So the result does not depend on the choice.
- Direction. r maps the space of S to that of mS and belongs to U(m), not to its inverse.
- The note is right: such r and W exist (u(g) and its second quantisation), so the clause determines U(m).
- The new inputs are declared, with the current type of the rigidity output.
