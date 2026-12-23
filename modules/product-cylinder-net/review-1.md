# Review 1 of product-cylinder-net
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

There is no upstream row. The statements were judged on their own and against part (full) of `uniform-inverse-completely-rational.clauses`.

## Findings
1. **minor**, `module.toml`, output `tensor`, field `type`: the string runs on into the Lean proof and stops in the middle
   (`where dynamics := … additive := … implementers`). Cut it after `IsCompletelyRationalVacuumNet (A.tensor B) T (HilbertTensor.map X Y)`, before
   the module is accepted and the interface is locked. The statement itself is right.
2. **nit**, outputs `mobius` and `time`, field `type`: a stray line with only `:` before the conclusion. Join the lines.
3. **nit**, output `arcs`: only the underlying nets on the circle are used, no covariance. The statement could be made for two nets on the circle. As it stands it is
   true and enough for the example.

## Checked
- **Orientation.** With $(a_R,a_L)=(t-x,t+x)$ time adds $s$ to both coordinates, so both factors turn by $+s$. The generator $-\log X$ is nonnegative and
  $\Ug{X}{s}$ is $\ee^{\ii s(-\log X)}$, so the Hamiltonian is $L_0+\bar L_0$. Rotating the time-zero circle by $x$ turns adds $2\pi x$ to $a_L$ and subtracts it from
  $a_R$: $U_A(+2\pi x)\otimes U_B(-2\pi x)$. The left arc goes with $A$ and $g_L$, the right arc with $B$ and $g_R$, in the statement, the proof and the Lean type
  (`Prod.map φR φL`, first coordinate $a_R$). Computed: the matrix of $\NetRot{s}$ multiplies the Cayley coordinate by $\ee^{\ii s}$, and $x\mapsto-x$ inverts it.
- **Time-zero net, <1>7.** The points of $O_I$ at time zero are $(-\theta,\theta)$ with $e(\theta)\in I$, so the arcs are $I$ and the reflected arc, and the net is
  $A\boxtimes\overline B$. With `reflected-net.main` its rotations are $x\mapsto U_B(\NetRot{-2\pi x})$, as in $R$.
- **`hypotheses` against part (full).** That part asks for three things: the time-zero net with the given unitaries and heat is completely rational,
  `IsMobiusCovariant`, and `IsTimeCovariant (stripUnitary X)`. The output gives exactly these for `HilbertTensor.map X Y`, with nothing missing and nothing added. The
  hypotheses on $A$ and on $B$ are those of part (chiral).
- **`tensor`.** All six clauses are there, each from an input whose hypotheses are met. $H$ and $K$ share a universe because of the split property.
- **Conjugation, <1>1.** Re-derived from the bicommutant. Both inclusions are needed and given.
- **`implements`, `mobius`, `time`.** $e(\varphi(\theta))=g\,e(\theta)$ in each coordinate, then covariance. Continuity of the lifts is not used.
- **A proper arc is regular open, <1>9.** The complement of a proper arc has an interior point $p$, which is what excludes the circle without one point. The argument with
  the two components of the circle without $p$ and $q$ is complete.
- **The arc that misses $\LeftArc{O'}$, <1>10.** $I$ without the closure of $J$ is open and, by <1>9, not empty. The small arc $L$ is proper since $2\delta<2\pi$.
- **`arcs`, <1>12 and <1>13.** $a\otimes1$ lies in the algebra of $O'$, $b\otimes1$ commutes with its generators and so with all of it, and the vacuum of the other factor separates.
  Both sides were checked separately.
- **Remark.** The translation by $(2\pi,2\pi)$ fixes both arcs. It moves every double cone: an overlap with the deck translate number $k$ would need $|1-k|<1$ and $|1+k|<1$.
- **Words.** Tensor product of two chiral halves, not the diagonal theory, nothing on sectors: said in the notes, the prose and the remark.

For the Lean prover: `DoubleCone.leftArc_image` and `DoubleCone.rightArc_image` are <1>2.

For the orchestrator: the inputs `reflected-net`, `tensor-implementers` and `tensor-two-interval` were still `draft` when this was read. The verdict takes their statements as given.
