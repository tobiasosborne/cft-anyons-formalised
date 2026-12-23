# Review 1 of two-branch-local-equivalence

Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

Read at 98d94861.

## Findings

1. **nit**, prose, first page. "The map $R$ is not good" is stated without a proof. It is not used, and the remark in the Lamport proof only says that nothing is claimed about $R$. Say the same in the prose: "$R$ is not known to be good here."
2. **nit**, for Lean. The two case distinctions in ⟨1⟩3 exist as `exists_turns_of_notMem` and `exists_larger_turns` in `Results/Nets/RamondLocalEquivalence.lean`, and the estimate of ⟨1⟩8 as `summable_norm_I_smul_sub`, but all three are `private`. The last one is stated for $h\oplus h$ on both sides, so it does not fit $G\colon h\to h\oplus\CC$ as it stands. Generalise and share them instead of copying. `exists_almost_complex_pairs` gives the pairs directly for the interval $(l,l')$, so the arcs $K_n$ are not needed in Lean.

There is no blocker, major or minor.

## Checked

- **The statement.** It is what §3 of the plan asks for, and it is true by the argument below. The Lean type agrees with the text in the order of the factors, in the quantifiers and in the direction of $W$, and `ising-chain-local-limit` takes it with the same type. $\TurnPt a$ may be an endpoint of $I$, and the proof covers both endpoints.
- **Good maps, ⟨1⟩1 and ⟨1⟩2.** $D_A(\ii x)=-\ii D_Ax$, and $\RePart\ip{D_Az}w=\RePart\ip z{D_Qw}$ with both signs. The Bessel inequality needs only real orthonormal vectors. The bound is $2\sum_k\norm{D_QE_k}^2$. `basis` and `symm` have sums in $[0,\infty]$, `comp` has `Summable`, which is the same for squares of norms. All targets are complete.
- **The arcs, ⟨1⟩3.** If $c'<a+1$: $p_0=b$ and $q_0<a+1\le p_0+1$. If $c'=a+1$: $a=c'-1<b$ and $q_0=a+1<p_0+1$. All lifts lie in $(a,a+1)$, where the turn point is injective, so disjoint intervals give disjoint arcs, and $\TurnPt a\notin J$. The arcs $K_n$ are shorter than one turn and lie in $J$.
- **The pairs, ⟨1⟩4.** They are in branch 1, which has no conjugation, so $\ii v_n-v'_n=(0,\ii g_n-g'_n)$. Orthogonality holds for all four kinds of products at $m\ne n$, for $v_n$ and $v'_n$ by `pairs`, and against $\TwoBrSp I$, always for the real inner product and by `arc_compl`.
- **The two conjugations, ⟨1⟩5.** $D_{S'}x=\conj{D_S\conj x}$ holds exactly, because $\ii\conj u=\conj{-\ii u}$ and $\conj{\ii x}=-\ii\conj x$. The Hilbert–Schmidt sum over $\delta_m$ is therefore the same as for $S$, since $\conj{\delta_m}=\delta_m$. No single conjugation is left in $M$, and $Mp=(\conj y,z)$ is what the definition of the periodic vector needs.
- **The zero coordinates, ⟨1⟩6 and ⟨1⟩7.** $\Phi$ is isometric and onto with the stated preimage. It is complex linear on $u_0=z_0=0$, so only the two vectors $(\delta_0,0)$ and $(0,\delta_0)$ count, each with $\norm{D_\Phi}^2=2$. On $\TwoBrSp J$ the numbers $y_0$ and $z_0$ are real by `ramond-one-particle.cut`, so $w=0$ and the first entry is $y_0-\ii z_0$, with the sign of `IsTwoBranchPeriodicCut`.
- **Absorption, ⟨1⟩8 to ⟨1⟩11.** $(\ii\gamma_n-\gamma'_n,0)=\ii D_Gv_n+G(\ii v_n-v'_n)$ is right. It needs $v_n,v'_n\in\TwoBrSp J$, which holds, and not that $R$ is good. All hypotheses of `absorption` hold, including the mixed products, and the basis of $h$ is numbered by $\NN$. The summand $\CC$ is not dropped: $\theta$ is a complex-linear shift of $h\oplus\CC$ onto $h$, so $\Lambda$ is onto. $\Lambda(Rp,0)=Rp$ needs only $T(Rp)=(Rp,0)$ and $\theta(0,0)=0$. All compositions have matching spaces.
- **The unitary, ⟨1⟩12, ⟨1⟩13 and the QED.** `shale-stinespring.exists` is used for $R'$, which is onto and good. In the odd case $e'=R'v_0$ is a unit vector orthogonal to all $Rp$, $c(e')c(g)=c(rg)c(e')$, and $rR'p=-Rp$, so the two signs cancel in $c(Rp)c(Rp')$. `odd_part` gives $U'j(H)\subseteq j(H)$, and `even_or_odd` for $rR'$ and $U'$ then gives $V$ onto, because $\Omega\in j(H)$ excludes the other case. $W=V^{-1}$ has the direction of the statement.
- **Interface.** Compared by a script: every declared input is cited and every cited one is declared, the types are those of the outputs, and the statement is the same in both files. All inputs are verified except `two-branch-periodic-cut.map`, which is accepted. No literature truth is used. `db.py check` is ok.
- **Numerical checks**, own code, straight from the definitions of the vectors (4096 points, `scratch/review-g16/tble_kernel.py` and `tble_algebra.py`).
  - Local equivalence needs a Hilbert–Schmidt difference of $\ImPart\ip{Rp}{Rp'}$ and $\ImPart\ip p{p'}$ on localised vectors. For an arc of $0.5$ turns the squared norm with 16, 32, 64, 128 sine functions per branch is 0.5304, 0.5459, 0.5538, 0.5578. The exact value is 0.0618 from the kernel $\tan(\pi u/2)$ plus $0.5$ from the two zero modes. For $0.9$ turns it is 2.674, 2.832, 2.918, 2.962 with the exact value 3.007.
  - Control: with one conjugation of the first branch dropped the same numbers for $0.5$ turns are 56.8, 119.7, 246.6, 501.5. They double with the number of functions.
  - $\RePart\ip{Rp}{Rp'}=\RePart\ip p{p'}$ up to $2\cdot10^{-9}$.
  - Almost complex pairs of branch 1 on arcs of 0.2, 0.1, 0.05 and 0.025 turns have images with $\norm{\ii Rv-Rv'}$ of the same size as $\norm{\ii v-v'}$, between $10^{-8}$ and $3\cdot10^{-6}$.
  - On the Fock space of $\CC^3$ with a random orthogonal $R'$ of determinant $1$ and $-1$, the implementer is even and odd. In both cases the construction of ⟨1⟩13 gives a unitary $V$, and the identity of the statement holds up to $2\cdot10^{-14}$ for random $p,p'$ orthogonal to $e$.
- Lean was not run.
