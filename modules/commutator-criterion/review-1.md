# Review 1 of commutator-criterion

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol (xhigh). Date: 2026-12-19.

Verdict: ACCEPT

## Findings

1. **minor**, interface, Lean type of `essentially_selfadjoint`: in `hres : ∀ δ > 0, …` nothing fixes the type of $\delta$, and Lean elaborates it to `∀ δ > (0 : ℕ)`. The hypothesis then gives invariance only for $\delta=1,2,3,\dots$, which is weaker than the statement says, and the proof cannot let $\delta\downarrow0$. Write `∀ δ : ℝ, 0 < δ → …`. The prose statement and the proof have real $\delta$ and are right. Repair the type before `db.py accept` locks it.
2. **nit**, same type: `LinearMap.range Q` does not elaborate for `Q : H →L[ℂ] H`. Write `LinearMap.range Q.toLinearMap` in all three places.
3. **nit**, interface: `h1 : Q ≤ 1` is not used, see below. I recommend dropping it from the type and the statement. The result becomes stronger and every intended use still applies. If it stays, Lean will have an unused hypothesis.
4. **nit**, notation: $\overline B$ is written `\conj{B}`, which the database reserves for the complex conjugate, while `\overline` is banned. The closure of an operator has no macro. `self-adjoint` is defined for bounded operators only, but the conclusion is about an unbounded one. An orchestrator should add a notation for the closure (`LinearPMap.closure`) and an entry for self-adjointness of a densely defined operator (`IsSelfAdjoint` on `H →ₗ.[ℂ] H`). The meaning here is unambiguous.

## Checked

- *Statement.* It is the abstract statement of Step 6 of energy.md §3, generalised from $\mathcal E=\bigcap_s\mathrm{Dom}P^s$ to a core $E$ with $PE\subset E$ and $(1+\delta P)^{-1}E\subset E$. $\mathcal E$ has all three properties, so the source statement is a special case. `hcore` is density of $P(E)$ in $H$, which is density of $E$ in $\mathrm{ran}\,Q$ for $\|Px\|$. `hP` is $PE\subset E$. `hC` with $Qv=Bx$ is the bound for $PBx=v$. `Ring.inverse (Q + δ • 1) * Q` is $(1+\delta P)^{-1}$. The cases $H=0$ and $C<0$ (which forces $H=0$) are harmless.
- *<1>1 to <1>4.* Re-derived. $P(E)\subset E$ makes $E$ dense in $H$, so $B$ is closable and $B^*$ is defined. The skew identity uses $Bt,Bx\in D$ and $Pt,Px\in E$, all from the hypotheses. Both extensions come from the single sum bound, so the constant on $D$ is the original $C$.
- *<1>5, <1>6.* With $S=(Q+\delta)^{-1}$ and $R=SQ=QS$: $PRw=Sw$, $\delta Sw=w-QSw$, and $R(1+\delta P)Qv=SQ(Q+\delta)v=Qv$. The strong limit uses only $(1-R_\delta)Qv=\delta R_\delta v$, the norm bound and density.
- *<1>7.* $R_\delta x\in E$, so $BR_\delta x\in D$ and $PR_\delta x\in E$. Every term is in its domain, and the left inverse is applied to $BR_\delta x\in D$.
- *<1>8.* $\langle y,BR_\delta x\rangle=\langle R_\delta w,x\rangle$ uses $R_\delta x\in E$. $\langle R_\delta y,Bx\rangle=\langle B_1R_\delta y,x\rangle$ uses symmetry of the closure on $D$. The sign of the error term is right.
- *<1>9 and QED.* $\delta\|R_\delta K_1R_\delta y\|\le C\|(1-R_\delta)y\|\to0$, and $R_\delta w\to w$ by <1>6. The limits are in norm at a fixed $y\in\mathrm{Dom}B^*$. Only closedness and symmetry of $\overline B$ are used before $B^*=\overline B$ is proved, so the argument is not circular. $\overline B^*=B^*$ is proved and not assumed.
- *$Q\le1$.* The prover is right that it is unused, and the statement holds without it. The order hypothesis enters through $\sigma(Q)\subset[0,\infty)$, which gives the inverse and the two symbol bounds for every $t\ge0$. The source uses $P\ge1$ only to pass from $\|Px\|$ to $\|x\|$, which boundedness of $Q$ replaces.
- *Computation* (a diagnostic). The type was elaborated against Mathlib in `scratch/review-e1/Types.lean`. Finding 1 is read off the printed goal. In `scratch/review-e1/leibniz.py` the identity of <1>7 holds to $10^{-14}$ for 300 random $6\times6$ pairs with $\|Q\|>1$ allowed.
