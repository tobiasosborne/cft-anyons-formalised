# Review 1 of vacuum-scaling-limit
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings
1. **nit**, steps <1>6 <2>1 to <2>3: the interface declares `extended-trace-norm.norm` and `extended-trace-norm.isometry`, but
   the proof never cites them and re-derives the first from the definition. <2>1 is `.norm`. In <2>2, `.isometry` with $V=W=J$ gives
   $\xtnorm D=\xtnorm X<\infty$ at once by \dref{net-dynamics}, so the finite-rank argument is not needed. For Lean: use the two inputs.
2. **nit**, interface: the inputs `trace-norm`, `isometry` and `circle-net` are cited nowhere in the proof or the statement. Drop
   `trace-norm`; the statement could say "net on the circle (\dref{circle-net})".
3. **nit**, output exists: the bound is on $\norm{\ee^{-th_k}}$ in the algebra $\mathfrak A_k$. L42 §2 asks for it only in the representation
   $\sigma$, which is weaker when $\sigma_k$ is not faithful. The choice is right, since $\sigma$ is not among the data, and the
   lower bound that L42 proves for all components gives the algebra bound. The notes should say that the hypothesis is stronger.
4. **nit**, notes: L42 also claims that $\sigma$ is irreducible, that $G$ is the GNS space of the limit vacuum state, and strong
   convergence to $P$ at time zero. No output states these. Say so, so that nobody reads "L42" as covered completely by this module.
5. **nit**, Lean types: `StageTower K H` and `adjoint (j k)` need `CompleteSpace (K k)`, and the types only assume
   `FiniteDimensional ℂ (K k)`. A local instance from `FiniteDimensional.completeSpace` is needed, as elsewhere in the library.

## Checked
Read: interface, definitions, inputs, both proofs, L42 and L57 §1 at a19ec78, and the Lean structures `HeatLimit`, `NetDynamics`,
`StageTower`, `StageTower.Observables`, `IsRotationCovariant` and `stripUnitary`. Nothing was run in Lean.

**Statements.**
- Zero stage: $\norm{E_k}=0$, so $\delta_k=0$ (this is what the maximum with $1$ is for), $X_k=0$ on the zero space is injective,
  and unital maps into $\BH{0}$ cause no trouble. A zero $G$ cannot occur, since $J$ is isometric and $\norm\Omega=1$.
- $M<0$ and $T<0$ are vacuous and treated correctly. In agreement the threshold is independent of $y$, in evolution of $t$.
- No shift of $h_k$ is assumed. An early $\norm{E_k}$ may be large; $\delta_k=\log\max(1,\norm{E_k})$ still gives $X_k\le\one$ for every $k$.
- Self-adjointness of $h_k$ is assumed exactly where it is used (heat\_limit, evolution). exists, unique, agreement and rotation do not need it.
- evolution claims convergence only on the range of $J$, as L57 does.
- An example with $JJ^*\ne\one$, by hand: $\Hlim=\CC$, the trivial net, $X=1$, $\Hst{k}=(\CC^2)^{\otimes k}$, $\Step{k}\psi=\psi\otimes e_0$,
  $\Cmp{k}1=e_0^{\otimes k}$, $\mathfrak A_k$ the full matrix algebra, $\alpha_k(a)=a\otimes\one$, $h_k=k\sum_i(1-p_0)_i$, scalars as
  local algebras. The trace norm in the heat hypothesis is $(1+\ee^{-tk})^k-1\to0$ and $\norm{\ee^{-th_k}}=1$. All hypotheses of exists
  hold and the outputs agree with direct computation. With $h_k-1/k$ instead one finds $\delta_k=1/k$, so the shift is really needed.

**Steps re-derived.**
- exists: the hypotheses of all seven cited outputs are met, including $m\le k$ in the agreement on $j_m\psi$, the universe of $G$, and
  $\sigma_l\circ\alpha_{l,k}=\sigma_k$ from the one-step relation in (iii).
- unique: the chain through $l=\max(m,k)$, and uniqueness from $Uj_k=j'_k$ alone.
- agreement: the bound $2\norm y\norm\eta\le(2\abs M+1)\norm\eta$.
- heat\_limit: $\norm{E_k}=\norm{D_k}\to\norm X\le1$, the identity $j_kX_k\adj{j_k}-D=\ee^{-\delta_k}(D_k-D)+(\ee^{-\delta_k}-1)D$, finiteness
  of $\xtnorm D$, and every field of `HeatLimit`.
- evolution: the sign $g_t(\ee^{-b})=\ee^{-b}\ee^{\ii tb}$, so $\Ug{X_k}{t}=\ee^{\ii t\delta_k}\ee^{\ii t\pi_k(h_k)}$ with the sign of the source;
  $\norm{W_k(t)}\le1$ for all $k$ and $t$, as `represented-agreement.dynamics` asks; removal of the phase at cost $T\delta_k\norm\xi$,
  uniformly in $\abs t\le T$. No lower bound on $h_k$ in $\sigma$ is needed, because $h_k$ is self-adjoint in the algebra.
- rotation: $\pi_k(\rho_k^{q})=\pi_k(\rho_k)^{q}$ also for negative $q$, and all hypotheses of both cited outputs.
