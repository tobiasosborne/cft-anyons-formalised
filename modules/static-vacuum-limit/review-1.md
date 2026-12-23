# Review 1 of static-vacuum-limit
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23. Lamport proof, prose and interface read at bf814470, the database and the other modules at 2d76f896, sources at ef53f4f.
Verdict: ACCEPT

The statement is A22.1 for a net with a finite spin tower, in the form that static-realisation has, and the proof is complete. No blocker, no major, no minor.
The proof rests on static-site-hamiltonian, which is open at this commit. So accepting this proof does not yet prove the result.

## Findings
1. **nit**, step <1>4 and the input `static-site-hamiltonian.main`: on main that output is stated for objects $Y$, $Y'$ of $\cat$ with a standard solution, without the centre. Known. Repair: update the
   type of the input and write "holds for $Y$, $Y'$" for "holds for $D$, $D'$". The step gets easier, since `hD` is no longer passed.
2. **nit**, step <1>11 and the input `lattice-representatives.represents`: this output is stated for the clock code (`siteCode`, letters of the clock) and does not apply to $\Gamma_k$. The step does not use it. It
   gives the whole argument and names the module for comparison only. Repair: drop the input, or say in the notes that only the general form of the argument in that Lean file is imported.
3. **nit**, hypothesis `hD`: after finding 1 it is used once, in <1>7, because `static-stage-tower.static` asks for it. It restricts nothing. The conclusion mentions only $Y'$ and the solution, and by
   `dual-half-braiding.dual` every standard solution for $Y$ and $Y'$ is central for a suitable half-braiding on $Y'$. No repair needed, `lattice-vacuum-limit.site` supplies `hD`.

## Checked
**Order of the choices.** There is no circle.
- `static-schedule.exists` reads: there is $a>0$ for the unit site, then for all $n,d,\tau,R^0$ a schedule. So $a$ depends on the site only.
- The tower of <1>2 comes from the net and `spin-tower-repad.ready`. It fixes $n_k,d_k,K_k,c_k$ and does not see $a$ or a schedule.
- In `static-site-hamiltonian.main` the numbers $n,d,K,\varepsilon,G,T,a$ stand before $\exists\tau,R_0$, and $R,m,b$ after it. So $\tau_k,r_k$ depend on $a$ and stage $k$ of the tower only.
- The schedule of <1>5 then has $\tau=(\tau_k)$, the constant $a$ itself (`W.logBound = a`) and $R_k\ge r_k$. So $m_k\le a(1+\log(n_kR_k))$ holds with the $a$ for which $r_k$ was made, and with one $a$ for all $k$.

**The hypotheses of static-site-hamiltonian.** One by one: $n_k\ge2$ from $n_0\ge2$ and doubling; $d_k\ge1$; $K_k\ge0$; `shift_comp_K` is literally `hKsh` and `isBinShift` is `hsh`; $\varepsilon_k=2^{-k}>0$; $T=k+1\ge1$; $G=c_k$ is free.
The kernel vector: $\norm{T_k\Omega}^2=\ip\Omega{P_k\Omega}=1$ by `P_vacuum` and `norm_vacuum`, $(\one-Q_k)T_k\Omega=T_k(\one-P_k)\Omega=0$, so the heat formula fixes $T_k\Omega$ for every $t\ge0$ and $K_kT_k\Omega=0$. For the
schedule: $m_k>0$, $n_kR_k\ge2$, and the index set of the copies is that of the chain over the links with pairs as types, the same in both.

**The model.** I matched <1>6 and <1>7 with the fields of `StaticVacuumModel`: tower, embeddings, injectivity, intertwining, arcs, $\Lambda_k=\Gamma_kT_k$, $V_k\Gamma_k=\Gamma_{k+1}L_k$, nonnegativity on the sum over all punctures, the unit
ground vector on the neutral ring, the static Hamiltonian at $\tau_k$, terms with norm $\le2R_k^{36}$ on the $2m_k$ sites from $im_k$, period $R_km_k$. None is missing. `HasBands` is (c) with $\varepsilon_k\to0$ and the $c_k$ of the same tower.
The energies off the band go to infinity, since $c_k\ge n_k^2$ and $n_k$ doubles.

**Product codes.** The static code is `groupCode` with one register state. The cited outputs are not tied to the clock: `group-code.apply` is for any copies $g$ and any $\chi$, `site-spin-lift.gate` for any endomorphism of
blocks, `unit-spin-lift` and `unit-code-ring` for any orthonormal copies in any object, `clock-group-code.regroup` and `.rotation` for the bare regrouping. The one exception is in finding 2.

**Lifts, <1>10 and <1>11.** I redid the indices. `unit-spin-lift.norm` has $\sum t_{pq}v_q\adj{v_p}$, so $t$ is the transpose of $F$, with the same norm. The run of `arcOp` at $j$ reads the letters $j,\dots,j+r-1$, as the bins do.
The estimate holds at every puncture, so it bounds the norm in $\StAlg{M_k}$ and not only in $\pi$. The adjoint of the lift is the lift of $\adj F$, and `adjoint_lift` makes $\adj{\varphi_k}$ the lift of $\adj y$. The cell arc of $t_kr$ sites from
$t_kj$ is that of the bins, and it lies in $I$. So all conditions of local-representatives hold with $C=\norm y$.

**Heat, <1>13 to <1>15.** $\ee^{-t\pi(h_k)}-\Lambda_kX^t\adj{\Lambda_k}$ is the error of (d) plus $\ee^{-tc_k}\Gamma_k(\one-Q_k)\adj{\Gamma_k}$, of trace norm at most $\ee^{-tc_k}d_k^{n_k}\to0$ (`tendsto_complement`). For fixed $t$ the window
$[1/(k+1),k+1]$ contains $t$ from some stage on. The bound of the represented heats is 1, because $h_k\ge0$ at all punctures. These are the hypotheses of `vacuum-scaling-limit.exists`, term by term.

**Rotations, <1>12 and <1>16.** The ring rotation and the shift of the bins both send the letter at $i-1$ to $i$. So $U_k^{t_k}\Gamma_k=\Gamma_kS_k$ without an inverse, and $S_kT_k=T_kR(1/n_k)$. The powers
$(\rho_k^{R_km_k})^{q_k}$ are written as in `IsStaticallyRealised`.

**Computed** (matrices, 3 cells, 2 letters, 3 copies of the unit in a cell, random codes and random non-Hermitian $F$ on 2 bins): $\pi(x)\Gamma=\Gamma O$, $\pi(\adj x)\Gamma=\Gamma\adj O$ and $\norm x\le\norm O$ for all three runs, also across the
seam, $U\Gamma=\Gamma S$, and the bound of the heat error. The errors are below 1e-14. This tests the neutral ring only.

**Degenerate cases.** For $d_k=1$ the spin space is one-dimensional, so $P_k$ is the projection onto $\CC\Omega$ and $K_k=0$, and all steps hold. $r=0$ in <1>10 is not used.

**Against the source.** Only what static-realisation asks is claimed. The summable distances of A22.1 and all of A22.2 are left out, and the notes of static-clauses say so. The width $k^2$ of the cutoffs in A22.1 <1>1 serves those
distances only, so its absence here is right.

The references of both texts agree with the inputs, and apart from finding 1 the types of the inputs are those of the cited outputs (compared by script). I ran no Lean.
