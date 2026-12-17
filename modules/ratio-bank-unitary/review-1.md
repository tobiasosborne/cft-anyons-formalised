# Review 1 of ratio-bank-unitary

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, interface type of `blocks`. The type leaves out two parts of the statement: the determinant $e^{i\varphi(j)}$, and that the block columns have no component outside their two rows. The second follows from `unitary`, but it is easier to state and use as two equations: `d.map α (planeWave N (j + 2δa)) = cos t • planeWave M (j - D + 2δb) + sin t • planeWave M (j + D + 2δb)`, and likewise for the detail column at `j + D`.
2. **nit**, interface. `boundary-twist` is declared but never cited in the Lamport proof. Cite it where $\alpha$ is introduced, or drop it.

## Checked

- *Definition.* (B1)–(B3) of `ratio-bank` define the map consistently. The coarse labels run once through $(-a,3a]$. The intervals of (B2) and (B3) are disjoint with union $[-D+h,D+h)$, of length $2D$. Every input class therefore gets exactly one rule. At the excluded label $q=D+h$, (B3) would give $t=\pi/2$, $e^{i\varphi}=-1$ and the image $\mathsf e^M_{q-2D+2\delta b}$, which is what (B2) gives at the representative $-D+h$. At $q=D-h$, (B3) would also agree with (B2). So the endpoint convention does not affect the map.
- *Windows.* I rederived the partition of $(-b,b]$ into $(-b,-D-h]$, $(-D-h,-D+h)$, $[-D+h,D-h]$, $(D-h,D+h)$, $[D+h,b]$. It needs only $0<h<\min(a,D)$ and $a+D=b$. The labels $\pm h$ are single entries, $-a$ and $-b$ are excluded, and $a$ and $b$ are included.
- *General cutoff.* The proof uses $G=0$ on $x\le-1$ and $G=1$ on $x\ge1$, and only that $G$ is real in between. Smoothness, monotonicity, bounds and the symmetry $G(-x)=1-G(x)$ are not used. This matches the more general statement.
- *Steps.* All ten steps and the QED were rederived, including both first-label formulas in <1>1 and the determinant in <1>8.
- *Numerics* (a diagnostic, not a proof). For all $1\le a<b\le8$, $G$ took random values in $[-5,5]$ (symmetrised) inside $(-1,1)$. The twists were $1,\frac12,\frac17,\frac9{10}$ and the two that put $h$ or $-h$ on the grid, hence also $D\pm h$. Labels were exact rationals. The input basis, unitarity and the image of each run held to $10^{-14}$ in all 166 cases.
- *Source.* Agrees with W42 items 1 and 2 and their proofs at `277bbb3`.
