# Review 1 of ratio-bank-routing

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, interface type of `contraction`. It uses `fermiDist` and `ρ`, which the database does not name, so a public Lean `def` for either would fail the check. Either register the Fermi distance, or inline it as `2π/n * Metric.infDist j {x | ∃ k : ℤ, x = n/4 + k * (n/2)}` (the set from step <1>6) and write out $\varrho$.
2. **minor**, interface type of `contraction`. `ρ (a / b) < 1` stands after the hypotheses on `j`, `q` and `hne`, while the statement asserts it unconditionally. Make it a separate conjunct or lemma that depends on `d` alone.
3. **nit**, interface type of `route`. The Fermi-coordinate form is missing. It is a substitution, so mark it as derived or add it.
4. **nit**, interface. `boundary-twist` is declared but never cited in the Lamport proof.

## Checked

- *Routing.* I rederived both runs, with closed endpoints. For $a<j\le2a-h$ the run 1 label is $(j-2a)-D+2b=j+D$. For $-2a+h\le j\le-a$ the representative $j+N$ has run 1 coordinate $j+2a\in[h,a]$ and fine label $j-D+M$. The mode $j=a$ is in run 0, and $j=-a$ is represented by $3a$ in run 1. The Fermi form at $|j_F|=a-h$ gives exactly the closed ends of the two intervals.
- *Contraction.* The Fermi labels form $n/4+(n/2)\mathbb Z$, so $d_n$ has period $n/2$. This removes both the run shifts and the choice of representatives of $j$ and $q$. For $|x|\ge h$ the ratio is exactly $u$, also where $d_N(j)=0$ at either Fermi point. For $|x|<h$ the two images have index distances at most $a\pm x$, so $u(a+h)/(a-h)$ is a bound whichever coefficients vanish.
- *Constant.* $h/a=(1-u)/4$ gives $\varrho(u)=u(5-u)/(3+u)$, and $1-\varrho(u)=(1-u)(3-u)/(3+u)>0$.
- *General cutoff.* Only $G=0$ on $x\le-1$ and $G=1$ on $x\ge1$ are used. Coefficients of either sign, or zero, in the mixing region do no harm, because only the support of the image enters.
- *Numerics* (a diagnostic, not a proof). In the 166 cases described in the review of `ratio-bank-unitary`, with $h$ and $-h$ on the grid among them, I tested all $j\in[-2N,2N]$ and $q\in(-M,M]$. Routing held to $10^{-14}$. The contraction bound held everywhere, with largest ratio $0.979$ of the bound.
- *Source.* Agrees with W42 item 3 and its proof at `277bbb3`.
