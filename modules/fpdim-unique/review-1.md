# Review 1 of fpdim-unique

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, typography, steps <2>1 and <1>3 and the prose. The wrappers `{\catcode95=12\relax\mref{...}}` are unnecessary, since `\mref` already detokenizes its argument and other modules use it with underscores. Write `\mref{fusion-ring-duality.frobenius_right}`.

## Checked

- **Definition.** `fp-dimension` is a character with strictly positive basis values. By EGNO Prop. 3.3.6 (1) and (3), read in the authors' PDF (egnobookfinal.pdf), FPdim is a ring homomorphism and is the unique character nonnegative on the basis, with strictly positive values there. So the predicate characterises the usual FPdim. Existence is EGNO 3.3.6, as the entry says, and no output here assumes it: `nonneg_pos` is unconditional, and the others take $d$ as a hypothesis. That hypothesis is satisfiable (examples below).
- **Step <1>1.** The unit coefficient of $b_xb_{x^\vee}$ is 1 and $\chi(1)=1$; the remaining terms are nonnegative.
- **Step <1>2.** The coefficient of $b_w$ in $Sb_z$ is $\sum_xN_{xz}^w=\sum_xN_{w,z^\vee}^x$, a correct use of `frobenius_right`. It is positive because $d(b_wb_{z^\vee})>0$. The min-ratio inequality gives $d'(S)\ge d(S)$ with the right direction and constants, the exchange of $d$ and $d'$ is legitimate because the claim is for every ordered pair, and the equality case uses strict positivity of $a_w(z)$ for every $w$. The unit label gives $c=1$. The minimum exists since the label set is finite and nonempty.
- **Steps <1>3, <1>4.** $X\mapsto d(X^\vee)$ is multiplicative by `dual_anti` and commutativity of $\mathbb R$, and its basis values $d_{x^\vee}$ are positive. Then $d_x^2=d_xd_{x^\vee}\ge1$ is correct.
- No commutativity of $R$ is used. Both module inputs are used as their interfaces state them, and there is no cycle.
- **Computed.** Positivity of all coefficients of $Sb_z$, $d_{x^\vee}=d_x$ and $d_x\ge1$ hold for $\mathbb Z[S_3]$, the Haagerup ring with $d_\rho=(3+\sqrt{13})/2$, $\mathbb Z[\mathbb Z/3]$, Fibonacci and $\mathbb Z$. The sign character of $S_3$ and the conjugate characters of Haagerup and Fibonacci take a negative value, consistent with uniqueness.
- The Lamport file compiles against the shared preamble.
