# Review 1 of cyclic-hamiltonian

Reviewer: Gemini 4 Neon. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, step $\langle 1\rangle 5$. The proof cites "the real argument criterion of $\langle 1\rangle 4$", referring to the elementary fact $\mathrm{e}^{2\pi\mathrm{i}x} = 1 \iff x \in \mathbb{Z}$ ($x \in \mathbb{R}$), which appears inside the proof body of $\langle 1\rangle 4$ rather than in its claim. State the criterion directly in $\langle 1\rangle 5$ instead of citing inside the proof of $\langle 1\rangle 4$.

## Statement against interface

Compared against `modules/cyclic-hamiltonian/module.toml` and A2 items 2–4 of `research/annulus-lattice.md` (commit `277bbb3`):

- **`hamiltonian`**: `module.toml` quantifies over finite-dimensional complex Hilbert space $H$ (possibly zero), unitary $U$, $M \ge 1$ (`[NeZero M]`), $b : \mathbb{Z}/M \to (H \to_L H)$ self-adjoint with $b_{j+1}U = U b_j$, concluding `IsSelfAdjoint (∑ j, b j) ∧ Commute (∑ j, b j) U`. `lamport.tex` matches quantifier by quantifier.
- **`momenta`**: `module.toml` quantifies over unitary $U$, $M \ge 1$, $s_0 \in \mathbb{R}$ with $U^M = \mathrm{e}^{2\pi\mathrm{i}s_0}\mathbf{1}$, concluding: (i) for all $m \in \mathbb{Z}$, $\Pi_{s_0+m}$ is an orthogonal projection (`IsStarProjection`), $\Pi_{s_0+m+M} = \Pi_{s_0+m}$, and $U\Pi_{s_0+m} = \mathrm{e}^{2\pi\mathrm{i}(s_0+m)/M}\Pi_{s_0+m}$; (ii) for all $m, m' \in \mathbb{Z}$ with $M \nmid (m - m')$, $\Pi_{s_0+m}\Pi_{s_0+m'} = 0$; (iii) for all $m \in \mathbb{Z}$, $\sum_{r=0}^{M-1}\Pi_{s_0+m+r} = \mathbf{1}$; (iv) for all $T$ commuting with $U$ and all $s \in \mathbb{R}$ (not restricted to $s_0 + \mathbb{Z}$), $T$ commutes with $\Pi_s$. `lamport.tex` matches every quantifier and clause.
- **`semigroup`**: `module.toml` quantifies over unitary $U$ and self-adjoint $D$ with $DU = UD$, defines $A(t,l) = \mathrm{e}^{-tD} U^l$ for all $t \in \mathbb{R}$ (including negative $t$) and $l \in \mathbb{Z}$ (including negative $l$), and asserts $A(0,0) = \mathbf{1}$, $A(t,l)A(t',l') = A(t+t',l+l')$, $A(t,l)^* = A(t,-l)$, $A(t,l)^*A(t,l) = A(2t,0)$, and $A(t,0)$ positive (`IsPositive`) for all $t \in \mathbb{R}$. `lamport.tex` matches quantifier by quantifier.
- **`norm`**: `module.toml` quantifies over unitary $U$ and self-adjoint $D$ (no commutation assumed, no explicit $H \ne 0$ assumed), all $m \in \mathbb{R}$ with `IsLeast (spectrum ℝ D) m`, all $t \ge 0$, and all $l \in \mathbb{Z}$, concluding $\|\mathrm{e}^{-tD}U^l\| = \mathrm{e}^{-tm}$. `lamport.tex` matches quantifier by quantifier.
- **`sectors`**: `module.toml` quantifies over unitary $U$, $M \ge 1$, $s_0 \in \mathbb{R}$ with $U^M = \mathrm{e}^{2\pi\mathrm{i}s_0}\mathbf{1}$, arbitrary $D$ (neither self-adjointness nor commutation assumed), all $t \in \mathbb{R}$, all $l \in \mathbb{Z}$, and all $m \in \mathbb{Z}$, concluding $\mathrm{e}^{-tD}U^{l+M} = \mathrm{e}^{2\pi\mathrm{i}s_0}\mathrm{e}^{-tD}U^l$ and $\mathrm{e}^{-tD}U^l\Pi_{s_0+m} = \mathrm{e}^{2\pi\mathrm{i}(s_0+m)l/M}\mathrm{e}^{-tD}\Pi_{s_0+m}$. `lamport.tex` matches quantifier by quantifier.

## Step by step

- **$\langle 1\rangle 1$ — CORRECT.**
  - *Recomputed derivation:* By linearity of the adjoint and $b_j^* = b_j$, $(\sum_{j\in\mathbb{Z}/M} b_j)^* = \sum_j b_j^* = \sum_j b_j$. Since $j \mapsto j+1$ is a bijection on $\mathbb{Z}/M$ with inverse $j \mapsto j-1$ (also for $M=1$, where $0+1=0$), $(\sum_j b_j)U = (\sum_j b_{j+1})U = \sum_j b_{j+1}U = \sum_j U b_j = U\sum_j b_j$. Holds on $H=0$ as well.
  - *Hypotheses met:* Uses `\dref{self-adjoint}` for each $b_j$, $M \ge 1$, and $b_{j+1}U = Ub_j$ (does not even need unitarity of $U$).

- **$\langle 1\rangle 2$ — CORRECT (via $\langle 2\rangle 1$, $\langle 2\rangle 2$, $\langle 2\rangle\textsc{qed}$).**
  - **$\langle 2\rangle 1$ — CORRECT.**
    - *Recomputed derivation:* With $\lambda_s = \mathrm{e}^{2\pi\mathrm{i}s/M}$ and $s = s_0 + m$ ($m \in \mathbb{Z}$), $\lambda_s^M = \mathrm{e}^{2\pi\mathrm{i}(s_0+m)} = \mathrm{e}^{2\pi\mathrm{i}s_0}\mathrm{e}^{2\pi\mathrm{i}m} = \mathrm{e}^{2\pi\mathrm{i}s_0}$. Since $s \in \mathbb{R}$, $|\lambda_s| = 1$, so $V_s = \lambda_s^{-1}U$ is unitary ($V_s^*V_s = |\lambda_s|^{-2}U^*U = \mathbf{1} = V_sV_s^*$) and $V_s^M = \lambda_s^{-M}U^M = \mathrm{e}^{-2\pi\mathrm{i}s_0}\mathrm{e}^{2\pi\mathrm{i}s_0}\mathbf{1} = \mathbf{1}$. For $a \in \{0,\dots,M-1\}$, $V_s^a = \lambda_s^{-a}U^a = \mathrm{e}^{-2\pi\mathrm{i}sa/M}U^a$, matching the minus sign in `\dref{momentum-projection}`: $\Pi_s = M^{-1}\sum_{a=0}^{M-1} V_s^a$.
    - *Hypotheses met:* $M \ge 1$, $s_0 \in \mathbb{R}$, $m \in \mathbb{Z}$, $U$ unitary, $U^M = \mathrm{e}^{2\pi\mathrm{i}s_0}\mathbf{1}$, `\dref{momentum-projection}`.
  - **$\langle 2\rangle 2$ — CORRECT.**
    - *Recomputed derivation:* $V_s\Pi_s = M^{-1}\sum_{a=0}^{M-1} V_s^{a+1} = M^{-1}(\sum_{b=1}^{M-1} V_s^b + V_s^M) = M^{-1}(\sum_{b=1}^{M-1} V_s^b + V_s^0) = \Pi_s$ using $V_s^M = \mathbf{1}$ (for $M=1$: $V_s\Pi_s = V_s^1 = \mathbf{1} = V_s^0 = \Pi_s$). Induction on $a \in \mathbb{N}$ gives $V_s^a\Pi_s = \Pi_s$, so $\Pi_s^2 = M^{-1}\sum_{a=0}^{M-1} V_s^a\Pi_s = \Pi_s$. Since $M^{-1} \in \mathbb{R}$ and $V_s$ is unitary, $(V_s^a)^* = V_s^{-a} = V_s^{(-a)\bmod M}$ (as $V_s^M = \mathbf{1}$), and $a \mapsto (-a)\bmod M$ permutes $\{0,\dots,M-1\}$ (fixing $0$ and swapping $a \leftrightarrow M-a$ for $1 \le a \le M-1$), giving $\Pi_s^* = \Pi_s$.
    - *Hypotheses met:* Uses $V_s$ unitary, $V_s^M = \mathbf{1}$, and $\Pi_s = M^{-1}\sum_{a=0}^{M-1} V_s^a$ from $\langle 2\rangle 1$.
  - **$\langle 2\rangle\textsc{qed}$ — CORRECT.**
    - *Recomputed derivation:* $\Pi_s^2 = \Pi_s$ and $\Pi_s^* = \Pi_s$ from $\langle 2\rangle 2$ give orthogonal projection; multiplying $V_s\Pi_s = \Pi_s$ by $\lambda_s$ gives $U\Pi_s = \lambda_s\Pi_s = \mathrm{e}^{2\pi\mathrm{i}s/M}\Pi_s$; $\lambda_{s+M} = \mathrm{e}^{2\pi\mathrm{i}(s+M)/M} = \mathrm{e}^{2\pi\mathrm{i}s/M}\mathrm{e}^{2\pi\mathrm{i}} = \lambda_s$ leaves $V_s$ and the defining average unchanged, so $\Pi_{s+M} = \Pi_s$.
    - *Hypotheses met:* $\langle 2\rangle 2$ and $\lambda_s = \mathrm{e}^{2\pi\mathrm{i}s/M}$.

- **$\langle 1\rangle 3$ — CORRECT.**
  - *Recomputed derivation:* For $M \ge 1$ and $z \in \mathbb{C}$ with $z^M = 1$: if $z=1$, $\sum_{a=0}^{M-1} 1^a = M$; if $z \ne 1$, $(1-z)\sum_{a=0}^{M-1} z^a = z^0 - z^M = 1 - 1 = 0$, and dividing by $1-z \ne 0$ gives $0$. At $M=1$, $z^1=1$ forces $z=1$ and sum $1=M$.
  - *Hypotheses met:* $M \ge 1$, $z^M = 1$.

- **$\langle 1\rangle 4$ — CORRECT.**
  - *Recomputed derivation:* By $\langle 1\rangle 2$ and induction on $a \in \mathbb{N}$, $U^a\Pi_{s'} = \lambda_{s'}^a\Pi_{s'}$. Substituting into `\dref{momentum-projection}` gives $\Pi_s\Pi_{s'} = M^{-1}(\sum_{a=0}^{M-1} (\lambda_{s'}/\lambda_s)^a)\Pi_{s'}$. With $z = \lambda_{s'}/\lambda_s = \mathrm{e}^{2\pi\mathrm{i}(s'-s)/M}$ and $s' - s = m' - m \in \mathbb{Z}$, we have $z^M = \mathrm{e}^{2\pi\mathrm{i}(m'-m)} = 1$, and $z = 1 \iff (m'-m)/M \in \mathbb{Z} \iff M \mid (m-m')$. By $M \nmid (m-m')$, $z \ne 1$, so $\langle 1\rangle 3$ yields $\sum_{a=0}^{M-1} z^a = 0$ and $\Pi_s\Pi_{s'} = 0$. (At $M=1$, $M \nmid (m-m')$ is vacuous.)
  - *Hypotheses met:* `momenta` hypotheses for $\langle 1\rangle 2$, $z^M = 1$ and $z \ne 1$ for $\langle 1\rangle 3$.

- **$\langle 1\rangle 5$ — nit (see Finding 1; mathematically CORRECT).**
  - *Recomputed derivation:* Expanding `\dref{momentum-projection}` and exchanging the two finite sums over $r, a \in \{0,\dots,M-1\}$,
    $$\sum_{r=0}^{M-1}\Pi_{s+r} = \frac{1}{M}\sum_{a=0}^{M-1}\mathrm{e}^{-2\pi\mathrm{i}sa/M}\left(\sum_{r=0}^{M-1}\bigl(\mathrm{e}^{-2\pi\mathrm{i}a/M}\bigr)^r\right)U^a.$$
    For each $a \in \{0,\dots,M-1\}$, $z_a = \mathrm{e}^{-2\pi\mathrm{i}a/M}$ satisfies $z_a^M = \mathrm{e}^{-2\pi\mathrm{i}a} = 1$, and $z_a = 1 \iff -a/M \in \mathbb{Z} \iff a = 0$ (since $0 \le a \le M-1$). By $\langle 1\rangle 3$, the inner sum is $M$ at $a=0$ and $0$ for $1 \le a \le M-1$, leaving $M^{-1}\cdot 1 \cdot M \cdot U^0 = \mathbf{1}$ (including $M=1$).
  - *Hypotheses met:* `\dref{momentum-projection}` and $\langle 1\rangle 3$ ($M \ge 1$, $z_a^M = 1$). (Only the cross-reference to an inline fact inside the proof of $\langle 1\rangle 4$ is a nit.)

- **$\langle 1\rangle 6$ — CORRECT.**
  - *Recomputed derivation:* $TU = UT$ gives $TU^a = U^a T$ for all $a \in \mathbb{N}$ by induction ($a=0$ trivial; $TU^{a+1} = U^a T U = U^{a+1} T$). By bilinearity of operator multiplication, $T$ commutes with the finite linear combination $\Pi_s = M^{-1}\sum_{a=0}^{M-1} \mathrm{e}^{-2\pi\mathrm{i}sa/M} U^a$ for every $s \in \mathbb{R}$.
  - *Hypotheses met:* $TU = UT$, $M \ge 1$, `\dref{momentum-projection}`.

- **$\langle 1\rangle 7$ — CORRECT.**
  - *Recomputed derivation:* By the finite-dimensional spectral theorem on the complex Hilbert space $H$, self-adjoint $D$ has an orthonormal eigenbasis $(e_a)$ (empty if $H=0$) with real eigenvalues $d_a$. For each $t \in \mathbb{R}$, $(-tD)^k e_a = (-td_a)^k e_a$ for all $k \in \mathbb{N}$; continuity of $T \mapsto Te_a$ turns the operator-norm series `\dref{operator-exponential}` into $\mathrm{e}^{-tD}e_a = \sum_{k\ge 0} \frac{(-td_a)^k}{k!} e_a = \mathrm{e}^{-td_a} e_a$. Since $\mathrm{e}^{-td_a} > 0$ for every $t, d_a \in \mathbb{R}$ (including negative $t$), $\langle x, \mathrm{e}^{-tD} y\rangle = \sum_a \overline{x_a}\mathrm{e}^{-td_a} y_a = \langle \mathrm{e}^{-tD} x, y\rangle$ and $\langle x, \mathrm{e}^{-tD} x\rangle = \sum_a \mathrm{e}^{-td_a}|x_a|^2 \ge 0$, so $\mathrm{e}^{-tD}$ is self-adjoint and positive. On each basis vector, $\mathrm{e}^0 e_a = e_a$ and $\mathrm{e}^{-tD}\mathrm{e}^{-t'D} e_a = \mathrm{e}^{-td_a}\mathrm{e}^{-t'd_a} e_a = \mathrm{e}^{-(t+t')d_a} e_a = \mathrm{e}^{-(t+t')D} e_a$, giving $\mathrm{e}^0 = \mathbf{1}$ and $\mathrm{e}^{-tD}\mathrm{e}^{-t'D} = \mathrm{e}^{-(t+t')D}$. All claims hold trivially on $H = 0$ (empty basis, $\mathbf{1} = 0$).
  - *Hypotheses met:* Finite-dimensional complex Hilbert space $H$, $D$ self-adjoint, `\dref{operator-exponential}`.

- **$\langle 1\rangle 8$ — CORRECT.**
  - *Recomputed derivation:* $DU = UD \implies U^{-1}D = DU^{-1}$ (multiplying left and right by $U^{-1}$), so $DU^l = U^l D$ for all $l \in \mathbb{Z}$ (positive and negative powers). Thus $U^l$ commutes with every partial sum of $\mathrm{e}^{-tD}$ and hence with $\mathrm{e}^{-tD}$ by continuity of multiplication and `\dref{operator-exponential}`. Then: $A(0,0) = \mathrm{e}^0 U^0 = \mathbf{1}$ by $\langle 1\rangle 7$; $A(t,l)A(t',l') = \mathrm{e}^{-tD}U^l\mathrm{e}^{-t'D}U^{l'} = \mathrm{e}^{-tD}\mathrm{e}^{-t'D}U^l U^{l'} = \mathrm{e}^{-(t+t')D}U^{l+l'} = A(t+t',l+l')$ for all $t,t'\in\mathbb{R}$ and $l,l'\in\mathbb{Z}$; $A(t,l)^* = (U^l)^*(\mathrm{e}^{-tD})^* = U^{-l}\mathrm{e}^{-tD} = \mathrm{e}^{-tD}U^{-l} = A(t,-l)$ using unitarity of $U$, self-adjointness from $\langle 1\rangle 7$, and commutation; $A(t,l)^*A(t,l) = A(t,-l)A(t,l) = A(2t,0)$; and $A(t,0) = \mathrm{e}^{-tD} \ge 0$ for all $t \in \mathbb{R}$ by $\langle 1\rangle 7$.
  - *Hypotheses met:* `semigroup` hypotheses ($U$ unitary, $D$ self-adjoint, $DU = UD$), $\langle 1\rangle 7$, `\dref{operator-exponential}`.

- **$\langle 1\rangle 9$ — CORRECT.**
  - *Recomputed derivation:* For any $l \in \mathbb{Z}$, $U^l$ is unitary, hence an isometric bijection of the closed unit ball $\{x \in H : \|x\| \le 1\}$ onto itself, so $\|\mathrm{e}^{-tD}U^l\| = \sup_{\|x\|\le 1}\|\mathrm{e}^{-tD}U^l x\| = \sup_{\|y\|\le 1}\|\mathrm{e}^{-tD}y\| = \|\mathrm{e}^{-tD}\|$ (no commutation of $D$ and $U$ used). In the orthonormal eigenbasis $(e_a)$ of $\langle 1\rangle 7$, $\operatorname{spec}_{\mathbb{R}}(D) = \{d_a\}$: if $m' = d_a$ then $(D - m'\mathbf{1})e_a = 0$ with $e_a \ne 0$, so $D - m'\mathbf{1}$ has no left inverse; if $m' \ne d_a$ for all $a$, the diagonal operator with entries $(d_a - m')^{-1}$ is the two-sided inverse of $D - m'\mathbf{1}$ (also on $H = 0$, where the empty-basis operator $0$ inverts $0 = \mathbf{1}$, so $\operatorname{spec}_{\mathbb{R}}(D) = \emptyset$ and the `IsLeast` hypothesis is vacuously false). Hence `IsLeast (spectrum ℝ D) m` implies $m = d_{a_0}$ for some basis vector $e_{a_0}$ (forcing $H \ne 0$) and $d_a \ge m$ for all $a$. For $t \ge 0$, $0 < \mathrm{e}^{-td_a} \le \mathrm{e}^{-tm}$, so $\|\mathrm{e}^{-tD}x\|^2 = \sum_a \mathrm{e}^{-2td_a}|x_a|^2 \le \mathrm{e}^{-2tm}\|x\|^2$ for all $x$, with equality at $x = e_{a_0}$ ($\|e_{a_0}\| = 1$). Taking square roots gives $\|\mathrm{e}^{-tD}U^l\| = \mathrm{e}^{-tm}$.
  - *Hypotheses met:* Only `norm`'s own hypotheses ($U$ unitary, $D$ self-adjoint for $\langle 1\rangle 7$, $m$ least in $\operatorname{spec}_{\mathbb{R}}(D)$, $t \ge 0$, $l \in \mathbb{Z}$).

- **$\langle 1\rangle 10$ — CORRECT.**
  - *Recomputed derivation:* By the integer power law in the unitary group and $U^M = \mathrm{e}^{2\pi\mathrm{i}s_0}\mathbf{1}$, $U^{l+M} = U^l U^M = \mathrm{e}^{2\pi\mathrm{i}s_0}U^l$ for all $l \in \mathbb{Z}$; multiplying on the left by $\mathrm{e}^{-tD}$ gives the first identity for arbitrary $D$ and $t \in \mathbb{R}$. By $\langle 1\rangle 2$, $U\Pi_s = \lambda_s\Pi_s$ for $s = s_0 + m$; multiplying on the left by $U^{-1}$ and dividing by $\lambda_s = \mathrm{e}^{2\pi\mathrm{i}s/M} \ne 0$ gives $U^{-1}\Pi_s = \lambda_s^{-1}\Pi_s$. Iterating for positive and negative powers (with $l=0$ trivial) gives $U^l\Pi_s = \lambda_s^l\Pi_s = \mathrm{e}^{2\pi\mathrm{i}sl/M}\Pi_s$ for all $l \in \mathbb{Z}$. Left multiplication by $\mathrm{e}^{-tD}$ and $\mathbb{C}$-linearity give the second identity.
  - *Hypotheses met:* Only `sectors`'s own hypotheses ($U$ unitary, $M \ge 1$, $s_0 \in \mathbb{R}$, $U^M = \mathrm{e}^{2\pi\mathrm{i}s_0}\mathbf{1}$, arbitrary $D$, $t \in \mathbb{R}$, $l \in \mathbb{Z}$, $m \in \mathbb{Z}$), matching $\langle 1\rangle 2$'s hypotheses.

- **$\langle 1\rangle\textsc{qed}$ — CORRECT.**
  - *Recomputed derivation:* Collects `hamiltonian` ($\langle 1\rangle 1$), `momenta` ($\langle 1\rangle 2$–$\langle 1\rangle 6$), `semigroup` ($\langle 1\rangle 8$), `norm` ($\langle 1\rangle 9$), and `sectors` ($\langle 1\rangle 10$).
  - *Hypotheses met:* Every output is established under its own declared hypotheses.

## Checked

- **Edge cases and hypothesis isolation.** Verified $H = 0$ (all outputs hold, with `norm` vacuous because $\operatorname{spec}_{\mathbb{R}}(D) = \emptyset$), $M = 1$ (bijection $j \mapsto j+1$ is identity, $V_s = \mathbf{1}$, $\Pi_s = \mathbf{1}$, orthogonality clause vacuous), negative $t$ in `semigroup` and `sectors`, negative $l$ in `semigroup`, `norm`, and `sectors`. Verified that `norm` never uses $DU = UD$ and `sectors` never uses self-adjointness or commutation of $D$. Checked signs of exponents in `\dref{momentum-projection}` ($\mathrm{e}^{-2\pi\mathrm{i}sl/M}$) vs eigenvalue ($\mathrm{e}^{+2\pi\mathrm{i}s/M}$) and geometric sums in $\langle 1\rangle 4, \langle 1\rangle 5$.
- **Numerical check (Python, seed `20261217`, twisted shift matrices $U$ with $U^M = \mathrm{e}^{2\pi\mathrm{i}s_0}I$).**
  - Tested $(M, s_0) \in \{(1, 0.37), (5, 0.4), (6, -0.25)\}$: verified `hamiltonian` (self-adjoint rotated $b_j$), all clauses of `momenta` (including $m, m' \in [-M, 2M)$ and arbitrary real $s = 1.2345$), `semigroup` at negative and positive $(t, t', l, l') \in \{(-0.7, 1.3, -3, 5), (0.4, -0.9, 2, -7)\}$, `norm` with random non-commuting self-adjoint $D_{\mathrm{nc}}$ at $t \in \{0, 0.3, 1.5\}$, $l \in \{-4,-1,0,3\}$, and `sectors` with random non-self-adjoint, non-commuting $D_{\mathrm{arb}}$ at $t \in \{-0.8, 0, 0.6\}$, $l \in \{-5,-1,0,4\}$:
    - $M=1, s_0=0.37$: $\|[D_{\mathrm{nc}},U]\| = 0.000$, $m_{\min} = -0.2358$, max `norm` error $2.22\times 10^{-16}$, max `sectors` error $4.23\times 10^{-14}$.
    - $M=5, s_0=0.4$: $\|[D_{\mathrm{nc}},U]\| = 5.030$, $m_{\min} = -2.7660$, max `norm` error $9.95\times 10^{-14}$, max `sectors` error $1.10\times 10^{-14}$.
    - $M=6, s_0=-0.25$: $\|[D_{\mathrm{nc}},U]\| = 6.054$, $m_{\min} = -4.0276$, max `norm` error $4.55\times 10^{-13}$, max `sectors` error $1.88\times 10^{-14}$.
- **Database and LaTeX.** `python3 scripts/db.py check` passed; both `lamport.tex` and `prose.tex` compile cleanly against `tex/preamble.tex`.
