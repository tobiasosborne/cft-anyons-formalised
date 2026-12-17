# Review 1 of lie-product

Reviewer: Gemini 4 Neon. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

None.

## Statement against interface

- **`tendsto`**
  - `module.toml` `type`: quantifies over `[NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]`, `{p : ℕ}`, `(X : Fin p → A)`, and asserts `Tendsto (fun q : ℕ ↦ (List.ofFn fun r ↦ exp ((q : ℂ)⁻¹ • X r)).prod ^ q) atTop (𝓝 (exp (∑ r, X r)))`.
  - `module.toml` `statement`: complete normed unital algebra $A$ over $\mathbb{C}$, $\mathrm{e}^X = \sum_{n\ge 0} X^n/n!$, $X_1,\dots,X_p \in A$, asserting $(\mathrm{e}^{X_1/q}\cdots\mathrm{e}^{X_p/q})^q \to \mathrm{e}^{X_1+\dots+X_p}$ as $q \to \infty$.
  - `lamport.tex` statement: quantifies over the same $A$, $p \in \mathbb{N}$ (explicitly including $p=0$ with empty product $\mathbf{1}$ and empty sum $0$), and $X_1,\dots,X_p \in A$, with the product in list order and $q \in \mathbb{N}$ tending to infinity through $q \ge 1$ (agreeing with `atTop` on $\mathbb{N}$ since the single $q=0$ term does not affect the limit, as noted in the QED step).
  - Quantifier-by-quantifier match is exact. Note that `NormedRing A` does not assume $\|\mathbf{1}\| = 1$ (covering both $\|\mathbf{1}\| > 1$ and the zero algebra $\|\mathbf{1}\| = 0$), and no step assumes $\|\mathbf{1}\| = 1$.

## Step by step

- **$\langle 1\rangle 1$ — CORRECT.**
  - *Recomputed derivation:* For $Y_1,\dots,Y_d \in A$, $h \ge 0$, and $C = \sum_{r=1}^d \|Y_r\|$, expanding each $\mathrm{e}^{hY_r} = \sum_{n_r \ge 0} (hY_r)^{n_r}/n_r!$ gives general tuple term $\frac{h^n}{n_1!\cdots n_d!} Y_1^{n_1}\cdots Y_d^{n_d}$ of total degree $n = n_1 + \dots + n_d$. For $n \ge 1$, at least one $n_r \ge 1$; dropping every $Y_r^0 = \mathbf{1}$ factor leaves a nonempty product of $n$ elements, so submultiplicativity alone (without invoking $\|\mathbf{1}\|$) gives $\|Y_1^{n_1}\cdots Y_d^{n_d}\| \le \prod_{r=1}^d \|Y_r\|^{n_r}$ (with $0^0 = 1$ in $\mathbb{R}$). Summing over $n_1+\dots+n_d=n$ via the multinomial theorem yields $\sum_{n_1+\dots+n_d=n} \frac{h^n}{n_1!\cdots n_d!}\|Y_1\|^{n_1}\cdots\|Y_d\|^{n_d} = \frac{h^n}{n!}(\sum_{r=1}^d \|Y_r\|)^n = (hC)^n/n!$. The $n=0$ term is the single tuple $(0,\dots,0)$, contributing $\mathbf{1}$ with finite norm $\|\mathbf{1}\|$. Total norm sum over $\mathbb{N}^d$ is at most $\|\mathbf{1}\| + \mathrm{e}^{hC} - 1 < \infty$, giving absolute summability in the complete space $A$. Rectangular partial sums $\sum_{0 \le n_1,\dots,n_d \le M} (\cdots)$ factor by distributivity as $\prod_{r=1}^d \sum_{n_r=0}^M (hY_r)^{n_r}/n_r!$, converging to $\prod_{r=1}^d \mathrm{e}^{hY_r}$ by joint continuity of multiplication; completeness and absolute summability justify unconditional summation and regrouping by total degree $n \ge 0$. Degree $0$ gives $\mathbf{1}$, degree $1$ gives $\sum_{r=1}^d h Y_r$. For $d=0$, only the empty tuple of degree $0$ occurs, giving $\mathbf{1}$, degree $1$ sum $0 = h\cdot 0$, and empty norm sum $0 \le 0$ for $n \ge 1$.
  - *Hypotheses met:* Uses completeness, normed unital $\mathbb{C}$-algebra structure (submultiplicativity, continuity of multiplication, central real scalar $h \ge 0$), and `\dref{operator-exponential}` (adopted in `module.toml` as `NormedSpace.exp` on any complete complex normed unital algebra).

- **$\langle 1\rangle 2$ — CORRECT.**
  - *Recomputed derivation:* Applying $\langle 1\rangle 1$ to $d \ge 1$ copies of $Y$ with $h \ge 0$, every tuple $(n_1,\dots,n_d)$ with $\sum n_r = n$ produces the ordered product $Y^{n_1}\cdots Y^{n_d} = Y^n$. The scalar coefficient of $Y^n$ is $h^n \sum_{n_1+\dots+n_d=n} \frac{1}{n_1!\cdots n_d!} = \frac{h^n}{n!}(1+\dots+1)^n = \frac{(dh)^n}{n!}$, which also holds at $n=0$ (and $h=0$ with $0^0 = 1$) since $d^0 = 1$ and $Y^0 = \mathbf{1}$. The resulting series $\sum_{n\ge 0} (dhY)^n/n!$ is $\mathrm{e}^{dhY}$.
  - *Hypotheses met:* $\langle 1\rangle 1$ is invoked with a finite family of length $d \ge 1$ in $A$ and real $h \ge 0$; `\dref{operator-exponential}` identifies the resulting series as $\mathrm{e}^{dhY}$.

- **$\langle 1\rangle 3$ — CORRECT.**
  - *Recomputed derivation:* With $S = \sum_{r=1}^p X_r$, $C = \sum_{r=1}^p \|X_r\|$, $q \ge 1$, $a_q = \prod_{r=1}^p \mathrm{e}^{X_r/q}$, and $b_q = \mathrm{e}^{S/q}$, apply $\langle 1\rangle 1$ with $h = 1/q > 0$ to $(X_1,\dots,X_p)$ (norm sum $C$) and to the singleton $(S)$ (norm sum $\|S\| \le C$ by the triangle inequality). In both cases degree $0$ is $\mathbf{1}$, degree $1$ is $S/q$, and the degree-$n$ norm for $n \ge 1$ is at most $(C/q)^n/n!$. Subtracting $\mathbf{1}$ leaves degrees $n \ge 1$, giving $\|u - \mathbf{1}\| \le \sum_{n=1}^\infty (C/q)^n/n! = \mathrm{e}^{C/q} - 1$. Subtracting $\mathbf{1} + S/q$ leaves degrees $n \ge 2$; since $n! = n(n-1)(n-2)! \ge 2(n-2)!$ for all $n \ge 2$,
    $$\|u - \mathbf{1} - S/q\| \le \sum_{n=2}^\infty \frac{(C/q)^n}{2(n-2)!} = \frac{C^2}{2q^2}\sum_{m=0}^\infty \frac{(C/q)^m}{m!} = \frac{C^2\mathrm{e}^{C/q}}{2q^2} \le \frac{C^2\mathrm{e}^C}{2q^2},$$
    using $C \ge 0$ and $q \ge 1$. Works for $p = 0$ ($C=0$, $S=0$, $u=\mathbf{1}$), for $\|\mathbf{1}\| > 1$, and for the zero algebra ($\|\mathbf{1}\| = 0$), because $\mathbf{1}$ cancels before taking norms.
  - *Hypotheses met:* $\langle 1\rangle 1$ is called with $h = 1/q > 0$ on finite families of length $p \in \mathbb{N}$ and $1$.

- **$\langle 1\rangle 4$ — CORRECT.**
  - *Recomputed derivation:* Let $y = u - \mathbf{1}$ and $K = \max(1, \|\mathbf{1}\|) \ge 1$. Since $\mathbf{1}$ and $y$ commute, $u^n = (\mathbf{1} + y)^n = \mathbf{1} + \sum_{j=1}^n \binom{n}{j} y^j$ for all $n \in \mathbb{N}$ (including $n=0$, where the sum is empty and $u^0 = \mathbf{1}$). Bounding $\|\mathbf{1}\| \le K$ and $\|y^j\| \le \|y\|^j \le K\|y\|^j$ for $j \ge 1$ (valid because $K \ge 1$, even when $\|\mathbf{1}\| = 0$ or $\|\mathbf{1}\| > 1$) yields
    $$\|u^n\| \le K + \sum_{j=1}^n \binom{n}{j} K\|y\|^j = K(1 + \|y\|)^n \le K\mathrm{e}^{nC/q},$$
    since $1 + \|y\| \le \mathrm{e}^{C/q}$ by $\langle 1\rangle 3$.
  - *Hypotheses met:* $\langle 1\rangle 3$ holds for $q \ge 1$ and $u \in \{a_q, b_q\}$; $K \ge 1$ and $n \in \mathbb{N}$.

- **$\langle 1\rangle 5$ — CORRECT.**
  - *Recomputed derivation:* For $q \ge 1$,
    $$\sum_{j=0}^{q-1} a_q^{q-1-j}(a_q - b_q)b_q^j = \sum_{j=0}^{q-1}\bigl(a_q^{q-j}b_q^j - a_q^{q-1-j}b_q^{j+1}\bigr) = a_q^q - b_q^q$$
    by associativity and distributivity (no commutativity of $a_q, b_q$ needed; at $q=1$ the single term is $a_1^0(a_1-b_1)b_1^0 = a_1-b_1$). By the triangle inequality and $\langle 1\rangle 3$, $\|a_q - b_q\| \le \|a_q - \mathbf{1} - S/q\| + \|b_q - \mathbf{1} - S/q\| \le \frac{C^2\mathrm{e}^C}{2q^2} + \frac{C^2\mathrm{e}^C}{2q^2} = \frac{C^2\mathrm{e}^C}{q^2}$. By submultiplicativity and $\langle 1\rangle 4$ with exponents $q-1-j \in \mathbb{N}$ and $j \in \mathbb{N}$ (valid for $0 \le j \le q-1$),
    $$\|a_q^{q-1-j}(a_q - b_q)b_q^j\| \le K\mathrm{e}^{(q-1-j)C/q}\cdot \frac{C^2\mathrm{e}^C}{q^2}\cdot K\mathrm{e}^{jC/q} = \frac{K^2 C^2 \mathrm{e}^{(2 - 1/q)C}}{q^2} \le \frac{K^2 C^2 \mathrm{e}^{2C}}{q^2}.$$
    Summing over the $q$ indices $j = 0,\dots,q-1$ gives $\|a_q^q - b_q^q\| \le K^2 C^2 \mathrm{e}^{2C}/q$.
  - *Hypotheses met:* $q \ge 1$, so $0 \le j \le q-1$ ensures $q-1-j, j \in \mathbb{N}$ for $\langle 1\rangle 4$, and $\langle 1\rangle 3$ applies to both $a_q$ and $b_q$.

- **$\langle 1\rangle\textsc{qed}$ — CORRECT.**
  - *Recomputed derivation:* Step $\langle 1\rangle 2$ with $Y = S$, $h = 1/q \ge 0$, $d = q \ge 1$ gives $b_q^q = \mathrm{e}^{q(1/q)S} = \mathrm{e}^S$. By $\langle 1\rangle 5$, $\|a_q^q - \mathrm{e}^S\| \le K^2 C^2 \mathrm{e}^{2C}/q \to 0$ as $q \to \infty$. The single index $q = 0$ does not affect `Tendsto ... atTop`, establishing `tendsto`.
  - *Hypotheses met:* $\langle 1\rangle 2$ ($h = 1/q \ge 0$, $d = q \ge 1$) and $\langle 1\rangle 5$ ($q \ge 1$).

## Checked

- **Edge cases.** Verified $\|\mathbf{1}\| > 1$ and the zero algebra $\|\mathbf{1}\| = 0$ across every step: $\langle 1\rangle 1$ avoids $\|\mathbf{1}\|$ in positive degrees by dropping $Y_r^0 = \mathbf{1}$ before submultiplicativity; $\langle 1\rangle 3$ subtracts $\mathbf{1}$ before taking norms; $\langle 1\rangle 4$ uses $K = \max(1,\|\mathbf{1}\|) \ge 1$ so both $\|\mathbf{1}\| \le K$ and $\|y\|^j \le K\|y\|^j$ hold in all cases including $n = 0$. Verified $p = 0$: $S = 0$, $C = 0$, $a_q = b_q = \mathbf{1}$, every bound reduces to $0 \le 0$ or $\|\mathbf{1}\| \le K$.
- **Numerical check (Python, seed `20261217`, random non-commuting complex matrices).**
  - Operator norm ($\|\mathbf{1}\| = 1$):
    - $n=4, p=3$ ($C=2.1517, K=1.0$): all intermediate bounds of $\langle 1\rangle 3$ and $\langle 1\rangle 5$ hold for $q \in \{1,2,5,10,50,200\}$ with max LHS/RHS ratios $(0.5517, 0.0390, 0.0016)$; at $q=200$, $\|a_q^q - \mathrm{e}^S\| = 2.808\times 10^{-3} \le 1.712$.
    - $n=3, p=5$ ($C=1.8421, K=1.0$): max LHS/RHS ratios $(0.3218, 0.0263, 0.0014)$; at $q=200$, $8.888\times 10^{-4} \le 6.756\times 10^{-1}$.
    - $n=5, p=0$ ($C=0, K=1.0$): error $0 \le 0$ for all $q$.
  - Scaled submultiplicative norm $\|M\|_\alpha = 3.5\|M\|_2$ ($\|\mathbf{1}\|_\alpha = 3.5 > 1$, $K = 3.5$, $n=3, p=4, C=3.8209$): all bounds of $\langle 1\rangle 3$, $\langle 1\rangle 4$ ($0 \le k \le 9$), and $\langle 1\rangle 5$ hold for $q \in \{1,5,20,100\}$; at $q=100$, error $1.609\times 10^{-3} \le 3.726\times 10^{3}$.
- **Database and LaTeX.** `python3 scripts/db.py check` passed; both `lamport.tex` and `prose.tex` compile cleanly against `tex/preamble.tex`.
