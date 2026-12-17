# Review 1 of moment-interpolation
Reviewer: Gemini 4 Neon. Prover: Claude Opus 5.5 (high). 2026-12-17.
Verdict: ACCEPT

## Findings

None.

## Checked

### Statement and interface check

- `sequence`: Compared `lamport.tex` against `module.toml` (`type` and `statement`) and `research/moments.md` §3 ("Moment inequalities"). Both `module.toml` and `lamport.tex` quantify over $m : \NN \to \RR$ with $m_l \ge 0$ and $m_{l+1}^2 \le m_l m_{l+2}$ for all $l \in \NN$, and over $i \le j \le k$ in $\NN$, concluding $m_j^{k-i} \le m_i^{k-j} m_k^{j-i}$ with $0^0 = 1$ (matching Lean's `0 ^ 0 = 1`). For $i < k$, taking the $(k-i)$-th root gives $m_j \le m_i^\theta m_k^{1-\theta}$ with $\theta = (k-j)/(k-i)$, matching the source's Hölder inequality at integer orders without spectral measures or real powers.
- `operator`: Compared `lamport.tex` against `module.toml` (`type` and `statement`). Both take a bounded operator $G \ge 0$ (`loewner-order`) on a complex Hilbert space $H$ and a finite family $x_1, \dots, x_n \in H$ ($n \in \NN$, allowing the empty family $n = 0$, matching `s : Finset ι`), setting $m_l = \sum_{i=1}^n \ip{x_i}{G^l x_i}$. `lamport.tex` additionally makes explicit that $m_l$ is real, which matches taking `.re` in Lean's `type`.
- Small and degenerate cases checked: $i = j = k$ ($1 \le 1$ even at $m_i = 0$); $i = j < k$ and $i < j = k$ with zero endpoints (uses $0^0 = 1$); $m_0 > 0, m_1 = m_2 = \dots = 0$; $m_l = 0$ for all $l$; $n = 0$ (empty sum $m_l = 0$); $G = 0$.

### Step-by-step verification

- `<1>1`: Claim: `sequence` holds. Delegated to substeps `<2>1`–`<2>3` and QED `<2>`. CORRECT.
- `<1>1 <2>1`: Claim: If $i = j$ or $j = k$, then $m_j^{k-i} = m_i^{k-j} m_k^{j-i}$. Derivation: If $i = j$, then $j - i = 0$ and $k - j = k - i$, so RHS $= m_i^{k-i} m_k^0 = m_j^{k-i} \cdot 1$ using $0^0 = 1$. If $j = k$, then $k - j = 0$ and $j - i = k - i$, so RHS $= m_i^0 m_k^{k-i} = 1 \cdot m_j^{k-i}$. No external inputs cited. CORRECT.
- `<1>1 <2>2`: Claim: If $j \ge 1$ and $m_j > 0$, then $m_l > 0$ for every $l \in \NN$. Derivation: Assume for contradiction $m_l = 0$ for some $l \in \NN$. If $m_p = 0$ for any $p \in \NN$, then $0 \le m_{p+1}^2 \le m_p m_{p+2} = 0$, hence $m_{p+1} = 0$; by induction $m_p = 0$ for all $p \ge l$. If $p \ge 2$ and $m_p = 0$, then $0 \le m_{p-1}^2 \le m_{p-2} m_p = 0$, hence $m_{p-1} = 0$; by downward induction $m_p = 0$ for all $1 \le p \le l$ (vacuous if $l \le 1$). Since $j \ge 1$, either $j \ge l$ or $1 \le j \le l$, so $m_j = 0$, contradicting $m_j > 0$. By $m_l \ge 0$, every $m_l > 0$ (including $l = 0$). No external inputs cited. CORRECT.
- `<1>1 <2>3`: Claim: If $i < j < k$ and $m_j > 0$, then $m_j^{k-i} \le m_i^{k-j} m_k^{j-i}$. Derivation: Since $i \in \NN$ and $i < j$, we have $j \ge 1$, so `<2>2` gives $m_l > 0$ for all $l \in \NN$. Define $r_l = m_{l+1}/m_l > 0$. Dividing $m_{l+1}^2 \le m_l m_{l+2}$ by $m_l m_{l+1} > 0$ gives $r_l \le r_{l+1}$, so $(r_l)$ is nondecreasing. Hence $r_l \le r_j$ for $i \le l \le j-1$ and $r_l \ge r_j$ for $j \le l \le k-1$. Telescoping gives $m_j / m_i = \prod_{l=i}^{j-1} r_l \le r_j^{j-i}$ ($j-i > 0$ factors) and $m_k / m_j = \prod_{l=j}^{k-1} r_l \ge r_j^{k-j}$ ($k-j > 0$ factors). Since all quantities are positive, raising the first to $k - j > 0$ and the second to $j - i > 0$ yields $(m_j/m_i)^{k-j} \le r_j^{(j-i)(k-j)} \le (m_k/m_j)^{j-i}$. Multiplying by $m_i^{k-j} m_j^{j-i} > 0$ gives $m_j^{(k-j)+(j-i)} = m_j^{k-i} \le m_i^{k-j} m_k^{j-i}$. CORRECT.
- `<1>1 <2> QED`: Claim: `sequence` holds for all $i \le j \le k$. Derivation: Cases $i = j$ and $j = k$ are `<2>1`. If $i < j < k$, then $k - i \ge 2 > 0$: if $m_j > 0$, `<2>3` gives the inequality; if $m_j = 0$, LHS $= 0^{k-i} = 0 \le m_i^{k-j} m_k^{j-i}$ since $m_i, m_k \ge 0$. CORRECT.
- `<1>2`: Claim: `operator` holds. Delegated to `<2>1`, `<2>2` and QED `<2>`. CORRECT.
- `<1>2 <2>1`: Claim: For every $y \in H$ and $l \in \NN$, $\ip{y}{G^l y}$ is real and nonnegative; hence $m_l$ is real and $m_l \ge 0$. Derivation: By `loewner-order` (hypotheses met: $G$ bounded on Hilbert space $H$, $G \ge 0$), $\adj{G} = G$ and $\RePart\ip{z}{Gz} \ge 0$ for all $z \in H$. Self-adjointness gives $\conj{\ip{z}{Gz}} = \ip{Gz}{z} = \ip{z}{\adj{G}z} = \ip{z}{Gz}$, so $\ip{z}{Gz} \in \RR$ and $\ip{z}{Gz} \ge 0$. Also $\adj{(G^p)} = G^p$ for all $p \in \NN$ by induction. For $l = 2p$, $\ip{y}{G^{2p} y} = \ip{G^p y}{G^p y} = \norm{G^p y}^2 \ge 0$ (real). For $l = 2p+1$, $\ip{y}{G^{2p+1} y} = \ip{G^p y}{G(G^p y)} \ge 0$ (real). Summing over $i = 1, \dots, n$ (including empty sum $0$) gives $m_l \in \RR$ and $m_l \ge 0$. CORRECT.
- `<1>2 <2>2`: Claim: $s^2 m_l + 2s m_{l+1} + m_{l+2} \ge 0$ for all $s \in \RR$ and $l \in \NN$. Derivation: Set $y_i = (s\one + G) x_i$. Since $s \in \RR$ and $\adj{G} = G$, $s\one + G$ is self-adjoint and commutes with $G^l$, so $\ip{y_i}{G^l y_i} = \ip{x_i}{(s\one + G) G^l (s\one + G) x_i} = s^2 \ip{x_i}{G^l x_i} + 2s \ip{x_i}{G^{l+1} x_i} + \ip{x_i}{G^{l+2} x_i}$. Each term is $\ge 0$ by `<2>1`; summing over $i$ gives the claim. CORRECT.
- `<1>2 <2> QED`: Claim: $m_l \ge 0$ (real) and $m_{l+1}^2 \le m_l m_{l+2}$ for all $l \in \NN$. Derivation: Nonnegativity and reality are `<2>1`. If $m_l > 0$, substituting $s = -m_{l+1}/m_l \in \RR$ into `<2>2` gives $m_{l+2} - m_{l+1}^2/m_l \ge 0$, and multiplying by $m_l > 0$ yields $m_{l+1}^2 \le m_l m_{l+2}$. If $m_l = 0$, `<2>2` gives $2s m_{l+1} + m_{l+2} \ge 0$ for all $s \in \RR$, which forces $m_{l+1} = 0$ (otherwise $s = -(m_{l+2}+1)/(2m_{l+1})$ gives $-1 \ge 0$), so $m_{l+1}^2 = 0 \le 0 = m_l m_{l+2}$. CORRECT.
- `<1> QED`: Outputs `sequence` and `operator` are `<1>1` and `<1>2`. CORRECT.

### Numerical checks

- Script: `scratch/review-r18/check_odd_moment.py`. Tested `operator` and `sequence` on the spectral moments $M_l(q)$ ($0 \le l \le 6$) of explicit translation-invariant spin chains ($N = 3$, $a = 1.3$, $\dim = 64$; $N = 4$, $a = -0.8$, $\dim = 256$), including the zero-excitation mode $q = 0$ ($m_0 > 0$, $m_l = 0$ for $l \ge 1$). Maximum relative violation of $m_j^{k-i} \le m_i^{k-j} m_k^{j-i}$ across all $q$ and all $0 \le i \le j \le k \le 6$: $3.32 \times 10^{-16}$ ($N = 3$) and $0.00$ ($N = 4$).
