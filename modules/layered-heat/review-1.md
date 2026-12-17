# Review 1 of layered-heat

Reviewer: Gemini 4 Neon. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, step $\langle 1\rangle 3$ (line 60). The proof says "gives the product as the sum of the coefficients $\sum_{a=0}^n \frac{Y^a Z^{n-a}}{a!(n-a)!} = \frac{(Y+Z)^n}{n!}$". These are the degree-$n$ terms (elements of $A$), not scalar coefficients; write "the sum of the degree-$n$ terms".

## Statement against interface

Compared against `modules/layered-heat/module.toml` and A2 item 5 of `research/annulus-lattice.md` (commit `277bbb3`):

- **`layers`**
  - `module.toml` `type`: `(M k : ℕ) [NeZero M] : 1 ≤ k → 2 * k < M → ∃ c : ZMod M → Fin (2 * k - 1), ∀ i j, i ≠ j → c i = c j → Disjoint (cyclicArc M k i) (cyclicArc M k j)`.
  - `lamport.tex` statement: natural numbers $k \ge 1$ and $M > 2k$ (which implies $M \ge 3$, so `[NeZero M]` is automatic), asserting existence of $c : \mathbb{Z}/M \to \{1,\dots,2k-1\}$ such that $i \ne j$ and $c(i) = c(j)$ imply disjointness of the $k$-cell arcs of `\dref{cyclic-arc}`. Exact match.
- **`factorisation`**
  - `module.toml` `type`: `[NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {M k p : ℕ} [NeZero M] (c : ZMod M → Fin p)` with pairwise-disjoint colour classes, `(X : ZMod M → A)` commuting on disjoint $k$-cell arcs, `(l : Fin p → List (ZMod M))` with `Nodup` and `j ∈ l r ↔ c j = r`, concluding `Tendsto (fun q : ℕ ↦ (List.ofFn fun r ↦ ((l r).map fun j ↦ exp ((q : ℂ)⁻¹ • X j)).prod).prod ^ q) atTop (𝓝 (exp (∑ j, X j)))`.
  - `lamport.tex` statement: quantifies over the same $A$, $M \ge 1$, $k, p \in \mathbb{N}$ (covering $k = 0$, empty layers, and vacuous $p = 0$), $c : \mathbb{Z}/M \to \{1,\dots,p\}$ with the disjointness property, $X_j \in A$ commuting on disjoint $k$-cell arcs, and any duplicate-free lists $L_r$ with $j \in L_r \iff c(j) = r$, concluding $(\prod_{r=1}^p \prod_{j\in L_r} \mathrm{e}^{X_j/q})^q \to \mathrm{e}^{\sum_{j\in\mathbb{Z}/M} X_j}$ as $q \to \infty$ in list order. Exact quantifier-by-quantifier match.

## Step by step

- **$\langle 1\rangle 1$ — CORRECT.**
  - *Recomputed derivation:* By `\dref{cyclic-arc}`, the $k$-cell arcs from $i$ and $j$ meet iff $i + a = j + b$ in $\mathbb{Z}/M$ for some integers $0 \le a, b \le k-1$, i.e., $j = i + d \pmod M$ with $d = a - b \in \{1-k,\dots,k-1\}$. Since $i \ne j$, $d = 0$ is impossible, leaving $d \in \{1-k,\dots,k-1\}\setminus\{0\}$, a set of $(k-1) + (k-1) = 2k-2$ nonzero integers (empty for $k = 1$, where $2k-2 = 0$). For any two integers $d_1, d_2 \in \{1-k,\dots,k-1\}$ (including $0$), $|d_1 - d_2| \le (k-1) - (1-k) = 2k-2 < 2k < M$, so the $2k-1$ offsets in $\{1-k,\dots,k-1\}$ are pairwise distinct modulo $M$ and the $2k-2$ nonzero offsets are nonzero modulo $M$. Thus at most $2k-2$ (in fact, exactly $2k-2$) distinct sites $j \ne i$ have arcs meeting the arc from $i$.
  - *Hypotheses met:* $k \ge 1$, $M > 2k$, `\dref{cyclic-arc}`.

- **$\langle 1\rangle 2$ — CORRECT.**
  - *Recomputed derivation:* Enumerate $\mathbb{Z}/M$ by $0,\dots,M-1$ ($M > 2k \ge 2$). Induct on $n \in \{0,\dots,M\}$ to construct a valid colouring on $\{0,\dots,n-1\}$ with values in $\{1,\dots,2k-1\}$ (nonempty since $k \ge 1 \implies 2k-1 \ge 1$). Base $n = 0$: empty map. Inductive step $n < M$: among the $n$ previously coloured sites (all distinct from $n$ in $\mathbb{Z}/M$ since $0 \le i < n < M$), at most $2k-2$ have arcs meeting the arc from $n$ by $\langle 1\rangle 1$, forbidding at most $2k-2$ colours. Since $(2k-1) - (2k-2) = 1 \ge 1$, at least one colour is available. Assigning it preserves disjointness for all earlier pairs (by induction hypothesis) and all pairs involving $n$ (by choice of colour). For $k = 1$, $0$ colours are forbidden and all sites receive colour $1$, matching disjoint singleton arcs $\{i\}$. Reaching $n = M$ gives `layers`.
  - *Hypotheses met:* `layers` hypotheses ($k \ge 1$, $M > 2k$), which supply the hypotheses of $\langle 1\rangle 1$.

- **$\langle 1\rangle 3$ — nit (see Finding 1; mathematically CORRECT).**
  - *Recomputed derivation:* For commuting $Y, Z \in A$, write $u_a = Y^a/a!$ and $v_b = Z^b/b!$. Both series are absolutely summable: $\sum_{a\ge 0} \|u_a\| \le \|\mathbf{1}\| + \mathrm{e}^{\|Y\|} - 1 < \infty$ and $\sum_{b\ge 0} \|v_b\| \le \|\mathbf{1}\| + \mathrm{e}^{\|Z\|} - 1 < \infty$ (handling $\|\mathbf{1}\| > 1$ and $\|\mathbf{1}\| = 0$). By submultiplicativity, $\|u_a v_b\| \le \|u_a\|\|v_b\|$ for all $a, b \in \mathbb{N}$, so for any finite $F \subseteq \{0,\dots,N\}^2$, $\sum_{(a,b)\in F} \|u_a v_b\| \le (\sum_{a=0}^N \|u_a\|)(\sum_{b=0}^N \|v_b\|) \le (\sum_{a\ge 0}\|u_a\|)(\sum_{b\ge 0}\|v_b\|) < \infty$, giving absolute summability of $(u_a v_b)$ over $\mathbb{N}^2$. Rectangular partial sums factor as $(\sum_{a=0}^N u_a)(\sum_{b=0}^N v_b)$ by distributivity and converge to $\mathrm{e}^Y\mathrm{e}^Z$ by joint continuity of multiplication. Because $A$ is complete and $(u_a v_b)$ is absolutely summable, the double family is unconditionally summable to the same limit $\mathrm{e}^Y\mathrm{e}^Z$ and can be regrouped along the finite fibers $a+b=n$:
    $$\mathrm{e}^Y\mathrm{e}^Z = \sum_{n=0}^\infty \sum_{a=0}^n \frac{Y^a Z^{n-a}}{a!(n-a)!} = \sum_{n=0}^\infty \frac{(Y+Z)^n}{n!} = \mathrm{e}^{Y+Z},$$
    using the binomial theorem for commuting $Y, Z$ (including $n=0$, where $Y^0 Z^0 = \mathbf{1} = (Y+Z)^0$). Every interchange of limits is rigorously justified.
  - *Hypotheses met:* Complete normed unital $\mathbb{C}$-algebra $A$, $YZ = ZY$, `\dref{operator-exponential}`.

- **$\langle 1\rangle 4$ — CORRECT.**
  - *Recomputed derivation:* Fix $r \in \{1,\dots,p\}$ and $q \ge 1$. Any two distinct entries $j, j'$ in $L_r$ satisfy $j \ne j'$ (by `Nodup`) and $c(j) = r = c(j')$ (by membership), so their $k$-cell arcs are disjoint and hence $X_j X_{j'} = X_{j'} X_j$ (including $k=0$, where all arcs are empty and disjoint). Induct on the list $L_r$ (in whatever fixed order it is given): for the empty list $L_r = []$, the empty product is $\mathbf{1} = \mathrm{e}^0 = \mathrm{e}^{0/q}$ by `\dref{operator-exponential}`; for head $j$ and tail $T$, the induction hypothesis gives $\prod_{j'\in T} \mathrm{e}^{X_{j'}/q} = \mathrm{e}^{(\sum_{j'\in T} X_{j'})/q}$. Since $X_j$ commutes with every $X_{j'}$ ($j' \in T$), distributivity and $\mathbb{C}$-bilinearity give $(X_j/q)((\sum_{j'\in T} X_{j'})/q) = ((\sum_{j'\in T} X_{j'})/q)(X_j/q)$. Applying $\langle 1\rangle 3$ yields $\prod_{j'\in j::T} \mathrm{e}^{X_{j'}/q} = \mathrm{e}^{(X_j + \sum_{j'\in T} X_{j'})/q}$.
  - *Hypotheses met:* Disjointness of $c$, commutation of $X$ on disjoint arcs, `Nodup` and membership of $L_r$, `\dref{operator-exponential}`, and $\langle 1\rangle 3$ ($A$ complete normed unital $\mathbb{C}$-algebra, commuting elements).

- **$\langle 1\rangle 5$ — CORRECT.**
  - *Recomputed derivation:* Every $j \in \mathbb{Z}/M$ lies in $L_{c(j)}$ and in no $L_{r'}$ with $r' \ne c(j)$ (by $j \in L_r \iff c(j) = r$), and appears at a unique position in $L_{c(j)}$ (by `Nodup`). Hence the disjoint union of list positions across $r \in \{1,\dots,p\}$ bijects onto $\mathbb{Z}/M$ (with empty lists contributing no positions), and reindexing the finite sum in $A$ gives $\sum_{r=1}^p S_r = \sum_{r=1}^p \sum_{j\in L_r} X_j = \sum_{j\in\mathbb{Z}/M} X_j$.
  - *Hypotheses met:* `Nodup` and `j ∈ L_r ↔ c(j) = r` for all $r$.

- **$\langle 1\rangle 6$ — CORRECT.**
  - *Recomputed derivation:* By $\langle 1\rangle 4$, for every $q \ge 1$ the inner products satisfy $\prod_{j\in L_r} \mathrm{e}^{X_j/q} = \mathrm{e}^{S_r/q}$, so $(\prod_{r=1}^p \prod_{j\in L_r} \mathrm{e}^{X_j/q})^q = (\prod_{r=1}^p \mathrm{e}^{S_r/q})^q$. Applying `\mref{lie-product.tendsto}` to the ordered family $(S_1,\dots,S_p)$ in $A$ gives $(\prod_{r=1}^p \mathrm{e}^{S_r/q})^q \to \mathrm{e}^{\sum_{r=1}^p S_r}$ as $q \to \infty$. Equality for all $q \ge 1$ (eventual equality along `atTop`) transfers the limit to the layered product, and $\langle 1\rangle 5$ identifies $\sum_{r=1}^p S_r = \sum_{j\in\mathbb{Z}/M} X_j$.
  - *Hypotheses met:* `\mref{lie-product.tendsto}` requires `[NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]` and a finite family `Fin p → A`, all supplied by `factorisation`; $\langle 1\rangle 4$ and $\langle 1\rangle 5$ hold under `factorisation`'s hypotheses.

- **$\langle 1\rangle\textsc{qed}$ — CORRECT.**
  - *Recomputed derivation:* Combines $\langle 1\rangle 2$ (`layers`) and $\langle 1\rangle 6$ (`factorisation`).
  - *Hypotheses met:* Both outputs are proved under their declared hypotheses.

## Checked

- **Edge cases.** Verified $k = 1$ ($M \ge 3$, $2k-2 = 0$ neighbours, $2k-1 = 1$ colour), role of $M > 2k$ ($2k-2 < M$ ensures distinctness of all $2k-1$ offsets in $\{1-k,\dots,k-1\}$ mod $M$), arbitrary list ordering inside layers, empty layers ($L_r = []$ gives $\mathbf{1} = \mathrm{e}^0$ and contributes $0$ to $\sum_r S_r$), $k = 0$ in `factorisation`, and non-unitary norm $\|\mathbf{1}\| \ne 1$ in $\langle 1\rangle 3$.
- **Combinatorial and numerical check (Python, seed `20261217`).**
  - Brute-force arc intersection and greedy colouring for all $108$ pairs $(k, M)$ with $1 \le k \le 6$ and $2k < M \le 25$: every site in every pair has *exact* neighbour count $2k-2$, the greedy step always forbids at most $2k-2$ colours out of $2k-1$, and every resulting colouring has pairwise disjoint arcs within each colour class.
  - 5-qubit local operators ($M = 5, k = 2$, dimension $32$) with random $4\times 4$ complex 2-site operators on arcs $\{i, i+1\}$: max commutator norm on disjoint arcs $0.00$, min commutator norm on overlapping arcs $0.222$; tested $p = 4$ layers $L = [[2,0], [1,3], [], [4]]$ (reversed order in layer 0, empty layer 2): within-layer identity $\langle 1\rangle 4$ held to machine precision for all $q$, and $\|(\prod_r \prod_{j\in L_r} \mathrm{e}^{X_j/q})^q - \mathrm{e}^{\sum_j X_j}\|_2$ decayed as $4.634\times 10^{-1}$ ($q=1$), $8.967\times 10^{-2}$ ($q=5$), $2.251\times 10^{-2}$ ($q=20$), $4.510\times 10^{-3}$ ($q=100$).
- **Database and LaTeX.** `python3 scripts/db.py check` passed; both `lamport.tex` and `prose.tex` compile cleanly against `tex/preamble.tex`.
