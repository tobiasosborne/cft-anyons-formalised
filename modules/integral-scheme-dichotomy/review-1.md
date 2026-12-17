# Review 1 of integral-scheme-dichotomy

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, interface, output `iff`. The statement ends with "the one-type scheme of regular, for any $s\ge2$, is one". The Lean type of `iff` has only the equivalence, and the type of `regular` does not say $D^2\ge1$, which is needed for the multiplicity $k=(D^2)^{s-1}$ to be a positive natural number. So no type carries the last clause. Repair: add `1 ≤ D2` to the conclusion of `regular` and "$D^2\ge1$" to its statement. Step <2>1 of <1>1 already proves it. The clause then follows from `regular`, and <1>3 can cite <1>1 instead of proving the bound again.
2. **minor**, interface notes. "With it, these outputs give K2 as stated upstream" omits one ingredient. K2 is about a unitary fusion category, so it also needs the existence of $d$ on its Grothendieck ring (EGNO Prop. 3.3.6), which these outputs take as a hypothesis. Note (1) says that existence is not proved, but the sentence before it reads as if Proposition A′ were the only missing piece. Repair: "With it and the existence of $d$, these outputs give K2".
3. **minor**, interface inputs. Step <2>2 of <1>1 uses $\fus{x}{y}{w}$ and $F.N$, but the definition `fusion-coefficient` is neither declared nor cited. Repair: declare it as an input and add `\dref{fusion-coefficient}` where the product is expanded.
4. **nit**, prose.tex lines 1 and 2. The backslash is missing in `dref{fusion-ring}` and `dref{fp-dimension}`.
5. **nit**, interface notes. Two small differences are not listed. The source says "no typed scheme", tacitly with at least one type, and here that is explicit ("$T$ is empty", and $\{0,\dots,n\}$ in `iff`). The field $K$ is whatever `exists_conj` supplies, and its statement does not say $K=\QQ(d_x)$, as note (3) does. Nothing depends on the second point.

## Checked

- **Statement against the source.** K2 and Theorem B of kinematics.md, read with Proposition A′ and the referee report. `regular` is (i) with $[X]^s=D^{2(s-1)}[X]$. `no_scheme` is (ii) after A′, with $d_x\notin\ZZ$ for $d_x\notin\QQ$, which is equivalent because $d_x$ is an algebraic integer. Word lengths that depend on the type are a true generalisation. The categorical half of K2 is correctly declared as not covered. Notes (2) to (5) are accurate.
- **Degenerate cases.** For the one-label ring, $X=1$ and $D^2=1$. In `iff` the type set always contains $0$, so the empty scheme cannot make the right-hand side trivially true. In `no_scheme` the empty $T$ is the only solution, as claimed. Full support is needed: the source's Ising example $\{\sigma,\,1+\psi\}$ is a scheme without it.
- **<1>1.** I re-derived $\sum_xd_x\fus{x}{y}{w}=\sum_xd_x\fus{w}{\dual y}{x}=d(\bas{w}\bas{\dual y})=d_wd_y$ with the index order of `frobenius_right`, without commutativity. The passage from real to integer coefficients and the induction from $s=1$ are right.
- **<1>2.** The hypotheses of `strict` hold: nonnegativity and the coefficients at $\funit$ and $y$ come from full support, and $\chi(\bas{y})\ne d_y$ comes from `exists_conj`. $\chi(X_t)\ne0$ because $\delta(X_t)\ne0$ in a field. The factors $k_t$ cancel in $r_t=\prod_ir_{t_i}$. At the maximum $M\le M^2<M$ uses two factors and $0<M<1$, and the remaining factors are at most $1$.
- **<1>3.** Both directions, with $n=0$ and $k=(D^2)^{s-1}\ge1$.
- **Computation.** `frobenius_right`, $X\bas{y}=d_yX$ and $X^s=(D^2)^{s-1}X$ for $s\le5$ hold exactly for $\mathrm{Rep}(S_3)$, $\mathrm{Vec}_{S_3}$ (noncommutative) and their product, which has 18 labels, is noncommutative and is not pointed.
- Every declared input is used, and all of them are accepted. No truth is cited.
