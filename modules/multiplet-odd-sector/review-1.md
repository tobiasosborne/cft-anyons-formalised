# Review 1 of multiplet-odd-sector
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at e031ffd6.
Verdict: ACCEPT

No blocker, no major, no minor.

## Findings
1. **nit**, output `odd`: the type has `(ι : Type)`, the text says "a finite nonempty set". `localised-odd-sector.sector` and all
   other inputs take `ι : Type*`, so nothing visible in the interface asks for `Type`. Repair: `Type*`, if it elaborates.
   `[DecidableEq ι]` does not occur in the statement either, it only serves `majorana-multiplet.basis`, and `classical` in the
   proof would do. Both follow `multiplet-completely-rational.net`, so leaving them is harmless.
2. **nit**, `notes` and the remark: "a matrix of O(n) that mixes the copies" is a sufficient example, not the exact condition.
   What fails is every matrix of O(n) except $\pm\one$, for instance $\operatorname{diag}(-1,1,\dots,1)$, which mixes nothing. That one is
   the simplest proof of the claim, see below.
3. **nit**, for the plan, not for this module: no verified output states the hypothesis on $U$ for $n\ge2$ yet.
   `multiplet-completely-rational.net` has it for the rotations only, as `briefs/g17-multiplet-sectors.md` says. Until that clause is
   there, `odd` has its example on paper only (below). The Lean proof is <1>23 to <1>25 of `majorana-even-net` with
   $r=s\oplus\dots\oplus s$.
4. **nit**, `statement` in `module.toml`: raw `j^*` where the macro is `\adj{j}`.

## The hypothesis on $U$
**It holds for the net of `localised-even-net.net` with $n$ copies**, that is with $V=$ `majoranaMultipletSpace ι` and
$u(g)=v(g)\oplus\dots\oplus v(g)$. Let $m$, $s$, $W$ be as in the hypothesis, $r=s\oplus\dots\oplus s$ and $m=[g]$.
- $T=v(g)^{-1}s$ maps every $\MajSp S$ into itself, because $v(g)Tx=sx\in\MajSp{mS}$ for $x\in\MajSp S$ and by
  `spinor-mobius.exists` (c). By `majorana-space-rigidity.scalar` (verified) $T=a\one$ with $a$ real, so $s=a\,v(g)$ and $r=a\,u(g)$.
- Let $f=\delta_{0,i}$, which exists as $\iota\ne\emptyset$. Then $W=Wc(f)^2=c(rf)^2W=a^2W$ and $W\Omega=\Omega\ne0$, so
  $a^2=1$. Here it is used that $W$ exists; the hypothesis on $s$ alone does not give $a^2=1$.
- So $r=u(\pm g)$, since $u(-\one)=-\one$. The class of $\pm g$ is $m$, and the last clause of `localised-even-net.net`, for the
  matrix $\pm g$, is $jU(m)=Wj$.

So all hypotheses of `odd` hold together. The hypotheses of `localised-even-net.net` itself are <1>1 to <1>5 and
`majorana-multiplet.localisation`.

**The reason for not asking it for every $r$ is right.** Let $n\ge2$, $m=1$ and $r=\operatorname{diag}(-1,1,\dots,1)$ on the copies. Every
$\MultSp\iota S$ is a real subspace given componentwise, so $rx\in\MultSp\iota S$ if and only if $x\in\MultSp\iota S$. $W=\Gamma(r)$ fixes $\Omega$ and has
$Wc(f)=c(rf)W$. The stronger hypothesis would give $j=jU(1)=Wj$. But for $x$ with
$jx=c(\delta_{0,1})c(\delta_{0,2})\Omega$, a unit vector of the even part, $Wjx=-jx$. So no net satisfies it, and a theorem with it
would be empty for $n\ge2$. For $n=1$ every $r$ is an $s$, and the two hypotheses agree up to the identification of
$\ell^2(\NN)^\iota$ with $\ell^2(\NN)$.

## Checked
1. **Type against text.** The type asks for $r$ with $(rx)_i=sx_i$ as a bounded operator, the text writes $c((sf_i)_i)$. Since such
   an $r$ exists for every bounded $s$ and is unique, the two agree. The other clauses agree one by one, and
   `statement` and `lamport.tex` agree word for word up to `\adj` (by script). The type equals the one in `Statement.lean`.
2. **Inputs.** The types equal the outputs of their modules (by script). All are `verified` except
   `localised-odd-sector.sector`, which I reviewed at the same time (ACCEPT).
3. **<1>1 to <1>4.** $u(g)$ acts componentwise, finite sums, no convergence question. <1>3 uses (S3) for every set $S$, as the
   hypothesis of `sector` does. The $\theta$ in <1>4 is the one of `sector`, with $\theta/2$ in the matrix.
4. **<1>5.** The exponent of `multiplet-completely-rational.sum` is that of the heat hypothesis with $E_{(n,i)}=n+\frac12$, over
   the same index set $\NN\times\iota$. $\iota\neq\emptyset$ is needed for $k_0$ and only there.
5. **<1>6.** The hypothesis on $U$ is used for $s=v(g)$ and the class $m$ of $g$. (S3) is its condition on $s$ word for word.
6. **QED.** Every hypothesis of `localised-odd-sector.sector` is named and supplied. The weight is $E_{(0,i_0)}=\frac12$.
   Its value for $n$ copies is right: the $n$ vectors $b_{\{(0,i)\}}$ span the weight space for $\frac12$.
7. **Wording.** The notes claim "a sector" with its weight, and nothing on all sectors, on fusion or on $so(n)$. That is what is
   proved.

No step needs a new idea. Not done: no Lean build, no numerical check.
