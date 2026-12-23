# Review 1 of critical-ising-ring
Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, statement (6). "for every ξ ∈ H" lacks "as r → ∞", which `majorana-ring-net.limits` has. The type has `atTop`. Add the three words in
   `module.toml` and `lamport.tex`.
2. **nit**, statement (1) and <1>7. The input has the creation part $a^*_{\beta,m}$, the statement writes $\adj{a_{\beta,m}}$, the adjoint of the annihilation part. They agree because
   $c_r(f)$ and $c_r(\ii f)$ are self-adjoint. Say so in <1>7, or write $a^*_{\beta,m}$ as in the input. The type uses `fieldCreation`, so Lean is not affected.
3. **nit**, for the Lean prover, <1>9. Take X from `majorana-ring-heat.heat` once, before the families enter. The clause for the families is quantified inside the existential of that
   output, in fixed universes, which fits F' in `Type u` and K in `Type u` (the output `even_part` puts K in the universe of F').

## Checked

**Clause by clause**, each against the declared input.
- Existence of the objects. `majorana-ring.fock` has exactly the hypotheses on $F_r$ and $\gamma_{r,x}$, 0 ≤ x < n, and holds for every r. For r = 0 there are no sites, irreducibility makes $F_0$
  one-dimensional, and $\RingMod{0}=0$. Even parts exist by `even_part`, and $K_r$ is finite dimensional by `finite`, since $\RingMod{r}=\CC^{2r}$. $\TwoBr$ is complete, as `exists` requires.
- (1) The site n enters the Hamiltonian through x = n-1. There `seam` (r ≥ 1) and the hypothesis $\gamma_{r,n}=-\gamma_{r,0}$ give the same operator. For r = 0 both sums are empty, and only
  the first claim is made. The formula is `hamiltonian`, which needs r ≥ 1, and is stated for r ≥ 1.
- (2) `isometry` and `even` for the complex-linear isometry $\RingEmb{r}$, every r. The vacuum, the intertwining relation and $jV_r=U_rj_r$ are what they give.
- (3) `net` has all six clauses, for the same (c, Ω) and j.
- (4) The first claims, (i) and (ii) of `heat`, word for word.
- (5) Part (iii) of `heat`. Its hypotheses are the Fock representations, the even parts, finite dimension and the relations (2), for all r. The stage r = 0 is included: the
  generator is 0 there and the heat is the identity of a one-dimensional space.
- (6) `limits` and `weak` with $B(I)=\EvenAlg{c}{\TwoBrSp{I}}$. Same bound 2‖T‖, same filters, same matrix elements.

All twelve module inputs are used and all are accepted or verified. The Lean type and the text have the same clauses, with the same restriction to r ≥ 1 in the seam and in the formula of (1).

**Hypotheses not empty.** For every r the Fock space of $\CC^{2r}$, of dimension $2^{2r}$, carries such a family. I built it for r = 1 and r = 2 from the database vectors: the seam sign, the anticommutation
relations and the formula in (1) with $\RingGround{n}=-n/2-1/\sin(\pi/n)$ hold to rounding, and $\RingGen{r}$ on the even part is positive with lowest eigenvalue 0. The constant also follows by hand:
$\sum_{\beta,m}\sin(2\pi(m+\frac12)/n)=1/\sin(\pi/n)$.

**Wording.** The title and the statement claim the even part of the vacuum sector of two Majorana branches. That is what (2) to (6) identify: the algebras of the arcs, the vacuum, the heat and
its unitary group. Even means even in the total parity. No clause mentions a spin field, a Ramond sector, covariance or a map between rings, and the remark says so. Remark (2) is right that the limit objects are chosen before the families and
that the statement does not say it. Row F5 of the source has the same restriction. The module does not claim the wavelet tower of that row, that is, no circuit between
rings of different size.
