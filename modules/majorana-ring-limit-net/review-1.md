# Review 1 of majorana-ring-limit-net
Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, `module.toml`, inputs. `even-algebra-rules.generator` is declared and used nowhere, neither in the proof nor in the prose. Drop it. The definitions
   `two-branch-one-particle`, `majorana-ring-modes` and `majorana-ring-embedding` are declared and their symbols occur in the statement, but they are
   never cited. Cite them at $\TwoBr$, $\RingMod{r}$ and $\RingEmb{r}$ in **interaction** and **net**.
2. **nit**, `module.toml`, notes on **net**. "The heats converge in trace norm, so it is a full output limit" is not the reason. Full output convergence
   does not mention the heats, as remark (3) says. The reason is that strong* convergence of $V_rA_r\adj{V_r}$ with a common bound is the definition
   when the isometry of the limit is the identity.
3. **nit**, notes on **propagation**. "at t = 1" means $\theta=1$, the temperature of the heat. The letter t is the time in the statement.
4. **nit**, for the Lean prover, `interaction` and `local`. In `majoranaSite r (x + 1)` with `x : Fin (4 * r)` the sum must be taken in ℕ. In `Fin` it
   would wrap at x = n-1 and lose the sign of the seam. As the types stand they elaborate to `↑x + 1` in ℕ and in ℝ (tried in Lean). Keep it so.

## Checked

**interaction.**
- The algebra is defined for every subset S. Isotony is `mono`, which needs only the inclusion of the generating sets. For disjoint S, S' the labels
  differ, since equal labels give equal points, so orthonormality below n and `commute` apply. The hypothesis of `commute` on the range of j is <1>1, which I
  re-derived from the definition of the even part. S empty gives the scalars.
- The term x = n-1: its support is {p_{n-1}, p_0}, $\gamma_n=-\gamma_0$ by `seam` at x = 0 with r ≥ 1, so the term is in the algebra of the sites n-1 and 0.
  Self-adjointness there uses n-1 ≠ 0.
- The constant: $-\frac r{2\pi}\sum(\one+\ii\gamma\gamma)=\frac r\pi\RingHam{n}{\gamma}$ and n/4π = r/π. The subtracted energy is $\frac r\pi\RingGround{n}$.

**local.** Mesh 1/n, range at most 1/n, norm at most r/π = (1/4π)/(1/n). The labels meeting x are x-1, x, x+1 modulo n. For n = 4 these are three
different labels, and σ(x) and σ(x+2) are disjoint. The logarithm: $\frac1n\log(1+n^2/4\pi)\le\frac2n\log(1+n)\to0$. All clauses of `uniformly-local-family` and
`interaction-bounds` are covered, positivity of the constants included.

**net.** Read against the Lean structures `HeatLimit.FullOutput` and `HeatLimit`, and the database entries `local-limits` and `limit-net`.
- With one parameter and the identity as the isometry of the limit, full output convergence is a common bound for all k and the two strong limits. This
  is <1>18, and total boundedness is trivial.
- ⊆: the local limit gives one open O for all k with closure in q⁻¹(I). `weak` asks for A_r at every r with one bound. The shift r = k+1 and A_0 = 0 supply
  this, and the filter is that of the neighbourhoods of ∞. The matrix element is $\ip\xi{V_rA_r\adj{V_r}\eta}$, as `weak` states it.
- ⊇: `limits` for J gives the bound 2‖T‖ at every r and both strong limits, the adjoints included. The one region is O = q⁻¹(J). Its closure lies in
  q⁻¹ of the closure of J by continuity of q, and is compact as R/Z is. The sites agree: x/n in q⁻¹(J) if and only if the turn point of x/n is in J.
- Inner continuity is a clause of `two-branch-net.net` for the net with the same algebras, and its notion "compactly inside" is "closure of J in I".
  The bicommutants are taken in the right order, and E(I) is its own bicommutant.

**propagation.** The heat limit is passed to k+1 with `heat-limit-comap`, whose hypothesis is k+1 → ∞. Its heats are $\ee^{-(H_k-e_k)}$ by **interaction**, so θ = 1
and the time t/θ is t. The velocity is 2e·1·3/(4π) = 3e/2π. The space is compact, the K_{k+1} are finite dimensional, q⁻¹(J) is open and the closed
neighbourhood (`cthickening`, infimum of the distances) is the one of the input. `time-translate` has the same sign in the input and in the output, and
the estimate is symmetric in t. The bound is consistent with the true motion: the limit generator has the one-particle energies m + 1/2, which
is 1/2π turns per unit of time, below 3e/2π.

**Numerics**, r = 1 and r = 2, on the full Fock space with the vectors $\RingSite{r}{x}$ of the database: seam sign, anticommutation relations, sum of the terms minus the
energy equal to $\RingGen{r}$, self-adjoint terms, norms equal to r/π, the seam term as an element of the sites n-1 and 0, three overlaps at every label, and
commutation of the generators for all disjoint pairs of sites. All hold to rounding.

**Source.** Rows F5 and L83: the ring, the seam, proper arcs only and the even part agree with the source. The module claims nothing for disconnected sets or the whole
circle.
