# Review 1 of fpdim-conjugate

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, step <1>5 and the matching paragraph of the prose. The step proves the fundamental theorem of algebra from scratch. The proof is correct, but the fact is in the pinned Mathlib as `Complex.isAlgClosed` (Mathlib/Analysis/Complex/Polynomial/Basic.lean:52). Repair: add a truth "$\mathbb C$ is algebraically closed" with that locator, declare it as an input, and replace the step by a citation. Lean should use the instance in any case.
2. **minor**, database entry `mathlib-minpoly-degree-one`. The statement omits the hypothesis that $B$ is nontrivial (`variable [Nontrivial B]`, Minpoly/Basic.lean:212). For $B=0$ it is false: the minimal polynomial is $1$, of degree $0$, while $x$ lies in the image. Repair: say "a nontrivial $A$-algebra $B$". The use in step <2>2 of <1>6 is unaffected, since $B=K$ is a field.
3. **minor**, interface. The statement of `strict` uses the database term "full support", but `full-support` is not a declared input and is not cited. Repair: declare it and write `\dref{full-support}` in the last sentence of `strict`.

## Outside this module

The blessed truth `mathlib-bounded-algebraic-integers-finite` is **false as stated**. This module does not cite it, but `nonintegral-no-tower` (open) declares it. Mathlib assumes `[IsAlgClosed A] [NormedAlgebra ℚ A]` (Embeddings.lean:92); the entry says only "a normed field". Counterexample: $K=\mathbb Q(i)$, $A=\mathbb R$. There is no ring homomorphism $K\to A$, so the bound is vacuous and the set is all of $\mathbb Z[i]$, which is infinite. Repair: require $A$ to be an algebraically closed normed field that is a normed $\mathbb Q$-algebra, or state it for $A=\mathbb C$, which is all K3 needs.

## Checked

- **Statement against the source.** `alg_int` and `bound` contain EGNO Prop. 3.3.4 (1) (read in the authors' PDF, egnobookfinal.pdf), with a Galois conjugate replaced by an arbitrary character $R\to\mathbb C$. `strict` is the equality case in kinematics.md, Theorem B (ii), and intervals.md, K3 step 2. Assuming only $[X:\mathsf 1]\ge1$, $[X:y]\ge1$ and nonnegativity is a correct weakening of full support. Embeddings $\phi\colon K\to\mathbb C$ replace $\sigma\in\mathrm{Gal}(L/\mathbb Q)$ without loss for these uses. The hypothesis "some $d_x\notin\mathbb Z$" is the one in K3 and is satisfiable (Fibonacci, Haagerup, half-$E_8$).
- **Step <1>1.** With $A_{zw}$ the $b_w$ coefficient of $Xb_z$, $\sum_wA_{zw}d_w=d(X)d_z$, with the index order as written. The column argument, the one-label case and monicity are right. $X$ is arbitrary, with no sign condition.
- **Step <1>2.** Re-derived the max-ratio argument. $r\ge1$ makes the cancellation legal, and no left/right convention matters.
- **Step <1>3.** The strictness comes from $m_{\mathsf 1}m_y>0$ and $\mathrm{Re}\,\chi_y<d_y$, and $y\ne\mathsf 1$ is proved before the two terms are separated.
- **Step <1>5.** Checked the growth bound, the nested squares and the local decrease $1-|c|t^k+Bt^{k+1}<1$. All correct.
- **Truths**, each compared with the pinned Mathlib source.
  - `mathlib-finite-adjoin`: $S$ is finite and integral over $\mathbb Q$ by <1>1, inside $\mathbb C/\mathbb Q$. Hypotheses met.
  - `mathlib-integrally-closed`: used for $\mathbb Z\subset\mathbb Q$, after integrality of $q$ is pulled back along the injection $\mathbb Q\to\mathbb C$. Met.
  - `mathlib-minpoly-degree-one`: used for $\mathbb Q\subset K$ with $K$ a field. Met, see finding 2.
  - `mathlib-separable-roots-count`: $p$ is irreducible over $\mathbb Q$ and splits in $\mathbb C$. Met.
  - `mathlib-embeddings-realise-conjugates`: $K$ is a number field by <1>4 and $\mathbb C$ is algebraically closed of characteristic zero. Met.
- **Computed.** The eigenvector identity and $\det(d(X)I-A)=0$ for random $X$, the bound, and the strict inequality for random nonnegative $X$ meeting the two coordinate conditions, on $\mathbb Z[S_3]$ with the sign character, the Haagerup ring and Fibonacci with the conjugate character, and $\mathbb Z[\mathbb Z/3]$ with a genuinely complex character.
- The Lamport file compiles against the shared preamble.
