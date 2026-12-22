# Review 1 of real-commutant-criterion

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (xhigh). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

1. **Minor**, ⟨1⟩1 and ⟨1⟩2. Declare and cite the existing definition
   \dref{projection-onto-subspace} for the real orthogonal decomposition and for the
   projection onto the closed orbit in the direct sum.

## Checked

- The three types in `module.toml` agree with the Lamport statements. The fixed-point
  equations describe the range of an `IsStarProjection`, the closure in `local` is
  the complex orbit closure, and `iff` has the stated density and containment
  hypotheses. This comparison checks the statements against the types as written.
- In ⟨1⟩1, inside $\operatorname{ran}P$ as a real Hilbert space, the closed real span
  $W$ of $iPY$ is real orthogonal to $X$. The joint annihilator hypothesis
  gives $W^\perp\cap X^\perp=\{0\}$ there. Thus the real orthogonal-to-$W$
  component of $\eta$ vanishes. The condition on $\theta$ places it in
  $W^\perp$ by self-adjointness of $P$ and
  $\operatorname{Re}\langle\theta,iPw\rangle=-\operatorname{Im}\langle\theta,w\rangle$.
  For instance, on $\mathbb C^2$, take $P$ onto $\mathbb Ce_0$,
  $X=\{e_0\}$, and $Y=\{e_0+e_1\}$. The two annihilators in the range are
  $i\mathbb Re_0$ and $\mathbb Re_0$.
- In ⟨1⟩2, the real and imaginary tests give complex-linear identities in the
  operators after decomposing them into self-adjoint parts. The closed orbit in
  $L\oplus L$ reduces each $\delta(a)$ by adjoint closure. The off-diagonal
  block $e$ of its projection $E$ therefore lies in the commutant. The
  imaginary-part test, extended to all commutant elements, gives
  $\langle\xi,e\omega\rangle=\langle\omega,e\xi\rangle$. The two sides are
  $-\|E(\xi,0)\|^2$ and $\|(1-E)(\omega,0)\|^2$, respectively.
  Their vanishing forces $E$ to fix $(a\omega,0)$ for every $a$, hence
  $(\xi,0)$ by the orbit-closure hypothesis alone. Since $E(\xi,0)=0$, this
  proves the local claim for a possibly noncyclic vector.
- In ⟨1⟩4, the pairing gives the vanishing commutator expectation for
  self-adjoint $x,s$. Bilinearity extends this to all $x,s$. Because
  $M\subseteq N'$ and $x$ commutes with $M$, the substitution
  $s\mapsto a^*sb$ supplies all matrix coefficients on $M\omega$.
  Density and boundedness force the commutator to vanish, giving
  $x\in N''=N$. For the forward direction, density supplies the orbit-closure
  hypothesis of ⟨1⟩2.
- For $R=M_2(\mathbb C)\otimes 1$ on $\mathbb C^2\otimes\mathbb C^2$ and
  $\omega=e_0\otimes e_0$, the orbit has complex dimension two and
  $|e_1\rangle\langle e_1|\otimes 1$ is a nonzero operator that annihilates
  $\omega$. The local tests on $R\omega$ have real rank four. The vector
  $e_1\otimes e_1$ passes both tests in the ambient space, showing the role of
  the orbit-closure hypothesis. For $\omega=0$ the orbit closure is $\{0\}$,
  and the cyclic statement with $\omega=0$ applies on the zero space.
- As a check on the converse with a proper $N$, take $M=M_2(\mathbb C)\oplus
  M_2(\mathbb C)$ on $\mathbb C^2\oplus\mathbb C^2$, with
  $\omega=(e_0,e_0)$, and let $N$ consist of scalar multiples of the
  identity. This $\omega$ is cyclic for $M$, and the nonzero
  $\xi=i(e_0,-e_0)$ satisfies both tests for $N$. The commutant contains
  independent scalars on the two summands.
