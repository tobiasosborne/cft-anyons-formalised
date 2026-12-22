# Review 1 of object-copies-unitary

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **minor**, step <1>4, substep <2>2. The eigenvalue step uses algebraic closure of $\mathbb C$ without a declared truth. The existing blessed `mathlib-complex-algebraically-closed` entry suffices. Declare and cite it, and take a root of the positive-degree characteristic polynomial of left multiplication on $\operatorname{End}(S)$. The resulting kernel contains a nonzero vector. The remainder of the step gives the claimed dimension.
2. **nit**, steps <1>2 and <1>8, substep <2>4 of the latter. Say “all terms with $i\ne j$ vanish.” The diagonal term may vanish too when $A_j$ is a zero object.
3. **nit**, interface. The `biproduct` input is unused in the kernel-based proof, as the Lamport remark notes.

## Checked

- Both scratch Lean types agree with the interface and the Lamport conclusions. Lean's diagrammatic composition gives $d^*d=1_D$, $d^*v_i=0$, and $\sum_i v_i v_i^*+dd^*=1_X$ for `complement`, and $Uv_i=w_i$ for `unitary`. The input `IsObjectCopies` imposes orthogonality between different indices, regardless of whether their objects are isomorphic.
- Re-derived the normalization of a mono $f:K\to X$. From $g^*g=f^*f$, $gx=0$ implies $(fx)^*(fx)=0$, and positivity and monicity give $x=0$. Left multiplication by $g$ on the finite-dimensional endomorphism space is then surjective. A right inverse $y$ satisfies $g(yg-1)=0$, giving the left inverse too. This argument includes $K=0$, where the identity is the zero morphism. It uses precisely the two clauses of `positive-dagger`.
- The sum $Q=\sum_i v_iv_i^*$ is a self-adjoint idempotent. Normalize its kernel inclusion to obtain $d$, so $Qd=0$ and hence $d^*v_i=0$. Factoring $1-Q$ through $d$ yields $dd^*(1-Q)=1-Q$, while $d^*Q=0$ makes that product $dd^*$. For the empty family $Q=0$ and one may take $D=X$, $d=1_X$. If $X=0$, the copy equations force the $A_i$ to be zero objects, and a zero object is a valid complement.
- For every simple $S$, the two Hom decompositions subtract the same finite sum $\sum_i\dim\operatorname{Hom}(S,A_i)$ from $\dim\operatorname{Hom}(S,X)$. The complements therefore have equal simple multiplicities. Only the complement summands used for this comparison are required to be simple. Repeated $A_i$ contribute with their index multiplicity, and zero $A_i$ contribute zero. A unitary matching the complement summands gives $U=\sum_i w_iv_i^*+cu d^*$, with both inverse identities and the action on each $v_i$ following from orthogonality. For empty families $1_X$ works, including at the zero object.

The recorded upstream rows L41 and L68 are reviewed. The result gives the complement-matching extension used in their local code construction and applies to charged objects as well as unit copies.
