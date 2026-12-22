# Review 1 of tensor-commutation

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. Date: 2026-12-22.

Verdict: ACCEPT

## Findings

1. **Minor**, ⟨1⟩3 and ⟨1⟩4. Declare and cite the existing definition
   \dref{projection-onto-subspace} for the real and complex orthogonal projections.
2. **Minor**, ⟨1⟩3 and ⟨1⟩5/⟨2⟩7, including the prose versions.
   Put $\operatorname{Re}$ on the inner products in real inequalities and real norm
   expansions. Keep the separate identity asserting that the quadratic form is real.
3. **Minor**, ⟨1⟩5/⟨2⟩1. Fréchet–Riesz is invoked without a declared truth.
   For a direct repair using the closed-kernel projection, handle the zero
   functional separately. For a nonzero bounded complex-linear functional
   $\ell$, take $u\ne0$ in $(\ker\ell)^\perp$ by subtracting the projection
   onto the kernel from a vector off the kernel. Then
   $h-(\ell(h)/\ell(u))u\in\ker\ell$, so the representative is
   $\overline{\ell(u)}u/\|u\|^2$, with norm
   $|\ell(u)|/\|u\|\le\|\ell\|$.
4. **Nit**, the `pairing` input type in `module.toml`. Write “real orthogonal”
   also for the individual tests on $\eta,\theta$. The cited output and the
   Lamport step already specify that meaning.

## Checked

- The `main` type has the asserted algebras and complete complex Hilbert spaces.
  The `net` type unfolds to `main` with both algebras equal to
  `A.algebras J.compl`, as in the definition of `CircleNet.HasTomitaAt`.
  The `pairing` and `local` inputs agree with the source interfaces, with real
  orthogonality in both tests. This is a semantic comparison of the written types.
- In ⟨1⟩3, polarising the zero quadratic form of $A-A^*$ gives self-adjointness.
  The hypothesis on $\|Av\|^2$ gives positivity and makes $1-A$ contractive.
  The real skew-adjoint operator $iA$ preserves $V$ and its real orthogonal
  complement, so it commutes with the real projection $\rho$. Substituting
  $iv$ gives $A\rho(iv)=i\rho(Av)$, and $A\gamma=-\gamma A$.
  The odd signs in the resulting power identity are accounted for by $1-A$
  on the right. Norm growth for $1+A$ then forces $A\gamma=0$, giving
  $\rho(Av)=Av$ for $v\in V$.
- In ⟨1⟩4 the closures of the complex orbits reduce the respective algebras
  by adjoint closure. The pairing applies on the range of each projection,
  even when a commutant test vector has a component outside that range.
- In ⟨1⟩5, both representing maps are conjugate linear since their values sit
  in the first inner-product slot. Moving $P$ across the inner product gives
  $F=pFq$ and $G=qGp$. The tensor tests put $G(ax)$ in $V_2$, $F(by)$
  in $V_1$, and $G(cx)$ in $V'_2$. The paired one-factor orthogonality
  gives $F(V'_2)\subseteq V_1$, $F(iV_2)\subseteq V'_1$, and
  $G(V'_1)\subseteq V_2$. For the middle inclusion, $i$ occurs in the
  second slot of $\langle G(cx),i\eta\rangle$, so its imaginary part is
  $\operatorname{Re}\langle G(cx),\eta\rangle$.
- The composition $A=GF$ is complex linear, with
  $\langle Ak,k\rangle=\langle Fk,Fk\rangle=\langle k,Ak\rangle$ and
  $\|Ak\|\le\|Fk\|$. For $\eta\in V_2$ the inclusions give
  $iA\eta\in V_2$, then ⟨1⟩3 gives $A\eta\in V_2$.
  These two tests force $A\eta$ to be complex orthogonal to $Ny$ while
  $qA\eta=A\eta$. Hence $A\eta=0$ and $F\eta=0$.
  For self-adjoint $d\in N'$, $iqdy\in V_2$ by commutation, so
  $0=\langle Gh,iqdy\rangle=i\langle Gh,dy\rangle$.
  Thus $Gh,iGh\in V'_2$, giving $FGh,-iFGh\in V_1$.
  The two tests and $pFGh=FGh$ give $FGh=0$, and
  $\|Gh\|^2=\langle FGh,h\rangle=0$. Density of elementary tensors
  gives the required $\zeta=0$.
- In ⟨1⟩6, $p\otimes q$ is a product of the generators for the tensor
  product of the two commutants, and hence commutes with $S$.
  In particular $PS\omega=S\omega$. $P$ can be moved onto the fixed
  $X$-vectors in the tests of $iPT\omega$, and onto $S\omega$ in the
  conclusion. The argument allows $T\omega$ to leave the range of $P$.
  In ⟨1⟩7 the sign for $ST-TS$ is
  $-2i\operatorname{Im}\langle T\omega,S\omega\rangle$.
  After bilinear extension to arbitrary $S,T$, polarisation first in $x$
  and then in $y$ recovers all coefficients on elementary tensors. This uses
  both $u+v$ and $u+iv$ in each variable and works for a general
  sesquilinear form. The inclusions in ⟨1⟩8 and ⟨1⟩9 then follow from the
  bicommutant definition and inclusion reversal.
- In a matrix check with both factors $M_2(\mathbb C)\otimes 1$ on
  $\mathbb C^2\otimes\mathbb C^2$, choose $x=y=e_0\otimes e_0$.
  Each orbit has complex dimension two and a nonzero algebra element
  annihilating the vector. The real tensor tests on $\operatorname{ran}P$
  have rank eight, its full real dimension. Taking $T$ to flip the second
  coordinate of the first factor gives $T\omega\ne0$ and $PT\omega=0$.
  Taking $S$ to flip its first coordinate gives $PS=SP$ and
  $PS\omega=S\omega$. If either $x$ or $y$ vanishes, $P=0$ in ⟨1⟩5
  and $\omega=0$ in ⟨1⟩6. The same steps allow a zero Hilbert space.
  A separate complex $2\times3$ coefficient-matrix check reproduced both
  slot identities and the quadratic form of $GF$.

## Proposed database entries

- If ⟨1⟩5/⟨2⟩1 keeps the invocation of Fréchet–Riesz, add an entry for
  `InnerProductSpace.toDual` and its inverse evaluation rule
  `InnerProductSpace.toDual_symm_apply`. Pinned Mathlib `fc4f59e5`,
  `Mathlib/Analysis/InnerProductSpace/Dual.lean`, lines 130–136 and 174–180,
  gives the conjugate-linear isometric equivalence for a complete complex
  inner-product space and the bounded complex-linear functionals on it.
  The direct proof in finding 3 uses the existing projection definition.
