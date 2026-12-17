# Review 1 of fock-dgamma

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, `hop` and step $\langle1\rangle1$. Use the database wedge-basis notation $\wb{b}{J}$ from $\dref{wedge-basis}$, with $b$ the ordered site basis. The current $\sv{J}$ assigns a wedge to the site-vector macro. Declare the definition input and use the registered notation in the interface and both proofs.
2. **Minor**, step $\langle1\rangle8$ and its uses. Declare and cite the existing definition $\dref{operator-exponential}$ for the operator power series. The differentiation and adjoint arguments can then start from that series as written.
3. **Nit**, interface notes. The time bound uses the exponential of $\dG{p}{h}$ directly. It depends on self-adjointness, the exponential identities of $\langle1\rangle8$, and the commutator bound. Remove the claim that it uses the output `exp_dgamma`.

## Checked

- Compared W11 Steps 3–5 and W42 §1 with the zero-based site convention. The ordered-basis sign is determined by the parity of the number of occupied indices strictly between the endpoints. For $n=3$, $J=\{1,2\}$ and $2\to0$, the result is $-e_0\wedge e_1$, so the one-body seam amplitude $\gamma t$ gives $-\gamma t$ in that sector. At $n=2$, the forward bond and the reversed seam act on the same pair and add by linearity. On a filled pair both hopping directions vanish.
- Re-derived the contraction formula from row-zero cofactor expansion with the determinant pairing and conjugate linearity in the first slot. In $K_{S,D}$, orthonormal expansion reconstructs $Dx_i$ and moving it past $i$ factors cancels the cofactor sign. Setting $S=1$ and $D=h$ gives $\dG{r+1}{h}$. Taking adjoints reverses the order and $\langle he_k,x_i\rangle=\langle e_k,h^*x_i\rangle$ gives the claimed adjoint. For $h=i|2\rangle\langle0|$, the forward matrix coefficient from $e_0\wedge e_1$ to $e_1\wedge e_2$ is $-i$, and the reverse coefficient for $h^*$ is $i$.
- Checked the norm route separately. Taking $D=1$ in the slot sum gives $(r+1)1$ and hence the squared annihilation sum. Expanding $v$ in the target basis gives $\langle g_s,A_v\zeta\rangle=\langle v,u_s\rangle$ with the stated conjugation. Two Parseval identities give the source sum $\sum_s\|D^*u_s\|^2$ and the target sum $\sum_s\|u_s\|^2=(r+1)\|\zeta\|^2$. The exterior-map norm input at degree $r$ and Cauchy–Schwarz give one factor of $\sqrt{r+1}$ from each space. Slotwise subtraction gives exactly $K_{S,h_MS-Sh_N}$. Rechecked degree $0$, degree $1$, $S=0$, and degrees above either dimension, and compared the construction and bound with explicit minor matrices for rectangular complex maps.
- Checked the composition and adjoint inputs used for unitary conjugation. Re-derived the exponential identity by the product rule and the time bound by differentiating $e^{i\tau Y}We^{-i\tau X}$. The derivative has the stated sign and the bound over the interval between $0$ and $t$ gives $|t|$ for both time directions.
