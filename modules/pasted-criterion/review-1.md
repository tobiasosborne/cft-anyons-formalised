# Review 1 of pasted-criterion

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (xhigh). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **Nit**, ⟨1⟩2/⟨2⟩1 and its uses. Write `u = U(g)` to distinguish the implementing unitary from the family `U`. Cite `circle-net-local-implementers` at the use of (D1) in ⟨1⟩2/⟨2⟩3 as well.

## Checked

- The three typed outputs match the statements and the cited definitions. L62 §2 and L76 §3 use the type III argument for the criterion. This module replaces that step for a pasted family and proves the stated helper outputs.
- ⟨1⟩1. Lift $J$ to $(a,b)$ of length less than one, and choose a lift $c\in[a,a+1)$ of an interior point of $L$. The interval $[a,\max(b,c)]$ has length strictly less than one. The two margins $\delta$ leave a gap of length $\delta>0$ in the circle after enlarging it to the support arc $P$. The verified dilation applies on the whole closed interval, even if $c$ is outside the lift of $J$ or equals an endpoint. Its slope can be chosen positive with $s\le\varepsilon/2$, and $|t-c|<1$ for $t\in(a,b)$, so one such diffeomorphism sends the entire image into $L$. This works across ∞ and for lengths arbitrarily close to one.
- ⟨1⟩2. Fixing the exterior pointwise and injectivity give $gJ\subseteq P$, and a homeomorphism preserves properness. The support condition puts $u$ in $A(P)$. Unitality, multiplication and the adjoint rule make $Y=\pi_P(u)$ unitary. Compatibility is used along $J\subseteq P$, $gJ\subseteq P$ and $gJ\subseteq L$. In particular it applies when $P,L$ together cover the circle. Covariance and those three restrictions give $Tua u^*T^*=Y\pi_J(a)Y^*$. Conjugation by $Y^*Tu$ has the claimed direction. This uses (D1) and (D2) and the indicated algebraic fields of the family.
- ⟨1⟩3. The order $(I',I)$ of the split places $A(I)$ in the second factor with the identity in the first. Preservation of the Gram matrices of product vectors gives a well-defined isometry on their linear span in both tensor constructions. The images span dense subspaces by surjectivity of $e_m$, so completion gives the stated unitaries. Regrouping yields $Q\,\mathrm{place}_i(a)=(1\otimes a)Q$ on a dense span, and $Q^*S$ gives the desired implementation. At $n=2$, the complement of the selected slot is a single slot and the argument uses $e_1$.
- ⟨1⟩4 and ⟨1⟩5. The strict gap at cut 0 gives the short core arc, including for $n=2$. The lifted difference $[1/4,3/4]$ separates both closures modulo a turn. Only the core and family fields of `IsPasted` are used. The open disjoint arc $J$ lies in the proper arc $I^{\mathrm{compl}}$, so one unitary on the latter suffices for all bounded $J$, including when $I^{\mathrm{compl}}$ goes through ∞. The assumption on $\lambda$ is applied only on bounded arcs.
- A norm-one vacuum rules out $H=0$. The premise $T$ then rules out $K=0$ in `one_arc`. For one-dimensional $H$, the algebras and slot actions are scalar and the unitary tensor identifications work. The argument uses the core and compatibility clauses alone from the pasted-family hypothesis. It requires no type III, separability, Haag duality or strong additivity.
