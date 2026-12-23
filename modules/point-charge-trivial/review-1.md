# Review 1 of point-charge-trivial
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

No blocker, no major. The statement is true, the type says the same as the words, and every step holds. `point-dilation` is `open`; its
statement was taken as given, and it supplies everything that is used.

## Findings
1. **minor**, interface, hypothesis `hHaag`: it is not needed. `mobius-net-haag-duality.main` is verified and gives
   `A.toCircleNet.IsHaagDual` for every `LocalMobiusNet`, without any hypothesis. Repair: drop `hHaag` and Haag duality from the
   statement, add that output as an input, and cite it in <2>2 of the last step. If the hypothesis is kept on purpose, the notes
   should name the module instead of "goal G14 proves it". The same holds for strong-additivity-from-finite-index.
2. **nit**, step <3>1 of <2>9: <2>5 is applied to $y_k$ and needs $y_k\ge0$, which is not stated. It follows from
   $0\le\lambda z_t(x)\le y_k$, or from positivity of $E$. Add "$0\le y_k$".

## Checked
- **The input `point-dilation`, clause by clause.** (i) and (iii) for $L_0$, $R_0$ give the invariance of $S$. (iii) for
  $(-\infty,a)$ gives $\beta(D)=D$. (ii) gives $\beta(A(V))=A(V)$ and the invariance of $\varphi$; `mobiusDilate (-log 2)` is $x\mapsto x/2$
  in Lean. (iv) has the direction $B^*A(L_t)B=A(L_{2t})$ that the stretching needs. (v) for both sides, $0<t<r$. (vi) is for operators that
  commute with $A(L_0)$ and $A(R_0)$, and every element of $S$ does. (vii) is the limit from the right, which is the one used. The copy on
  `main` and the one in the worktree have the same statement.
- **(vi) is plausible as stated.** On paper $n_{t/2^k}^{-1}b^kn_tb^{-k}$ is the identity on $(a,d)$ and near $0$, $a$ and $d$, so its implementer
  is, up to a phase, a product of elements of $A(L_0)$ and $A(R_0)$. This is not a review of that module.
- **<1>1.** All of it re-derived. The gaps of $(a,d)$ and $(0,\infty)$ are $(d,0)$ and $(-\infty,a)$. $V$ is unbounded, which
  `two-arc-gap-index.main` allows. $\beta=\mathrm{Ad}\,C$ on $P$ is proved on generators through a unitary in the commutant, so no
  normality of $\varphi$ is needed. $T_sA(R_0)T_s^*=A(R_s)\supseteq A(K_2)$ and $A(L_s)\supseteq A(L_0)$ need $s>0$, as the text says.
  $\varphi(y_k)=\varphi(\beta^k(y_k))$ is allowed because $\beta^j(y_k)\in P$ for all $j$. The constant in <2>7 does not depend on $s$ or $k$.
  `IsNormalOn` is continuity on norm-bounded parts, and $\|z_s(y)\|\le4\|y\|^2$ is the bound it needs. $t$ is fixed for all of $S$ before
  $k$ grows in the last step.
- **<1>2.** Admissibility for $gI$ is the statement for $u^*vu$, with the quantifiers in the right order.
- **<1>3, <1>4.** The maps were computed in exact arithmetic at 2000 random rational parameters: the images of $0,p,q,\infty,w$, the images of
  sample points of the three arcs, $\rho(\pi)\tau_{-c}\rho(-\pi)=u/(1+cu)$ and its range, and the matrix of two-arc-gap-index <1>3
  (`scratch/point-charge-trivial/maps.py`).
- **Inner continuity** is proved here from covariance and the continuity of $U$. The version in the library, which assumes strong
  additivity, is not used.
- **Last step.** $x\in A(I^c)'$, and Haag duality for the arc $I^c$ with $I^{cc}=I$ gives $x\in A(I)$. The order of $J_1,J_2$ does not matter
  in the hypotheses.
- **Degenerate cases.** $T=0$ and $\dim H=1$ are covered by the same argument. Uniqueness of the vacuum and separability are not used.
- **Circularity.** No module below this one, `point-dilation` included, has strong additivity in the type of an output.
