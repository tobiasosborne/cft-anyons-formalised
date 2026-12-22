# Review 1 of even-split

Reviewer GPT-6.2 Sol (high). Prover Claude Opus 5.6 (high). 2026-12-22.

Verdict: ACCEPT

## Findings

1. **Minor**, ⟨1⟩12 and the prose proof of the factor. Declare and cite `hilbert-tensor-comm` for the spatial flip. Resolved in the accepted revision.

## Checked

- The graded tensor input uses \((c,\Omega)\) twice and all four parity properties supplied by `exists_parity`. Shale–Stinespring takes exactly the resulting Fock representation, the surjective real isometry \(R\), the Hilbert basis and the summability hypothesis. Intertwining gives \(1\otimes B_{f,g}\) for \(f,g\in V\) because the two parity factors square to \(1\), and \(B_{f,g}\otimes1\) for \(f,g\in W\). With \(\Gamma=P\otimes P\), both \(U^*\Gamma U\) and \(P\) anticommute with every source field. Their product therefore meets irreducibility's commuting hypothesis. Squaring \(U^*\Gamma U=\sigma P\) gives \(\sigma^2=1\) since the unit vacuum makes \(F\) nonzero.
- The parity characterization with `hc`, `hj` and the chosen \(P\) identifies \(jj^*=(1+P)/2\). For \(C=c(g_0)\), the norm-one hypothesis gives \(C^2=1\) and anticommutation with \(P\) gives \(Cjj^*C=(1-P)/2\). The two terms in \(\Phi=Q_+\otimes j+Q_-\otimes Cj\) have orthogonal first-leg supports, so \(\Phi^*\Phi=(Q_++Q_-)\otimes1=1\). Its final projection is \(Q_+\otimes(1+P)/2+Q_-\otimes(1-P)/2=(1+\sigma\Gamma)/2=Ujj^*U^*\). Thus \(X=\Phi^*Uj\) is a surjective linear isometry and \(\Phi X=Uj\) for either sign.
- The rank-one test \(a(z)=\langle\Omega,z\rangle x\) forces any \(T_0\) commuting with \(B(F)\otimes1\) to act on \(x\otimes y\) by \(x\otimes Sy\), where \(S=\kappa^*T_0\kappa\) and \(\kappa y=\Omega\otimes y\). The converse follows by factorwise multiplication. Taking the commutant of the adjoint-closed conjugated first leg gives a von Neumann algebra \(N\). The flip after \(X\) makes the membership equivalence exactly \(S\otimes1\) on \(H\widehat\otimes F\). The choices \(K_1=H,K_2=F\) satisfy the same-universe requirement of `IsTypeIFactor`.
- Range invariance from `hc` and `hj` gives \(B_{f,g}j=jB'_{f,g}\) and supplies the commutant input in its vector form. For \(V\), real orthogonality to \(g_0\) gives two anticommutations with \(C\), so \(B_{f,g}\) commutes with \(C\) and \(XB'_{f,g}X^*=1\otimes B'_{f,g}\). The generators are adjoint-closed under exchange of \(f,g\), so their bicommutant lies in \(N\). For \(W\), \(B_{f,g}\) commutes with \(Q_\pm\), giving \(XB'_{f,g}X^*=B_{f,g}\otimes1\), which commutes with the transported \(N\).
- An empty \(V\) gives a scalar even algebra, and an empty \(W\) gives the full algebra on the right. The two formulas for \(Rf\) force every common vector to be zero, whose field is zero. The vacuum lies in \(j(H)\). The unit field \(C\) swaps the two parity spaces, and any nonzero finite-dimensional \(h\) is excluded by the surjectivity of \(R:h\to h\oplus h\). If \(F\) were finite dimensional, the square relation would inject \(h\) real-linearly into a finite-dimensional operator space. If \(H\) were finite dimensional, the parity swap would make \(F\) finite dimensional.
