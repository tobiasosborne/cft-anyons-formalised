# Review 1 of sector-time-width

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

None.

## Checked

- Both outputs agree with their drafted Lean types and the interface. `width` uses the ring operator at the chosen puncture, tests both weights in `IsTimeResolution`, and requires positive widths tending to zero with $\eta_k c_k\to\infty$. `inverse_cells` gives the same conclusion with the real reciprocal of $n_k$. The latter recovers the ring convergence at the width specified in L57 §4 and L68 §2.
- At ⟨1⟩1 and ⟨1⟩4, $n,R>0$ and self-adjointness suffice for the uses of `sparse-program.isometry` and `sparse-program.energy`. The right derivative of the heat law on $\ker T^*$ gives $K_0y=cy$. For $x\in\ker E^*$ the two orthogonal components of $x$ then have energies $c$ and $N$, giving the bound by $c\le N$. This also covers a zero encoding and a vanishing complementary component.
- At ⟨1⟩2–⟨1⟩5, the schedule supplies the dimension bound and copies, and the sector energy bounds give $\lVert E_{q,k}\rVert\le c_k<N_k$ for every trial. The probe supplies the weight and cup isometry witnesses and the standard pairing. The nested block pairing and the puncture pairing are standard, and the puncture half-braiding is unitary. With twist matching and $N_k>0$, `gap`, `selects`, and `phase` give the test constant $1$, the selected line with the specified normalised identity, and the phase equation required by `sector-word-limit.band`. I took that open input as stated. The block-to-site intertwining and comparison use the same regrouping, with $(n_kR_k)m_k=n_k(R_km_k)$. Unitarity preserves the form estimate and the complementary bound $N_k^{36}/4\ge c_k$, and composition with the contraction $T_k$ preserves the comparison error.
- At ⟨1⟩5 and ⟨1⟩10, for fixed $g$ and $\rho$ the short-time theorem gives $\varepsilon,S$ first. The ring-band input then gives $N_0$ for $\sigma=1$ and this $\varepsilon$, uniformly in the stage data. The stage cutoff combines $N_k\ge N_0$, $\eta_k\le1$, and $\eta_k c_k\ge S$ for the given width sequence. Both complementary estimates hold with $g=c_k$ in the short-time input's gap parameter, and the sector heat input and sparse code supply the strip-unitary intertwining hypotheses.
- At ⟨1⟩6–⟨1⟩12, the model supplies the stage tower and the scaling limit supplies the compatibility of the inclusions and identifies the limit isometry in `vector-limit.tower`. Taking $m=k$ and using partial isometry gives the summable tail bound on $j_k\Lambda_k-J\Lambda_k^*\Lambda_k$. Its adjoint and the strong convergence of the initial projections give convergence of the adjoint comparisons. The squeezed strip averages converge by dominated convergence and are uniformly bounded by $\lVert f\rVert_1$. The late-stage error is at most $\rho\lVert\zeta\rVert$ on each test vector for arbitrary $\rho>0$. Finally $n_k\to\infty$ and $c_k/n_k\ge n_k$ verify the width conditions for $1/n_k$.
