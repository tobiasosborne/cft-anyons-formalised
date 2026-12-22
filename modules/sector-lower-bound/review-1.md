# Review 1 of sector-lower-bound

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **Minor**, steps <1>2 and <1>10. Declare and cite the existing blessed truths `mathlib-tensor-orthonormal-basis` for the tensor inner product and `mathlib-exp-series-calculus` for passing the sum defining the exponential through the continuous stage equivalence.
2. **Minor**, step <1>5, last sentence. For the case in which no trial accepts the puncture, cite the idle-coordinate range condition in `kernel-multiplicity-bound.kernel`. The submodule `(range j_q).comap i_q` is zero in this case, so all idle coordinates vanish. The kernel-energy inequality already covers this case.
3. **Nit**, `module.toml`, output statements. State the ambient unitary fusion category explicitly. In `stage`, specify the nested standard solution from $Y$ and quantify the gap hypothesis over all punctures, as in the Lean type and the Lamport statement.

## Checked

- The threshold from `kernel-multiplicity-bound.uniform` is quantified before the word spaces, rows, charts, program and $s$. Its Lean witness uses only $\sigma$ and $\varepsilon$, with $c_0\ge 0$ required for the theorem. With $s=N^2$, the selector and hopping weights are $N^{108}$ and $N^{40}$, and $N\le s$, $\|B\|\le 2N^6\le s^6$. The strict input bound $\|K_q\|<N$ supplies the weak bound required by `sparse-program.energy`. Classical decidability on $Q$, $0<R$, and nonemptiness of `Fin d` are available from the data.
- The chart input agrees with its declared output, including $Y_k=\mathcal D_{k+2}$, preservation of $\mathcal D_N$ by the program, and the comparison maps used by `HasGap`. The trace-form expressions in `HasGap` are squared Hilbert norms. The final head has index $N-1$, so its branch index is $N-2$. The path words have distinct coordinates indexed by trial, mark position and step. Their squared norms already sum to $\|y\|^2$ by `kernel-multiplicity-bound.kernel`. The only contributing program on a path word acts by $(Z/\delta^2)(1\otimes K'_q)$ and therefore contributes $Z\langle t_{q,j},(1\otimes K'_q)t_{q,j}\rangle$. This gives the real-part bound with coefficient $-c_0$. At the smallest data size $N=4$, the branch indices are $0,1,2$, the final head has index $3$, and the normalization is $1+7\delta^2$.
- The `form` and `unused` inputs give $J^*J=1$, the common kernel as $\operatorname{ran}J$, $HJ=JL$, self-adjointness, and the floor $N^{108}/2$ on the orthogonal complement. Self-adjointness and the intertwining kill both mixed terms. The final quadratic-form inequality uses $c_0+\varepsilon\ge0$. The decompositions hold for an empty list of trials, zero morphism spaces and a zero ring space.
- In `stage`, the nested pairing is standard, and `ring-of-blocks.unitary` applies for every $m$, including $m=0$. Its map is `siteRegroup` after substitution of $M=Nm$. The site-Hamiltonian hypothesis supplies $S_pW=WH_p$. The real-part inequality transfers to the diagonal block of the natural family at every puncture. The family is self-adjoint by the star equivalence and has the required `all-puncture-lower-bound.heat` hypothesis with $m=-(c_0+\varepsilon)$, for all $t\ge0$. Multiplicativity and `stage-algebra.norm` transfer its exponential and norm to the stage algebra.
- Both outputs are one-ring estimates for the L68 construction. The argument uses `sector-clock-chart.chart` as supplied. The verdict is conditional on establishing that open dependency.
