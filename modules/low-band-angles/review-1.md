# Review 1 of low-band-angles

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, the four module input types. If taken literally on arbitrary operators, these summaries omit the self-adjointness required by the referenced outputs. For example, at threshold zero the spectral line of `[[0,1],[0,2]]` has a projection that fails to commute with the matrix. For `norm_le`, the matrix `[[0,2],[0,1]]` has lower form bound $a=-1$ and both eigenvalues at most $c=1$, yet sends the second unit vector to a vector of norm $\sqrt5$. For `count` and `form_ge`, take $T=i\one$ on the complex line, $W=H$, $a=c=0$ and $b=1$. The low spectral space formed from real eigenvalues is zero, so both conclusions fail. Include the finite-dimensional self-adjoint setting of the referenced outputs in the summaries. The Lamport proof establishes that setting at step $\langle1\rangle4$.
2. **Minor**, output types `rank` and `angle_rev`. The literal `rank` field states the subspace equality and dimension relative to $K$. The prose also gives the dimension of the range of $P$, identifies the bottom spectral projection, and gives its threshold independence. The literal `angle_rev` field states two bounds on the angle. The prose gives the comparison of the two constants, which is independently proved in step $\langle1\rangle14$. Include those conclusions or mark them as derived, with the comparison written as $\beta/(\Gamma-\beta)\le 2\beta/\Gamma$. The eigenvalue descriptions in `low_norm` and `high_form` are equivalent restatements on the reducing subspaces.

## Checked

- Compared the interface with L8 §2 and the linked review at `d907147`. The threshold selects the same lowest band. The source's equal-rank singular-value step is replaced by the direct estimate on the high band, which yields the stronger reverse constant.
- Re-derived self-adjointness of $A$ from the Loewner bound, the form estimates with endpoints $\beta$ and $\Gamma-\beta$, and the low operator norm by applying the spectral bound at $\beta$. For the forward angle use $A(\one-P)z=(A+B)z-Bz$ on the low band. For the reverse angle use $(A+B)(\one-Q)w=(\one-Q)Bw$ for $w$ in the range of $P$. Coercivity on each complement and contraction of orthogonal projections give the respective constants. The denominator comparison holds also when $\beta=0$.
- Checked $K=0$, $P=\one$ and $\beta=0$. For $A$ diagonal with entries $0,5$, the first coordinate as the range of $P$, and $B$ with off-diagonal entries $1$ and diagonal entries $0$, the low eigenvalue is $(5-\sqrt{29})/2$ and both angles are about $0.189$. This is below the reverse bound $1/4$ and the forward bound $2/5$.
