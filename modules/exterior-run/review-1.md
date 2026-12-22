# Review 1 of exterior-run

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **nit**, prose proof. Describe the complementary **open cell arc** by its strict turn inequalities. The half-open bins omit the final endpoint, and the Lamport proof already handles both endpoints correctly.

## Checked

- The statement agrees with the Lean type in the interface and in `modules/sector-interval-algebras/Statements.lean`. The start $j$ is an integer and the two uses in the conclusions pass to its class or the class of $j+r$. The positive lengths and upper bounds are exactly the hypotheses of the two proper cell arcs. The construction provides the positive fraction of exterior bins used in L68 §3.
- In ⟨1⟩1–⟨1⟩2, the complementary arc of $I$ is proper, so the cited lift theorem applies. With $L=b-a$, the integer count $\lfloor nb\rfloor-\lceil na\rceil$ is strictly greater than $nL-2$ and at most $nL$. The chosen threshold gives $0<cn\le r<n$ and hence $0<n-r<n$.
- In ⟨1⟩3, write a bin as the class of the canonical start for the tested run plus its offset. Its open lift sits within the open lift of that run. Any other representative differs by a multiple of $n$, hence translates its lift by an integer. The preimage of the open complement consists of disjoint translates of $(a,b)$, so the open bin lift lies in one translate. This gives weak endpoint bounds on the lifted closed bin, including when either bound is attained. Translating back subtracts a multiple of $n$ and puts the bin's representative in $[j,j+r)$. The argument applies to a tested run of $n-1$ bins, including one over the seam.
- In ⟨1⟩4, openness and disjointness put $I$ outside the closure of the complementary arc. In the lift $[b,b+1)$ this excludes $b$ and every turn in $[a+1,b+1)$, giving $b<t<a+1$. The floor and ceiling bounds therefore put every such $t$ strictly inside the complementary run's lift, even when both grid endpoints are exact. This also covers a complementary run with only one bin.
- An exact arithmetic check on 16,704 lifts for $5\le n\le12$ verified the bound, the equality with the set of bins whose closed cells lie in the closed exterior, and both inclusions. The cases included negative starts, starts above $n$, seam crossings, grid and off-grid endpoints, and chosen and tested runs of $n-1$ bins.
