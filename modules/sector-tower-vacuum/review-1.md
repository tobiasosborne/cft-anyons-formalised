# Review 1 of sector-tower-vacuum
Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

No findings.

## Checked

- Both output types match the interface and the Lean declarations in `SectorTowerVacuum.lean`. `sectors` applies to any index type, since `some i` uses the supplied sector and `none` is the vacuum sector of the irreducible net. `tower` needs finiteness. It chooses one tower and simultaneous spins after the net, family and length bound. Punctures and twists are absent from this lemma.
- The tower of `sector-tower-exists.exists` supplies the bin count, penalties and exterior comparisons for the supplied entries. The separate vacuum construction makes `(T none).T = F.T` an equality of encodings, as needed in the joint interval argument. A supplied entry equivalent to the vacuum is still a `some i` entry. The statement makes the equality only at `none`.
- For the vacuum exterior comparison the stage identity can be supported on a run in the exterior for all large stages, since the mesh tends to zero. The matrix elements converge to those of the identity because $T_k^*T_k=P_k$ and $P_k\to 1$ strongly. The identity intertwines the vacuum with itself and its range is all of $H$. This is the use of `exterior-example.vacuum` in ⟨1⟩5.
- An empty supplied family leaves the vacuum and still requires the tower and its encodings. For $\ell\le0$ the exterior tests alone are empty. Positive $\ell<1$ tests all arcs of length strictly less than $\ell$ using the same tower. This is the net-side ingredient in the length-restricted version of L68, with no claim of a tower chosen before the length bound. I checked the existing Lean proof against the stated outputs and did not rerun it.
