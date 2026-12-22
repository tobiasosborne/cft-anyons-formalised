# Review 1 of common-code-lifts
Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **nit**, prose, “The operators in the fibres” (3). Replace “that is” with “so” before the consequence about $x'_l=x_l$. The stated one-way consequence is what the proof uses. Equality of masks also requires that a label absent from the run for $x$ is absent for $x'$.

## Checked

- Both M6 statements in `Statements.lean` match their stated outputs. In **pasted** the run is chosen before the bases, and the witness at each nonzero fibre acts on the whole tensor power. In **exists** the same $\Lambda$ is in scope for the vacuum identity and for the universal sector identity, with the sector Hilbert space, family, data and local element quantified after $\Lambda$. The proof uses the common run supplied by **pasted** for every local element.
- Re-derived the $2/n$ collar bound for both endpoints of each meeting enlarged cell. Checked the wraparound endpoint and half-open bin membership. Equal masks fix both endpoints, radii and transitions of every meeting cell as required by `pasted-locality.agree`. For each omitted slot, `pasted-representation.commute_place` applies since its enlarged cell is disjoint from the test arc.
- Slotwise rotation preserves the omitted-slot commutants. Changing rotations in those slots leaves the conjugated operator equal. The conjugated operators satisfy the exact norm, adjoint, commutant and equal-mask hypotheses of `window-lifts.exists`. Its nonempty basis index comes from the net's nonzero vacuum vector. The pasted families preserve adjoints and contract norms on the local algebra.
- The vacuum citations provide the lifts of the cuts and the existence of the pasted representations, and identify the vacuum code as a special case. For any supplied sector, `moving-sector.intertwines` applies to the already chosen pasted representation at each nonzero fibre. The termwise identity uses only the bounded operators at the fixed local element. Zero weights, including the empty grid when $g=0$, require no fibre witnesses. This gives the common stage representatives used in L68.
