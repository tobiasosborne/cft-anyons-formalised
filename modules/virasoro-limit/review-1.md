# Review 1 of virasoro-limit

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5 (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, `local-mode-system` as used by the interface. State \(0<N_i\) at every stage explicitly and give Lean a corresponding `NeZero (N i)` instance. Positive size is implicit in “ring sizes” and in the registered ring-site and lattice-mode definitions. The eventual inequality \(2R<N_i\) alone cannot supply positivity for the all-stage mode and smeared-bracket constructions.
2. **Minor**, interface `vacuum`. Replace `(c from relations)` with `(c : ℝ)`, keeping the displayed `hc` for the specified chirality. The prose and proof quantify over any real charge satisfying that identity. Expand `(same hypotheses)` so the nontrivial filter is explicit. The nonnegativity in the prose follows immediately from the equality in the type.

## Checked

- Compared the theorem with upstream R1 §1–3 and its independent review at `213a115`. An upstream system gives an instance with index \(N>2R\) and its at-top filter, or equivalently with \(N_i=i+2R+1\) on the natural numbers. The pairwise part of (L) gives the density bounds and commutator range. The modes and real zero-mode shifts agree as defined. For (V), set \(P_N=J_NJ_N^*\). These are orthogonal projections and `‖\(1-P_N\)ξ‖ ≤ ‖ξ-J_NΛ_N ξ‖` on the dense domain. The contractions \(1-P_N\) extend this convergence to all vectors by density. Thus the embeddings satisfy the stage-embedding constructor, and `‖J_N^* ξ-Λ_N ξ‖ ≤ ‖ξ-J_NΛ_N ξ‖` gives the required lifts. The invariant domain and the one-mode limits are precisely those in (V).
- The two Ward hypotheses give all of (W), for each distinguished index and every other mode. The upstream family in (O) supplies the scalar commutant and uniformly bounded strong-star approximants. Its fixed proper closed arc \(I\) is admissible. If no site of the \(R\)-neighbourhood of \(j\) maps into \(I\), the eventual support in \(I\) is outside the neighbourhood. The observable clause of (L) then gives the commutation required by `CoarselyLocal`. This checks the source-to-interface implication.
- In the reverse direction, the formal hypotheses recover (V) and (W) along the given filter, the eventual pairwise part of (L), and the combined consequence of (L) and (O) used in Step 5. A general instance need not supply all integer sizes or a separate stage family of local observables on arcs with the global commutation clause of (L). Its coarse approximants are given by their commutations, possibly over a proper closed set, and need not be supplied as supported observables in such a family. This is a generalisation of the source at the hypothesis level. `smeared-bracket` exactly reproduces the source sum using the point of the circle represented by \(l/N_i\).
- The fourth-difference output gives the same and mixed cases of the accepted algebraic calculation. The real scalar from the scalar lemma gives \(12B=c^s\mathbf1\). These identities agree with Lean's `IsVirasoro` including the factor \(1/12\). At \(m=2,n=-2\) the bracket is \(4L_0+(c/2)\mathbf1\), and the adjoint relation gives the squared norm in the vacuum claim. The unit vector rules out the zero-space case there. `relations` carries a nontrivial filter explicitly, and `vacuum` inherits it from the common hypotheses. The two outputs invoke inputs that require it.
