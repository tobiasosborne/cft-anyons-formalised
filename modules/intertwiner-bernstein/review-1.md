# Review 1 of intertwiner-bernstein
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, notes of the interface against step <1>1: the notes take Φ on the lattice of the closed subspaces and name `OrderHom.lfp_induction`, the proof takes the lattice of all
   subspaces and shows invariance with the largest invariant subspace of M. Both are correct and give the same M, because every fixed point of Φ is closed. Bring the notes in line with the proof.
2. **nit**, prose, last sentence of the fourth paragraph: "by transfinite induction from below" is replaced in the Lamport proof (<2>4) by a shorter argument without ordinals. The prose could use it too.
## Checked
- **Statement.** True as written, and the Lean type says the same: four hypotheses on (a, b), with `star` for the adjoint. No separability, no non-triviality and no condition on a and b beyond the four relations.
- **Order of quantifiers.** Proved. Φ, its least fixed point M, N = (VM)^⊥ and T are built in <1>1 to <1>4 from V and W alone. The pair (a, b) first appears in <1>5, for the M that is already fixed.
  One T therefore serves all pairs, as in the Lean type `∃ T, ∀ a b`.
- **Zero spaces.** If H = 0, the isometry W forces K = 0, and symmetrically. Then M = 0 and T = 0 is unitary. Inside the proof M = 0 happens exactly when W is onto, and T = W⁻¹. N = 0 happens exactly when V maps M onto K.
  Then M^⊥ = W0 = 0, so M = H and T = V. No step divides or picks a vector. The supremum of the empty set of subspaces is the zero space, as <2>1 says.
- **Every step re-derived.** Φ reverses inclusions twice, so it is monotone. M = Φ(M) is an orthogonal complement, hence closed and complete, so VM and WN are closed and M^⊥ = (WN)^⊥⊥ = WN.
  T is isometric because Vm ⊥ y and m ⊥ Wy, and onto because VM is closed.
- **Invariance.** <2>2 uses V a* = b* V for b and V a = b V for b*. <2>3 uses W b* = a* W for a and W b = a W for a*. So all four relations are needed and all four are used, each on the right side.
  <2>4: Φ(M₀) is invariant and lies in Φ(M) = M, so it lies in M₀, and M is the infimum of the L with Φ(L) ⊆ L.
- **Example.** H = K = ℓ²(ℕ) and V = W the unilateral shift S. Then Φ(0) = span(e₀), Φ(span(e₀)) = span(e₀, e₂), and M is the closed span of the even vectors, M^⊥ = S(span of the even ones) = the odd ones.
  T exchanges e_{2k} and e_{2k+1}. The naive choices V and W are not onto here, so the lemma is not empty.
