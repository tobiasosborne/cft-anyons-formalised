# Review 1 of bracket-differences

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5 (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, `bracket_forms` and steps ⟨1⟩3 and ⟨2⟩1 under it. The interface gives convergence for every filter, while the Lamport statement and the proof via ⟨1⟩2 assume a nontrivial filter. State `bracket_forms` for all filters and put the case split in its proof. For the bottom filter use `tendsto_bot`. In the nontrivial case the given argument applies. Bind the lifts in the type as the lifts of `M`.

## Checked

- Compared with R1 §3, Steps 1–2 and the upstream review at `213a115`. For the lattice adjoint, conjugation changes \(m\) to \(-m\), including the real constant at \(m=0\). The limit adjoint is applied to a vector in the invariant domain to identify the product limit. Subtracting in the two operator orders gives the commutator limit.
- Both mode pairs have phase `ω^(s m (j-l) + s k l)`. The fourth difference multiplies it by `(ω^(s(j-l))-1)^4`. Using \(M=CN_i\) in the accepted bound gives \(4RC^2(2\pi R)^4/N_i\). The finite difference commutes with the form limit and the product of the lift norms remains eventually bounded. Testing the zero form against the image vector itself suffices in the invariant domain.
- Both `adjoint` and `fourth_diff` have `[l.NeBot]` in their types and the hypothesis in their statements. A bottom-filter system has arbitrary limit modes. On the domain ℂ take \(L_m=m^2\mathbf1\) for the plus chirality except set \(L_{-1}=0\), and take the minus modes zero. The adjoint identity fails at \(m=1\). Separately, on ℂ² take the plus modes supported at \(m=0,1\) with noncommuting values. The same-chirality bracket at \(k=1\) has finite support and is nonzero, so its fourth difference cannot vanish identically.
