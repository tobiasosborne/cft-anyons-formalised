# Review 1 of central-charge-diagnostic

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5 (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface `smeared` and `commutators`. Write the normalised lift as a total expression, for example `let ξ̂ (i : ι) := (‖M.lifts.lift i ξ‖⁻¹ : ℝ) • M.lifts.lift i ξ` with the actual lift projection. It is zero at a zero lift and agrees with normalisation on the eventual set used in the proof. In `commutators`, spell out the inherited hypotheses and the bound site type `l' : ZMod (M.N i)`, and give \(h\) by a local expression using the density projection. This makes the common assumptions and the cyclic addition explicit in the intended Lean type.
2. **Nit**, statement and remark. Say that convergence alone implies none of the hypotheses, as in upstream R1′. Failure of convergence for a unit vector can rule out the conjunction, so “tests none of the hypotheses” overstates the scope restriction.

## Checked

- Compared with upstream R1′, §2 and §4 and its independent review at `213a115`. The mode relation at \(2,-2\) gives \(B\xi=(c^s/12)\xi\). The weak limit at \(g=1\) gives \(c^s/2\) on a unit vector. The uniform stage bound controls the two errors in replacing the stage adjoints with lifts. Dividing by the lift norm squared preserves the limit because that norm tends to 1, which also makes the normalised lifts eventually well defined. The charge is fixed before the unit vector is chosen.
- For either sign of the angle, the first two exponential remainder estimates give the cubic error \(3|\theta|^4/2\). There are \(2RN_i\) ordered off-diagonal pairs within range when \(2R<N_i\). With the commutator bound \(2C^2N_i^2\), the total error is at most \(6RC^2(2\pi R)^4/N_i\). The cyclic shift gives \(H_{-r}=-H_r\) for the commutator sums, so the odd weights make the two terms add. Substituting \(h=(2\pi/N_i)\ell\) gives the factor \(-4\pi\mathrm i s\) in the operator approximation and the outer factor of two gives \(-8\pi\mathrm i s\) in the limit. The calculation also covers \(R=0\), when the sums vanish.
- The typed target is complex convergence to the embedded real charge. Moving the fixed nonzero prefactor inside the limit is equivalent to the informal formula. Both outputs carry the nontrivial filter through the common hypotheses in prose and types. The nontrivial case uses it in the weak-limit input. As bare convergence claims, the outputs are automatic for the bottom filter.
