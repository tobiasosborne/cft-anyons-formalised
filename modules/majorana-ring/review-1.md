# Review 1 of majorana-ring
Reviewer: Claude Opus 5.6 (high). Prover: not recorded in the interface. 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, `module.toml`, inputs: `field-creation` is declared but not cited in either proof. Remove it, or keep it on purpose for Lean.
2. **nit**, `module.toml`, statement of `fock`: it writes `2\delta_{xy}`, the Lamport proof writes the database macro `2\kron{x}{y}`. Use the
   macro in the interface too.
3. **nit**, for the Lean prover, ⟨1⟩6: `IsFockRep.mul_self` has the scalar as `((‖f‖ ^ 2 : ℝ) : ℂ) • 1`, and the hypothesis `hγ` has the
   numerals 2 and 0 as operators. Only casts are needed.
4. **nit**, for the Lean prover, ⟨1⟩11 and ⟨1⟩12: the hypothesis `hirr` needs only `Commute T (γ x)` for x < 4r, so invariance of K and of its
   orthocomplement under the γ_x is enough. The version for all c(f) is correct but not needed.

No blocker, no major, no minor.
## Checked
**Statement against the source** (`research/ising-limit.md` §1 and F5.1 at d0661a7, unchanged since). `seam`, `orthonormal`, `span` and
`rotation` are the one-particle part of F5.1. `fock` is an addition and the notes say so.
- Convention: from ⟨v_x, e_p⟩ = √(2/n) e^{ikx} I get a(e_p) = (2n)^{-1/2} Σ_x e^{-ikx} γ_x for the mode p of momentum k. This is the c_k of
  the source, which annihilates for 0 < k < π. So the vacuum of `fock` is the one of the source, and not its conjugate.
- Rotation: ρ gives e^{-2πi(m+1/2)/n} on branch 0 and -e^{2πi(m+1/2)/n} on branch 1. This agrees with
  (-1)^{|S_π|} e^{-2πiP/n}, P = Σ_{S_0} p - Σ_{S_π} p, in F5.1 item 3, and with γ_x ↦ γ_{x+1}. The signs hold for every x in ℕ, across the
  seam too, because both sides are given by the formula for all x.

**Steps.** I re-derived all of ⟨1⟩1 to ⟨1⟩12. The points that carry weight:
- ⟨1⟩2: only the real part is δ_{xy}. For odd d the two branches cancel, for d = 2s ≠ 0 the sum telescopes to sin(πs)/(2 sin φ), and
  |s| < 2r gives sin φ ≠ 0.
- ⟨1⟩3: n real-independent vectors in a space of real dimension 2·2r = n.
- ⟨1⟩8: the signs of the four terms, with the inner product conjugate linear in the first slot.
- ⟨1⟩9: the step keeps the earlier conditions by anticommutation and gains the new one by a(e_q)² = 0. No spectral or dimension argument
  enters, so F may be any Hilbert space ≠ 0. The case a(e_q)ξ = 0 is treated.
- ⟨1⟩10: conditions on the 2r basis vectors give all f by antilinearity, which ⟨1⟩7 proves for complex scalars.
- ⟨1⟩11 and ⟨1⟩12: the c(f) are self-adjoint, so K reduces them, the projection onto K is scalar by hypothesis, and Ω ≠ 0 in K makes the
  scalar 1. This is the only use of irreducibility, and it is needed: without it the vacuum is not cyclic in general.
- r = 0: there are no generators, the hypothesis says that every operator on F is a scalar, so dim F = 1. c = 0 and any unit vector satisfy
  all five conditions. In `rotation` both sides are vectors of the space 0.
- The γ_x with x ≥ n are not constrained and not used, in the statement and in the proof.

**Numbers** (numpy, errors at most 1e-14).
- r = 1, 2, 3, 5: `seam`, `orthonormal`, real rank n and ρ v_x = v_{x+1}, for x up to 3n. The two explicit formulas of `majorana-ring-site`
  agree with √(2/n) e^{-ikx} at the momenta of `majorana-ring-modes`.
- n = 4 and 8: Jordan–Wigner matrices on dimension 4 and 16, conjugated by a random unitary, permuted and with random signs. The relations of
  c, a(f)a(g) + a(g)a(f) = 0, antilinearity and c(v_x) = γ_x hold. The construction of ⟨1⟩9 from a random vector gives a vacuum for
  random f, and the words in the c(e_p) applied to it span the whole space (rank 4 and 16).

**Lean types.** The five output types elaborate against the `lean_form` of the two new definitions and the existing `IsFockRep` (with `sorry`,
in a scratch file outside the repository). They say what the statements say, and `IsFockRep` has the same five conditions as the
database entry.
