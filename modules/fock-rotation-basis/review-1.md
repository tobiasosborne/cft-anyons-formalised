# Review 1 of fock-rotation-basis
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 7bc2b443.
Verdict: ACCEPT
## Findings
1. **nit**, statement of `basis`: the text does not say that h is a Hilbert space, the type has `[CompleteSpace h]`, and the proof says it in its first paragraph. Write "of a complex Hilbert space h on F".

No blocker, major or minor.

## Checked
**Statements.** For both outputs the text in `module.toml` and the statement environment are the same words, and the Lean type says the same up to finding 1. I read the types, I did not elaborate them. Nobody had read these statements independently before, so I tested them.

- `basis`, κ empty: h = 0, F = ℂΩ, the only S is ∅ and A_x = z(x). One mode: A_x is z(x) on Ω and z(x)e^{2πiεx} on b_{k}, and b_{k} is odd. The energies may be negative or not integers.
- `basis`, phases: no group law, continuity or measurability of x ↦ A_x is assumed, and none is claimed for z. The basis is chosen before x, so it is one basis for all x. A phase that is not measurable gives such a z and does no harm.
- `phase`: z is an arbitrary function, also here. The conclusion forces it to be a character, for every x and not almost every x. The indices i and j in ⟨1⟩6 and ⟨1⟩7 do not depend on x, which is the point of the proof. The energies need not be integers.
- `phase`, the hypotheses are needed: in dimension one, with E = 0, E' = 1 (0 not attained) one gets z(x) = e^{2πi(s−1)x}. Without E, E' ≥ 0, take E = {0, −1} and E' = {0, 1} in dimension two: z(x) = e^{2πi(s−1)x} is possible. The index sets are not empty by assumption.

**Proof.** ⟨1⟩1: D_x is onto by the inverse phases, so it is an element of h ≃ₗᵢ[ℂ] h, as `functor` wants. ⟨1⟩3: `unique` for U = Γ_x and V = A_x gives A_x = z(x)Γ_x, in this order. ⟨1⟩4: the last property of the occupation basis asks for ΓΩ = Ω and the relation with the fields, both in ⟨1⟩2, and the product of the phases is e^{2πix∑ε}. ⟨1⟩5 to ⟨1⟩8 re-derived: E_i + E'_j = 0 from x = 1/(2u).

**Inputs.** The three declared types are those of the modules, all verified, and their hypotheses are met. The claim on even parts is taken over from `basis` of fock-representation-rules without a change.
