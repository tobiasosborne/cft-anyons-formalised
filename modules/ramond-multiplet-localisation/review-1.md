# Review 1 of ramond-multiplet-localisation
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 31e15f8b.
Verdict: ACCEPT
## Findings
1. **nit**, steps ⟨1⟩2, ⟨1⟩4 and ⟨1⟩5: `\TurnArc`, `\MajSp`, `\NetArcCompl` and `\rperp` are used without a citation, though their four definitions are declared as inputs. Add `\dref{turn-arc}` in the first line of ⟨1⟩2, `\dref{majorana-space}` in ⟨1⟩4 ⟨2⟩1, and `\dref{complementary-circle-arc}` and `\dref{real-orthocomplement}` in ⟨1⟩5 ⟨2⟩1. The meaning is the one of the database in all four places.
2. **nit**, `notes` of `module.toml`: they say that the absorption is applied "on n copies of ℓ²(ℕ) and on h₂". The proof applies it once, on h₂ (⟨1⟩9), as the remark says. Correct the note, so that the Lean prover does not look for the second one.

No blocker, major or minor.
## Checked
**Statement.** The text in `module.toml` and the statement environment are the same words, and the Lean type says the same: S is onto h₂, the cut is required for every component, and the sum is finite for every Hilbert basis. I read the type, I did not elaborate it. It is true for one fermion too: there m = 0, and h₂ has the missing direction of the frame, so the target is all of h₂ and not only B(Y). An empty ι would give zero spaces, so excluding it hides nothing.

**Proof**, every step re-derived.

- ⟨1⟩2: both cases. For c < a + 1 the free interval is (c, q) with q < a + 1 ≤ p + 1. For c = a + 1 the hypothesis c < b + 1 gives a < b, and the free interval is (p, b). The intervals (sₗ₊₁, sₗ) are disjoint, shorter than one, and inside (p, q) ⊆ (a, a + 1), so the point of a stays outside J.
- ⟨1⟩4: D_L acts copy by copy, so the sum is n times that of one copy. Cx lies in Y, which is what (a) of `extension` needs.
- ⟨1⟩5: K ⊆ int(Mᶜ) because K is open, so the two inputs give real orthogonality. All pairs of indices are covered, also gₗ against g'ₗ.
- ⟨1⟩6: D_A and D_G are adjoint for the real inner products, with both signs checked. The bound 2Σ‖D_G E_k‖² uses only that the gₗ are real orthonormal. This is the point where "good" does not suffice as it stands, and the step closes it.
- ⟨1⟩7: (0, ipₗ − p'ₗ) = iD_A gₗ + A(igₗ − g'ₗ). It uses that gₗ and g'ₗ are localised in J, not only orthogonal to I.
- ⟨1⟩8 to ⟨1⟩10: h₂ is separable and infinite-dimensional. Φ is isometric and onto, and D_Φ(0, f_k) = (q₁, W(0, q₂)) has the norm of D_Q f_k.
- ⟨1⟩11: Sx = Q⁻¹Φ(0, By) = Q⁻¹(By, 0) = By for x localised in I.

**Inputs.** The types of all twelve module inputs are those of the modules. Eleven are verified, and `ramond-frame-rules.extension` is open and reviewed together with this one.

- `hilbert-schmidt-absorption`: `basis`, `symm` and `comp` give exactly the three rules for good maps, and all spaces are complete. `absorption` wants a basis indexed by ℕ, the three real orthogonality relations for all pairs of indices, and the summable defect. ⟨1⟩7 and ⟨1⟩8 give these.
- `split-rotation.pairs`: for one arc and one ε, used for each Kₗ with ε = 2⁻ˡ.
- `arc-lifts.exists_turn_arc`: gives b' < c' < b' + 1. The shift into [a, a + 1) is done in ⟨1⟩2.
- `ramond-local-equivalence.one_particle`: used for J, and the point of a is not in J.
- `ramond-one-particle.cut`: the equivalence and the real mean value of the image are both in the type.

The Lean names in the remark exist, and the two that it calls private are private.
