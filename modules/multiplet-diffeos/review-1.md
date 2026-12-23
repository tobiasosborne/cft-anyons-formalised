# Review 1 of multiplet-diffeos

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

Read at commit 3161a08a. No upstream row (briefs/goals-2026-12-23.md, ruling 1), so the statement was judged on its own.

## Findings

No blocker, no major, no minor.

1. **nit**, notation: the letter s is used for the inclusions s_i of ℓ²(ℕ) into h, for the matrix s ∈ SL(2,ℝ) in (j) and ⟨1⟩4, and for the parameter s ∈ S in (i), and S is a set of points of the circle and a subset of ℝⁿ.
   No step is ambiguous. Writing κ_i for the inclusions would remove one of the three.

## Checked

- **Statement.** True for every finite ι. For ι empty h = {0}, 1 = −1 on h, and every sum is 0, so (a) to (j) hold. The text and the Lean type of the output say the same, and the text in module.toml is the text in
  lamport.tex. The types of the five inputs are word for word those of the modules they name (script).
- **⟨1⟩1 to ⟨1⟩3.** Re-derived. T ↦ T^ι respects products, real multiples and inverses, and T^ι s_i = s_i T. The basis change in ⟨1⟩3 is hilbert-schmidt-absorption.basis with R = T^ι bounded and real linear, h complete, and it is an
  identity in [0,∞], so it may be used before any sum is known to be finite. It covers every Hilbert basis of h, as (h) and (i) ask.
- **⟨1⟩4, (j).** Rigidity is used for one fermion only. Complex linearity of Q_g comes from clause (f) of spinor-diffeos.exists for the class of s, so v(s)⁻¹Q_g is a complex-linear operator, as majorana-space-rigidity.scalar asks. It preserves MajSp(S) for
  every S: Q_g f ∈ MajSp(gS), gS = sS, then the direction "only if" of (M2). The scalar is real and the map isometric, so it is a sign. The components are taken after that, in ⟨1⟩10, so one sign serves all of them.
  The remark is right that rigidity is false for two or more components (exchange two of them), and that (e) alone does not give (j).
- **⟨1⟩7.** The signs of (D2) and (D3) do not depend on the vector, so they do not depend on the component.
- **⟨1⟩8.** For real nonnegative terms, a finite sum in [0,∞] is the summability of the Lean type.
- **⟨1⟩9, (i).** The signs σ_s are those of one fermion. Only the products σ_s Q_{d_s} f are used as continuous functions of s, never the signs or Q_{d_s} f alone. The second claim contains no signs, and both sides change by none. The inner sum is the same for
  every i, and a finite sum in [0,∞] of terms that tend to 0 tends to 0.
- **(d).** The exponent (n + 1/2)θ and the matrix are those of spinor-mobius.exists and of net-mobius-rotation.

Not checked: the five input modules, which were taken as given.
