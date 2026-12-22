# Review 1 of short-time-band
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings
1. **minor**, step <1>1: the interface lists the blessed truth `mathlib-riemann-lebesgue`, but the proof never cites it.
   It re-proves the lemma from the continuity of translations in L¹, an external fact with no `\tref`. Repair: replace the
   justification by "\tref{mathlib-riemann-lebesgue} with w = -y/2π, since e^{-2πivw} = e^{ivy}, and |w| → ∞ as y → ∞".
2. **nit**, statement: the interface calls the middle space 𝒳, `lamport.tex` and `prose.tex` call it K. Use one letter.
3. **nit**, for the Lean prover: ‖Ug X t ξ‖ = ‖ξ‖ (step <1>4) exists in the library only as private lemmas, e.g.
   `norm_stripUnitary_apply` in `AveragedProbes.lean`, which is not a declared input. Derive it again from the definition.
   The proof needs no group law, and not U_{-t}* = U_t: step <1>11 uses only the intertwining at -t and its adjoint.

## Checked
- **Quantifiers.** ε and S are chosen in <1>2 from f and ρ alone, before all spaces, operators, g, η and φ. The Lean type has
  the same order. Nothing later enlarges them: ‖Q‖, ‖B‖, the dimensions and g do not enter a constant. η ≤ 1 is used
  only in <1>9, to replace εη|u| by ε|u|.
- **Lean type.** It elaborates as written over `CftAnyons.Results.Limits.OutputWords` (scratch file, proof left as `sorry`). I
  compared it with the statement hypothesis by hypothesis and found no difference. The real parts lose nothing, since Q and B
  are self-adjoint. As usual, ε and S are chosen for fixed universe levels of the three spaces.
- **Hypotheses.** They are consistent and not vacuous. Example: H = ℂ, X = e^{-a} with a ≥ 0, 𝒳 = E' = ℂ², Q = B = diag(a, g),
  W = 1, E the first inclusion, Λ = WE. None is missing. The two lower bounds concern exactly ker E* and (ran W)^⊥, and
  both subspaces are proved invariant. Invariance of ran W under B is assumed exactly, which is "the low band reduces the
  Hamiltonian" in the source.
- **Degenerate cases.** Zero spaces, E = 0, E or W onto (the lower bound is then empty, and g may be anything with ηg ≥ S),
  f = 0, and Λ(1 - E*E) ≠ 0 are all covered. S > 0 forces g > 0.
- **Source.** With g = cn², η = 1/n this has the hypotheses (6) of physical-time.md §4 at one stage, with ηg = cn → ∞. The
  padding 𝒳 beyond the code is new, and it replaces the last polar step. The conclusion compares with Λ(average)Λ* and does not
  claim the strong limit (4) or the heats. The notes say this for the heats.
- **Steps.** I re-derived all 14. In particular: v = z - Qy gives ‖BW - WQ‖ ≤ ε; the sign and the endpoints of
  D(s) = e^{i(t-s)B}We^{isQ}; the kernel of E* is Q-invariant; the difference in <1>13 is
  (WE-Λ)A(WE)* + ΛA(WE-Λ)*; the four vectors in the QED step add up to the difference, with ρ/4 each.
- **Numerics.** 3000 random instances with Gaussian f, F(y) = e^{iy - y²/2}, dimensions up to 9, H larger than the code and
  Λ not vanishing off it. The left side was at most 0.56 of 2 sup_{y≥S}|F| + ∫|f|min(2,ε|u|) + 2ε‖f‖₁.
