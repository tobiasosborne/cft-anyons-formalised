# Review of spinor-diffeos
Module: spinor-diffeos. Commit of the reviewed text: d742ce1c (worktree diffeo).
Reviewer: Claude Opus 5.6 (high). Date: 2026-12-23.
Review of the additions of 2026-12-23 only: clause (f) and step 1.20.
Verdict: ACCEPT

## Findings
None.

## Checked
- Old parts. The diff against main leaves (a) to (e) and steps 1.1 to 1.19 as they were. In the Lean type only the parentheses around clause (e) are new, needed for the added conjunct. The final step names 1.20. The new inputs (Möbius group, action, Cayley coordinate, `mobius-diffeo.cayley`) are declared, and no cycle arises.
- Statement of (f). It holds for the family R of the same existential, for every g and m with gp = mp. It does not depend on the chosen lift, because another lift changes R_g by a sign only.
- <2>2. Re-derived from ωD = αz + β, with the constant |α|^2 - |β|^2 = 1.
- <2>3. q^2 = φ' z ω D^2 / z^2 = 1 with exp(2πi(t+φ)) = zω. q need not have period one for the argument, continuity on the line suffices, so ε is one constant.
- <2>4, <2>5. The half-integer frequencies of I_nl in 1.11 split as exp(πi(t+φ)) z^n ω^l, so the integrand is ε z^{n+1}(αz+β)^l D^{-l-1}. It has only frequencies ≥ 1, also for n = l = 0, and all integrals vanish.
- <2>6. 1.11 is stated for A = T_ψ^{-1}, which is R_g for ψ = φ_g. D_A(ix) = -i D_A x is right, so the zeros form a complex subspace, and D_A = 0 gives R_g(ix) = iR_g x.
