# Review of majorana-diffeo-covariance
Module: majorana-diffeo-covariance. Commit of the reviewed text: d742ce1c (text of 05191186, worktree diffeo).
Reviewer: Claude Opus 5.6 (high). Date: 2026-12-23.
Verdict: ACCEPT

## Findings
None.

## Checked
- Statement. The Lean type says the words. The hypothesis on U is, word for word, the last conjunct of `majorana-even-net.net`, so it is satisfiable. It is not vacuous: for every m the last clause of `majorana-implementers.exists` and `mobius-diffeo.mem` give r and W that fulfil its premises.
- Direction. g is chosen with gp = mp, `majorana-implementers` gives r from the space of S to that of mS with jU'(g) = zWj, and the hypothesis is used for the same m. No inverse enters. This agrees with U(m)A(I)U(m)^-1 = A(mI).
- <1>3. U'(g) = zU(m) follows, with the phase on the side that clause (iv) of `diffeomorphism-covariant-net` asks for.
- <1>2. Clause (iii) of the definition is for every g and every proper arc fixed pointwise. `fixed-arc-implementers.commutant` gives it for A, with the local implementers of the net on the circle of A.
- One family U' serves all four clauses, as the definition requires.
- The types of the three module inputs equal the types of the outputs. Every cited entry is declared, and nothing declared is unused.
