# Review 1 of induced-site
Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.6 (xhigh). Date 2026-12-22.
Verdict: ACCEPT

## Findings

1. **nit**, <1>1, <2>2. Cite the declared \tref{mathlib-complex-algebraically-closed} for polynomial splitting in place of referring to an internal step of the preceding module.

## Checked

- **Vacancy in both ranks.** The factorization of $v^\dagger$ through $\eta$ gives a nonzero central map $g:D\to1$, since $v^\dagger v=1$. For the standalone output any nonzero $f:X\to1$ suffices. Both half-braidings are unitary, so $g^\dagger$ is a central morphism. The positive scalar $gg^\dagger=c1$ from simplicity and positivity normalizes $g^\dagger$ to an isometry, giving the central vacancy.
- **Two copies when $n=1$.** The hypothesis supplies $w_0,w_1$ in $X$, and the isometry $\eta$ preserves their orthonormality. This includes L48 §1's trivial-category choice $X=1\oplus1$. In the rank-one example $X=1$, both $S_o$ and its dual are isomorphic to the unit, so $Y$ and each of its powers are isomorphic to the simple unit. A single unit in $X$ would give insufficient multiplicity in that example.
- **Two copies when $n\ge2$.** Insert $v$ into the coevaluation for each of two distinct simple labels. The insertion is isometric, each coevaluation is nonzero by its triangle, and normalization gives an isometry in each summand. Distinct $u_i$ are orthogonal. The unitary right unitor transports either pair to $Y^{\otimes1}$, which is the power used by UnitSite. These copies are in the underlying category, as required by the definition. L48 §1 counts central units in $D^2$ for the central multiplicity growth argument.
