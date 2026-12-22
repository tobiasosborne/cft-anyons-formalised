# Review 1 of odd-part-rules

Reviewer: GPT-6.2 Sol (high). Prover: unspecified in the module interface. 2026-12-22.
Verdict: ACCEPT

## Findings

None.

## Checked

- The three prose statements agree with the types. In `commutant`, $P^2$ commutes with every field and fixes the nonzero vacuum, so it is the identity by irreducibility. With a unit vector $e$, $Z=c(e)Sc(e)$ exchanges the two relations $c(f)S=Zc(f)$ and $c(f)Z=Sc(f)$. Thus $S+Z$ and $P(S-Z)$ commute with the fields, giving the asserted two coefficients. When $h=0$, every field is zero and the same irreducibility input makes $S$ scalar.
- In `charge`, the unit field is its own inverse and exchanges the two ranges. Both the isometry and surjectivity of the induced $V$ follow, and the zero one-particle space has no unit vector to which this output applies.
- In `transport`, the hypotheses on $V$ give $c(g)jVx=\|g\|^2j_1x=j_1x$ on every vector, including $x=0$. This gives $j_1V^{-1}=c(g)j$ for the stated arbitrary isometry $j_1$. Each of the two field factors anticommutes with $c(g)$, so their product commutes. For (b), $V'V^{-1}=j^*c(g')c(g)j$ belongs to the even algebra of $\{g,g'\}$, which commutes with the even algebra of $W$ by real orthogonality. Multiplying the resulting commutation identity in the stated order gives equality of the conjugations.
