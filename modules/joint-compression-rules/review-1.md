# Review 1 of joint-compression-rules

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

## Findings

None.

## Checked

- Both statements agree with the Lean types in the interface and in `modules/sector-interval-algebras/Statements.lean`. In particular, `contains` only uses the eventual carrying property for supports, while `intertwines` also requires compatibility of the represented operators under carry. The first output gives the reducing lift needed for the lower inclusion of L68 §3 and follows the inner-arc part of the verified vacuum proof.
- In ⟨1⟩1–⟨1⟩2, the tail filter on the naturals is proper and the norm bound puts every operator in the weakly compact ball on the complete Hilbert space $G$. The two intermediate arcs let one first choose representatives and then apply eventual angular locality to carry each sufficiently late representative into a single arc compactly inside $I$. Each commutant test uses a fixed operator and two weak matrix coefficients. The coefficient of the adjoint follows by conjugating the coefficient with the vectors reversed. The two assumed strong limits on $JK$ therefore give both lift equations for the same $Z$.
- In ⟨1⟩3–⟨1⟩5, adjoint closure of $S(I)$ follows from the star maps and local star subalgebras, so its commutant is adjoint closed. The set used in `compression-closed.main` contains the self-adjoint range projection $P$ and has the required commutant. The two lift equations are equivalent to reducing $JK$ with the specified compression because $J^*J=1$. The algebra $N$ is star closed by compression and norm closed as a commutant. The map on $A(I)$ is contractive and linear, so $N_0$ is relatively norm closed in $A(I)$ and hence closed in $B(H)$, since $A(I)$ itself is norm closed. Isotony and compatibility apply to both $a$ and $a^*$.
- In ⟨1⟩6–⟨1⟩7, inner continuity puts the target in $N_0''$. The self-adjoint Kaplansky output applies to the norm-closed unital star algebra $N_0$ and gives a self-adjoint contraction satisfying a common finite list of source tests. Normality applies on the unit ball of $A(I)$, which contains both the target and the approximant. Taking the union of the finite source tests for the finitely many target vectors gives the simultaneous estimate. The commutant defining $N$ is pointwise closed because multiplication on either side by a fixed bounded operator preserves pointwise convergence. Scaling and taking the two self-adjoint parts gives the result for general $a$.
- In ⟨1⟩8, fixing a generator fixes the stage, the element, and its support witness $I_1$. The carry identity represents that same operator at every later stage. The support and commutation tails can then be intersected, giving commutation with the one ultrafilter limit chosen in ⟨1⟩1. Only then does bicommutant membership give commutation with every $Z\in M(I)$. Each ordinary coefficient limit is preserved along the ultrafilter.
