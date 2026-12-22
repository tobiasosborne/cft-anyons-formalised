# Review 1 of sector-spins-exist

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **nit**, interface notes for steps <1>11–<1>12. Call $a_{s,k}=-\log r_{s,k}$ an upper bound on the retained energies. The threshold lies off the spectrum, and an empty band has no largest energy.

## Checked

The shared alphabet and circuit implement the simultaneous truncation used in L68 §1. The band threshold, finite rank, nesting, exhaustion, commutation and generator outputs apply to each sector heat. Only the vacuum uses the fixed-vector output, and its retained unit vector rules out an empty common alphabet. As a degenerate case, take a scalar sector with $X_s=1/2$, $U_s(t)=e^{\pi it}$ and $h_s=1/2$. At a threshold $3/4$ its band is zero, the polar code is zero and the spin energy is entirely the penalty. The phased source unitary in the polar step is the identity in this example. In general it is $e^{-2\pi i h_s/n_k}U_s(1/n_k)$, which commutes with the band. The chart preserves the phase and the shift. The maximum over the vacuum-inclusive list provides the cutoff even for an empty sector list, and recursive enlargement lets the same circuit approximation serve all the bands.

The error estimate uses the isometric chart, the nested bands and the contraction bound on the original circuit. The padded energies have the stated heat and real-time restrictions, including zero bands. The nonnegative sum in the common penalty bounds each band generator, and $d_k\ge1$ makes the squared base dominate $n_k^2$. The complementary heat output permits arbitrary nonnegative sums of this form for $n_k\to\infty$. The lift convergence output applies on each source space with the same compressed lifts.

M9 agrees with the proof statement. Natural-number indices in the chart equation cover the bins of both rings, whose sizes agree. The exterior comparison agrees with the draft predicate, including strict arc length in turns, eventual support compactly inside the complementary arc, matrix elements in vacuum-to-sector order, and density of the complex span of the ranges of local intertwiners. In <1>17 compression preserves the same support witnesses and contraction bound. Strong convergence on each fixed vacuum and sector vector then preserves the original weak matrix-element limit, so the same intertwiners give density after truncation.
