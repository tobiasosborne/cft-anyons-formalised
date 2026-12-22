# Review 1 of graded-tensor-fock

Reviewer GPT-6.2 Sol (high). Prover Claude Opus 5.6 (high). 2026-12-22.

Verdict: ACCEPT

## Findings

1. **Nit**, interface statement. Use `\HTensor{F}{F_2}` for the representation space, as in the Lamport statement and the Lean type. Resolved in the accepted revision.

## Checked

- `WithLp 2 (h × h₂)` gives the real-linear domain with the stated squared norm. On the completed tensor product, factorwise multiplication gives the mixed term \((c(f)P+Pc(f))\otimes c_2(g)=0\), and the two squares give \((\|f\|^2+\|g\|^2)1\). Adjoint preservation of operator tensors gives self-adjointness, and \(P\Omega=\Omega\) reduces the annihilation condition to the two input conditions. The elementary tensor norm gives a unit vacuum.
- For cyclicity, let \(K\) be the closed cyclic subspace of the new vacuum. First-leg fields act as \(c(f)\otimes 1\), so \(x\otimes\Omega_2\in K\) for every \(x\in F\) by first-leg cyclicity. For the closed subspace \(D=\{y: x\otimes y\in K\ \forall x\in F\}\), the identity \(x\otimes c_2(g)y=(P\otimes c_2(g))(Px\otimes y)\) gives invariance under every second-leg field. Thus \(D\) contains the second cyclic orbit and equals \(F_2\). The elementary tensors in \(K\) have dense span.
- Either one-particle space can be zero. For a zero leg its vacuum spans its representation space by cyclicity. If it is the first leg then \(P=1\) there. The same proof covers these cases and does not require either one-particle space to be complete.
