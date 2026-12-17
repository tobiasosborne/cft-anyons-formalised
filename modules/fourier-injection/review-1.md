# Review 1 of fourier-injection

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, interface type of `ground_energy_limit`. `α` is bound before `∃ C`, so read literally $C$ may depend on $\alpha$, and only a comment says otherwise. Write `(p : ℕ) : ∃ C, ∀ α : ℝ, ∀ n ≥ max 1 p, |E₀ n α - E∞ α| ≤ C / n²`, or give $C=\pi^4p^5/12$ as step <1>15 does. The letter `A` also stands for both the label sets and the set of twists. Use `T` for the latter.
2. **minor**, interface type of `energy`. Two clauses of the statement are missing: the eigen-equation for $\mathsf e^n_{-q}$, and the action of $V$ on wedges with labels in $W_N$. Add both, and the hypothesis $1\le N$ for the norm bound.
3. **minor**, statement of `ground_energy_limit` (interface and Lamport). "Finite set $T$ of twists" reads as $T\subset(0,1]$ under `boundary-twist`, while the type and the proof allow any reals. Write "finite set $T\subset\mathbb R$".
4. **minor**, interface statements of `energy` and `ground`. $H_n$ and $V$ are defined only in the notes. Define them in each output that uses them, as the Lamport statement does.
5. **nit**, interface inputs. `plane-waves.quasi_periodic`, `fock-functor.isometry`, `fock-minors.comp`, `fock-dgamma.intertwine` and the definition `twisted-shift` are declared but not cited. Drop those that the Lean proof does not need.
6. **nit**, step <1>12. The converse is shorter if $\rho$ is read off $W_p$. For $\alpha\in\mathbb Z$ and $p=2k$, $W_p=\{-k+1,\dots,k\}$ and $\rho=k$. For $\alpha\in\frac12+\mathbb Z$ and $p=2k+1$, $\rho=k+\frac12$. Step <1>10 then gives the two minimisers without the second pairing argument.
7. **nit**, notation. The span is $\mathcal L_Q$ in the interface and $L_Q$ in the Lamport statement, where $L$ is also a ring size.

## Checked

- *Any real $\alpha$.* $W_n$ is $n$ consecutive labels with top label $\alpha+\lfloor n/2-\alpha\rfloor$. Nothing uses $\alpha\in(0,1]$. The sign convention $j=-q$, $\gamma=e^{2\pi i\alpha}$ matches `plane-waves.laplacian_eigen`.
- *Energy.* I rederived $0\le x^2-\sin^2x\le x^4/3$, the constant $4\pi^4/3$, and the common interval for sizes $N\le M$. The norm bound follows because the difference is diagonal between two orthonormal wedge families. Wedges with repeated labels, $p=0$, $p>N$ and an empty $L_Q$ are covered.
- *Minimisers (<1>10).* Labels outside $W_p$ have radius at least $p/2\ge\rho$ and labels inside at most $\rho$, so the exchange sum is nonnegative and vanishes exactly on the stated sets. I checked both directions. It applies to $f(t)=t$, to $t^2$, and to $\varepsilon_n$ on radii up to and including $n/2$.
- *Ties.* At $p=n$ a tie at $n/2$ has one member in $W_n$, so the ground space is a line. For $p<n$, $\rho\le p/2<n/2$, so both members lie in $W_n$. The dimension count for both parities, $p=0$ and $p=1$ is right.
- *Onto and into.* For $p<N$ the index sets at $N$ and $M$ coincide, so $V$ is onto. At $p=N$ the image is the wedge over $W_p$, which is a minimiser at $M$. It misses a dimension exactly when $M>N$ and the tie occurs, so "into" is the right claim.
- *Limit.* $0\le E_\infty-E_0\le\frac{4\pi^4}{3n^2}\,p\,(p/2)^4=\pi^4p^5/(12n^2)$, uniformly in $\alpha$. The argument for $T$ needs only finiteness. It covers $T=\emptyset$, equal limiting energies and $p=0$.
- *Numerics* (a diagnostic, not a proof). For ten values of $\alpha$, including $0,-3,\frac72,-\frac52,-\frac97$, for $p\le5$ and $\max(1,p)\le n\le9$, I enumerated all $p$-subsets of $W_n$. The minimisers of $\sum|q|$ and $\sum\varepsilon_n$ agreed, and the dimensions, the onto/into claims at all $N\le M\le9$ and the bound with $C_p$ held in all 440 cases. The eigen-equation was checked on matrices for $n\le5$.
- *Source.* Agrees with W11 item 5 and Step 6 at `277bbb3`, with corrections 4 and 5 of its review. The finite set $T$ includes the source's minimisation over bend eigenvalues at fixed $p$.
