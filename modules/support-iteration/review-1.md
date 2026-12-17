# Review 1 of support-iteration

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol.
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, interface inputs: `frobenius_right` is declared but no step uses it. Only `frobenius_left` is cited, in ⟨1⟩5 ⟨2⟩2. Drop the input.
2. **nit**, interface notes: the source defines a generating site by `Supp Y^{⊗b} = Irr`, while the database defines `Generates` by fusion subsets. Say that `generates_iff` is the bridge. The module generating-site-reduction relies on this reading.
3. **nit**, interface notes: "the source's weighted sum" names the argument, not $d$. Write "the dual-closure step is the source's weighted sum and uses a Frobenius–Perron dimension $d$, which is a hypothesis here".

## Checked

- **Statement against K10 item 1 (generator.md §2 at 277bbb3) and its review.** The recurrence and the inclusion are `step`. "Strictly increasing until it is constant" is `step` with `stable`. The bound $b\le r-1$ for $r\ge2$ and $b=1$ for $r=1$ is `bound`, and the criterion by proper fusion subcategories is `closure` with `generates_iff`. A nonnegative $Y$ with $\coef{Y}{\funit}\ge1$ is more general than $F(Z)$ with a vacancy. The source uses nothing else about $Y$. The hypothesis $d$ replaces the category's dimension, and the notes say so.
- **Degenerate cases.** For $r=1$, $\Sigma_0$ is already full, and index 1 follows by the inclusion. For $Y=m\,\bas{\funit}$ all supports are $\{\funit\}$, and this set generates only for $r=1$. The index $n=0$ is included everywhere and causes no exception.
- **⟨1⟩1 to ⟨1⟩4.** Re-derived. ⟨1⟩2 uses $Y^{n+1}=Y^nY$ with $Y$ on the right, which matches the order of $\fus{a}{c}{w}$. In ⟨1⟩4 the first full index satisfies $b\ge1$ for $r\ge2$, the $b$ inclusions before it are strict, and so $b\le r-1$.
- **⟨1⟩5.** Re-derived. $\bas{\dual{s}}\bas{b}=\sum_a\fus{\dual{s}}{b}{a}\bas{a}$, and `frobenius_left` at $(s,a,b)$ gives $\fus{\dual{s}}{b}{a}=\fus{s}{a}{b}$. Restricting the first sum to $b\in S$ uses only product closure, so nothing is circular. Both weighted left sides are $d_s\sum_{a\in S}d_a^2$. The term $a=\dual{s}$, $b=\funit$ is axiom (ii) in the order $\bas{s}\bas{\dual{s}}$.
- **⟨1⟩6.** Re-derived. Duals are used only through ⟨1⟩5, and the maximum exists since $\Irr$ is finite and contains $\funit$.
- **No commutativity.** Products are always taken in the stated order. $Y^pY^q=Y^{p+q}$ holds in every ring, and only the values of $d$ are commuted, in $\RR$.
- **Numerics.** 300 random $Y$ for each of eight rings, with associativity and the axioms checked first: $\ZZ S_3$, $\ZZ S_3\otimes$Fib and $\ZZ S_3\otimes$Ising (noncommutative), $\ZZ C_6$, Fib, Ising, $SU(2)_4$ and $SU(2)_6$. All five outputs and the vanishing sum of ⟨2⟩2 hold. The bound $r-1$ is attained by $\ZZ C_6$, Fib, Ising, $SU(2)_4$ and $SU(2)_6$.
- **Lean types.** All five elaborate against `CftAnyons.Defs.FusionRing`, with classical decidability for the filter in `closure`. The set-builder in `step` elaborates as a `Finset`. Each type says its statement. "Closed under duals" is part of `IsFusionSubset`, and "lies in no proper fusion subset" is the definition of `Generates`.
