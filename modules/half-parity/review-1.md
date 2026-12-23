# Review 1 of half-parity
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, interface: the input `even-expectations.gap` is cited nowhere in the proof. It is there only so that the Lean file may import
   `EvenExpectations`, whose private lemmas are to be made public. Say so in the notes, so that nobody takes it for a missing step.
2. **nit**, interface: the types of both outputs start at `(hc : …)` and leave out the binders for `h F H c Ω j`. No completeness of `h`
   and no separability is needed; the Lean statement should not add them.

No blocker, no major, no minor.
## Checked
**Statement.** There is no upstream row, so I judged it on its own. *parity*: only single vectors with Rf in one summand are used, and
nothing is claimed for the order Rf ∈ h⊕0, Rg ∈ 0⊕h; that case follows by taking adjoints. The operator v is not unique (−v also works), and
the statement does not say it is. For h = 0 the clauses are trivial. For finite-dimensional h ≠ 0 there is no R, since h ⊕ h is too large.
*conjugation*: V and W may be any sets. Closedness and linearity are not needed, because `even-algebra-rules.mono` handles the real span.
If V and W are single vectors, both even algebras are the scalars and the claim is trivial.

**⟨1⟩2.** I compared the hypotheses of `exists_parity`, `graded-tensor-fock.tensor` (P self-adjoint, P² = 1, PΩ = Ω, anticommutation) and
`shale-stinespring.exists` (direction of R, form of the sum) with their use. They match.

**⟨1⟩3.** Signs rederived. (1⊗P)(P⊗c(b)) = P⊗Pc(b) = −(P⊗c(b))(1⊗P), and 1⊗P commutes with c(a)⊗1. P⊗P anticommutes with both parts
of c'(a,b). So YP commutes with every c(f), and Y = zP by irreducibility, with z ≠ 0 because Y² = 1 and F ≠ 0. Hence v₀ commutes with P and
preserves j(H), which is the space of the x with Px = x by `fock-representation-rules.parity`. The implementer U is not assumed to preserve
the vacuum or the parity, and the scalar z takes care of that.

**⟨1⟩4.** v₀j = jv, so v* = v and v² = 1. The sign σ passes to the compressions. The three values of σ are right.

**⟨1⟩5.** D* = c(g₀)c(f₀) = −D uses real orthogonality of f₀ and g₀. DD* = 1, and both w*w = 1 and ww* = 1 follow.

**⟨1⟩6.** c(p)c(f)c(p) = −c(f − 2Re⟨p,f⟩p) for a unit vector p. For f ∈ V the second conjugation needs Re⟨g₀,f'⟩ = 0, which holds for
f' = f − 2Re⟨f₀,f⟩f₀. For f ∈ W the first conjugation gives −c(f). Both cases end with +c(f').

**⟨1⟩7.** D*B_{f,g}D = B_{f',g'} by inserting DD* = 1. The step from w*B'w ∈ A(Z) to the commutation of wxw* with B' is right and uses
only ww* = 1.

**Numerics.** With 8 Majorana fields (F of dimension 16, H of dimension 8), random real vectors and 2-dimensional V, W: w is unitary,
w*B'_{f,g}w = B'_{f',g'} for both sets, and the parity of one summand has the stated signs, all to 1e−15.

**Lean.** The private lemmas `exists_half_parity` and `conj_mem` of `Results/Fermion/EvenExpectations.lean` prove these facts for the operators
v₀ and w (there w* = −w and w² = −1). I read them against the statement; they agree. For *parity* the passage from v₀ to v is still to be
written, as in ⟨1⟩4.
