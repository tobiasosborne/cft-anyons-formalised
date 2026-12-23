# Review 1 of product-correlations
Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

Read at c9b8e3b2. Both statements are true, not for a trivial reason, and the Lean types say what the prose says. All
findings concern the notes. Enter 1 and 2 before `db.py accept`.

## Findings

1. **minor**, notes, "The ultralocal net is not checked": the library has already decided it. The notes of the
   definition `ultralocal-net` say that the vacuum is not cyclic for the arc algebras. It is the product vector e(0),
   so all covariances of disjoint arcs vanish. The arc algebras are not scalar (`ultralocal-net-exists.noncommutative`),
   so by `covariance` no arc algebra has a cyclic vacuum. The same sentence stands in `correlation-length-bound` and
   `circuit-depth-bound`.
   *Repair*, in all three: "The ultralocal net fails the first: its vacuum is a product vector and not cyclic for any
   arc (notes of ultralocal-net). It is a completely rational vacuum net in the sense of the library, so the hypotheses
   on the net do not follow from those of L94."
2. **minor**, notes, what is not claimed: a reader takes "correlations in a vacuum" for conformal correlations. The
   hypotheses do not ask for that. On ℂ² with Ω = (1,1)/√2 let A(I) be the diagonal matrices for every arc I. This is
   a net on the circle, Ω is cyclic for every arc, A(J) is not scalar, and diag(1,-1) has covariance 1 with itself at
   every distance. That is the long-range order of a cat state.
   *Repair*: add "Only the existence of one correlated pair is claimed, nothing on its size or its decay with the
   distance. Covariance, irreducibility and uniqueness of the vacuum are not hypotheses, so long-range order is
   included."
3. **nit**, the output name `covariance`: in this library it means covariance under a group (`even-algebra-rules.covariance`,
   `circle-net-rotations`). `correlated` would be clearer, and it is cheap to change now.
4. **nit**, notes: "The unit vector Ω and duality are not used" should read "That Ω has norm one, and duality, are not used".
5. **nit**, the Lean file imports `Defs.CompletelyRationalNet`, which the interface does not name. `Defs.CircleNet` is
   enough there.

## Checked

- **covariance.** I derived it before reading the proof. ⟨aΩ, bΩ⟩ = ⟨Ω, a*bΩ⟩ needs a* ∈ A(I), which a von Neumann algebra
  gives. Then bΩ = βΩ by density, b aΩ = a bΩ = βaΩ by locality, and b = β by density and continuity. The norm of Ω is not
  used, and neither are cyclicity for J or a distance between the arcs.
- **Small cases.** On the trivial net on ℂ the second hypothesis fails, and the conclusion is false there. For a product
  vacuum with non-scalar algebras the first fails. For the net of finding 2 both hold, and the covariance is not zero.
- **fermion.** `majorana-one-particle.standard`, `even-algebra-rules.cyclic` and `majorana-even-net.noncommutative` are
  verified, and their types in the interface are the types of those modules (compared by script, without a run of Lean). Their hypotheses are
  met: an arc is open and not empty, its complement has interior points, the complex span of a standard subspace is
  dense, and jω = Ω is a hypothesis. Two elements that do not commute cannot both be scalar. Such a net exists
  (`majorana-even-net.net`), so the output is not empty.
- **Interface against Lean.** The types of both outputs are the Lean statements word for word (script; I ran no Lean), and the statements are
  those of `lamport.tex`. The inner product is linear in the second argument, as in the prose.
