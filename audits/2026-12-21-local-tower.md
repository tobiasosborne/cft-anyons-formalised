ACCEPT WITH CHANGES

## Findings

- **A1. Use the registered net and relation.** Import `CftAnyons.Defs.CircleNet` and delete the duplicate
  `ProperArc.CompactlyInside`. The draft order hom bundles isotony, while the interface quantifies over
  `CircleNet`. The exact Lean definition below matches the TOML. [Elaborated forms](../scratch/review-local-tower/LocalTowerForms.lean)

  ```lean
  def Represents (A : CircleNet 𝓗) : Prop :=
    ∀ ⦃I₀ I : ProperArc⦄, I₀.CompactlyInside I → ∀ a ∈ A.algebras I₀,
      ∃ (x : ∀ k, O.𝔄 k) (C : ℝ), (∀ᶠ k in atTop, x k ∈ L.arc k I) ∧ (∀ k, ‖x k‖ ≤ C) ∧
        (∀ ξ, Tendsto (fun k ↦ ‖O.π k (x k) (T.Λ k ξ) - T.Λ k (a ξ)‖) atTop (𝓝 0)) ∧
        ∀ ξ, Tendsto (fun k ↦ ‖O.π k (star (x k)) (T.Λ k ξ) - T.Λ k ((a†) ξ)‖) atTop (𝓝 0)
  ```

- **A2. Proposed database entry `scalar-observable-tower`.** Register `scalars` with dependencies
  `stage-tower` and `observable-tower` and the form below. Cite it, `circle-net` and `trivial-circle-net` from
  `scalar-local-tower`. Give both database docstrings and complete Lean forms. [Scalar definitions](../scratch/review-local-tower/LocalTowerForms.lean#L87)

  ```lean
  noncomputable def scalars (T : StageTower K 𝓗) : T.Observables where
    𝔄 _ := ℂ
    α _ := StarAlgHom.id ℂ ℂ
    injective_α _ := Function.injective_id
    π k := StarAlgHom.ofId ℂ (K k →L[ℂ] K k)
    π_α_comp_V k a := by ext; simp [Algebra.algebraMap_eq_smul_one]
  ```

- **B1. Bundle `eventualSupport` as `VonNeumannAlgebra G`**, following architecture decision 8 and
  `CircleNet.algebras`. Two applications of `StarSubalgebra.centralizer` give the same carrier as the draft,
  as checked in Lean. Insert carrier coercions in the two compression outputs that use set image/intersection.
  [Bundled form and carrier lemma](../scratch/review-local-tower/LocalTowerForms.lean#L53)
- **B2. Publish the basic rules in `Defs/`.** Export reflexivity, the successor and one-step rules, transitivity,
  injectivity, and the intertwining law for composite stage isometries. The scalar representation rule and the
  bicommutant carrier identity also need only definitions and Mathlib. Use a `Results/` rules file if a rule
  depends on a DAG module. Keep angular arithmetic in the lattice modules. Register the composite stage
  isometry if exported as a public definition. [Lean carry proofs](../scratch/review-local-tower/Carry.lean)
- **C1. Clarify the notes.** The field gives eventual angular locality. The support test excludes individual
  witnesses that later spread outside every fixed inner arc. Other witnesses and bicommutant membership
  remain possible. State the common-stage closure argument with carry compatibility and clarify the open-run test.

## Definition checks

**`observable-carry`.** `Nat.leRecOn` uses motive `𝔄 k →⋆ₐ[ℂ] 𝔄 l`. Proof irrelevance makes the inequality
witness immaterial. The base is the identity and successor is left composition by `α l`. Associativity gives
transitivity and composition preserves injectivity. Induct using `π_α_comp_V` for the composite-isometry law,
also for adjoints by applying it to `star a`. These rules and `σ_l(carry h a) = σ_k(a)` passed Lean.

**`local-observable-tower`.** Generate the unital star algebra by the runs with open `cellArc ≤ I`. Isotony
follows by inclusion of generators. Disjoint arcs give disjoint runs since each included cell has its interior in
the arc. A2 (1) gives pairwise commutation even at the seam, which extends to the two generated star algebras.
With no complete open cell the algebra is scalar. An arc equal to one open cell passes the test even if it omits
an endpoint of the half-open bin. For $I\Subset J$, cut inside the complementary interior of $J$ and lift to turns.
Choose $k_0$ so $240/n_{k_0}$ is strictly below both margins from the closure of $I$ to the ends of $J$. Round
each old run out to old groups at cost $\le 1/n_k$ per end, padding its operators by identities. W18 items 5 and 7 place it in the same child-pair
window, where the pair gates stay. The remaining layers add $\le16\cdot13/(2n_k)$ per end (L41 §4 review).
For every $k\ge k_0$ the sum of the allowances $120/n_i$ over $i\ge k$ is $240/n_k$. Every intermediate
window stays proper, and all later generating images lie in run algebras inside $J$. The carried map is a
unital star hom, so this gives the field for the generated algebra, including its scalars if no run qualifies.
Cyclic indices and the turn formula cover both a wrap at the slot origin and an arc through the chart point ∞.
The argument uses commutation of disjoint runs independently of the erratum concerning blockwise code projections.

**`local-representatives`.** L42 (2) quantifies over $I_0\Subset I$, then each $a\in A(I_0)$, with one family
and bound for every vector and both limits. Fill missing early stages with zero to get the all-stage bound.
The norm is the C⋆-norm across punctures. L40 (5) gives a spin matrix $b_k$ and its adjoint with the full-output
estimate and norm at most $\|a\|$. Use the run in the finite-spin interface, or reserve an intermediate arc
and fit its covering groups inside $I$ for large $k$. L41 §2 extends the spin matrix tensored with identity
on the mark registers by zero on the local code complement. Rotated postcomposition is contractive in every
puncture, also across the seam. This yields $x_k$ in the run algebra with bound $\|a\|$, and
$\pi_k(x_k) C_k=C_k b_k$ gives the same error in (2) by isometry of $C_k$, also for adjoints. The comparison
$\Lambda_k=C_k T_k$ has initial projection $P_k=T_k^*T_k$ and vanishes on its complement. §2 of L42 uses
separate heat, vacuum and rotation inputs. For §3 and L57 §2 use `hσ` to transfer both limits to represented
operators, or $j_k^*j_k=1$ for actual operators. Uniform bounds give convergence of fixed products by telescoping.

**`eventual-support-algebra`.** The generators contain scalars and are closed under adjoints and unital
star-polynomials in a single generator for arbitrary σ. For a compatible σ bring finitely many witnesses to a
common late stage and take their compactly contained hull in the chart of the outer arc. This gives sums and
products. With σ alternating identity and tensor swap in the two-site example below, the generating set
of either single-site window is the union of the two factors, so sums, products and locality can fail. The
bicommutant is isotone by monotonicity of compact containment and double reversal of inclusion. Universal and
existential inequality proofs agree on the cofinal tail `l ≥ k`, and the same inner arc serves the whole tail.
Early-only witnesses can break the upper inclusion: if a represented lift of $b\notin A(I)$ from a compact
subarc of $I'$ has compression outside $A(I)$, put the full stage algebra in arcs containing a point of $I$
at that one stage, and scalars elsewhere at that stage. This respects `Local` and leaves `Represents` intact.
Such a lift exists by (2), `hσ`, `hJ` and WOT closedness of $A(I)$, and now has an early witness inside $I$.

**`scalar-local-tower`.** Identity carries, scalar multiplication, top arc algebras and constant scalar
representatives give the fields and zero comparison errors. For a finite non-scalar example take constant
$H=K_k=\mathbb C^2\otimes\mathbb C^2$, $\mathfrak A_k=B(H)$ and all maps $V_k,\Lambda_k,\alpha_k,\pi_k$
identities. Mark two distinct points. Assign an arc the tensor factors at its points with identity on the others.
Isotony gives the carry field at every stage, disjoint supports commute, and single-point arcs have different
$M_2$ factors. For failure of `commute` alone take the full algebra on every arc, with noncommuting matrix
units in two disjoint arcs. For failure of `eventually_carry_mem` alone swap the labels of the two factors by
parity, with all maps fixed. For $I\Subset J$ around only the first point, a nonscalar in its even-stage factor
is outside the odd-stage factor at $l=k+1$ for every even $k$.

## Where locality enters

L42 ends at §3 in both revisions. F2 enters §3 through membership of local lifts in eventual inner windows
and commutation at a common late stage. `Local` gives both, with a threshold for each fixed pair, uniform in
its elements and all later sizes. Of the five interfaces only `eventual-support-algebra` uses these fields.
`observable-limit-irreducible` uses step intertwining, nesting, density and surjectivity as stated. `vacuum-gns`
uses carried agreement and ground convergence. `bare-rotation-limit` uses exact rotation comparison,
$q_ks_k\to u$, orbit continuity and represented agreement. None needs rotation covariance of stage arc algebras.

L57 §1 uses heat and summable vector errors, §2 uses L42 (2), and §3 uses bounded probes and a width shared
by all probes. §4 and `concrete-time-resolution` use the band comparison and a diverging gap divided by $n_k$.
§5 uses adjoint product limits and trace convergence. These estimates give no microscopic support control.
L41 does give the geometric shift of run labels via `cellArc` and the arc-operator rotation identity. Its §4 review
allows the refinement circuit to break rotation covariance. The five interfaces need no microscopic propagation law.

## L42 (5) on paper

1. Write $S(I)$ for the generators, $M(I)=S(I)''$, $P=JJ^*$ and $C(X)=J^*XJ$.
2. For disjoint arcs, move two generators to a common stage after both membership thresholds using `hσα` and transitivity.
3. `commute` gives commutation of their images there. Antitonicity and triple commutant give $M(I)\subset M(I')'$.
4. For $a\in A(I_0)$, $I_0\Subset I$, interpolate twice to get $I_0\Subset I_+\Subset J_0\Subset I$.
5. Represent with $x_k\in\mathcal A_k(I_+)$ eventually. Apply `eventually_carry_mem` for $I_+,J_0$ to get
   $X_k=\sigma_k(x_k)\in S(I)$ on a tail, with $\|X_k\|\le C_0$ by C⋆-contractivity.
6. By `hσ`, $\|X_kJ\xi-Ja\xi\|$ is bounded by the error in (2) plus
   $C_0\|J\xi-j_k\Lambda_k\xi\|+\|j_k\Lambda_k a\xi-Ja\xi\|$. The adjoint estimate follows the same way.
7. A WOT cluster point $X$ of the tail lies in $M(I)$, since commuting with each fixed operator is WOT closed.
8. The two vector limits imply $XJ=Ja$ and $X^*J=Ja^*$, so $X$ commutes with $P$ and $C(X)=a$.
9. $M(I)\cap\{P\}'=(S(I)'\cup\{P\})'$. The set inside the outer commutant is star-closed and contains $P$.
10. Apply `compression-closed.main` to that set. Inner continuity gives $A(I)\subset C(M(I)\cap\{P\}')$.
11. For $b\in A(I')$, choose the reducing lift $Y\in M(I')$ by step 10. For $X\in M(I)$,
    $C(X)b=J^*XYJ=J^*YXJ=bC(X)$ by steps 2–3 and reduction by $P$.
12. Haag duality at $I'=I.\mathrm{compl}$ and `compl_compl` give $C(M(I))\subset A(I)$, closing both inclusions.

The interfaces already state `hσα` for carry compatibility, `hσ` for agreement on $j_kK_k$, and `hJ` for
comparison convergence. Locality needs only `hσα`. No extra hypotheses on the input data are needed.
The extra ingredients are arc interpolation and complement (in Defs), C⋆-contractivity, elementary WOT
closedness of commutants, and declared inputs `wot-compact-ball` and `compression-closed` (both open).
The net's own locality field is redundant for this proof.

## Not checked

Full Lean proofs of (5), the lattice instance or the two general analysis lemmas. The examples and lattice
argument are on paper. I used the stated spin-code, bank, heat and polar inputs. No full build.
