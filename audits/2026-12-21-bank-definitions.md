ACCEPT WITH CHANGES

## Findings

- **A · Rotation pairing** (`scratch/bank/Defs.lean:166–173`, `bank-transport-cut`). Both rotations accept arbitrary `ExactPairing Y Y'`.
  In finite-dimensional Hilbert spaces take the site and puncture to be the tensor unit with standard bank pairing. Double
  the rotation evaluation and halve its coevaluation. The zigzags hold. `bend` uses the evaluation and its dagger, so
  $L=4\,\mathrm{id}$ on positive rings. For `dc` at $p=1$, the coarse exponent is zero and $\Psi^{(1)}=4\,\Psi^{(0)}$.
  W18 items 1 and 3 fail for these draft inputs. Use `D'.obj.1` and the bank's standard `ExactPairing` for both rotations.
- **A · Cut domain** (`Defs.lean:168–173`, `bank-transport-cut`). `List.rotate` reduces modulo the length and `take` saturates.
  At $p=M+1$ for a word starting with `c`, the fine power has gone around the ring while the count has missed one retained
  cell. Use $p\le M$ for the single traversal, including the full-turn endpoint used in W18. For a lifted cut allowing further
  turns, use $(p/M)N+\#c(\operatorname{take}(p\bmod M,w))$ for $M>0$. Keep the lifted fine exponent for monodromy.
- **A · Dependency direction** (`Defs.lean:6,77,105,197`, `lean/ARCHITECTURE.md`). Completing this draft literally in `Defs/`
  would import `SphericalTrace` for naturality of adjoints and `RingLocality` for the arc adjoint. The architecture requires
  downward imports. One route is to impose the block and naturality equations on both $T$ and $T^*$ at the definition layer,
  and define the arc subalgebra by star generation from the prescribed block families. Prove the simpler characterisations in
  registered rules files with the verified inputs. Another route is to move the needed basic lemmas below `Results/`, keeping
  the registered outputs as wrappers. Put the nested-power standardness lemma in the rules or results layer.
- **B · Uniform diagonal API** (`Defs.lean:59–94,98–105`). Bundle `block` as `lp.evalCLM ∘L T ∘L lp.singleContinuousLinearMap`,
  using `Fact (1 ≤ 2)`. Supply a bounded-family constructor, coordinate formula, extensionality, supremum norm, and
  unitary/adjoint rules. Expose the arc map from all of `End(Y^m)` and its closed range for the `ArcAlg` C*-algebra notation.
- **B · Pairing instance interface** (`Defs.lean:25–29,44–49,124,206–215`). The projections synthesize on a visibly named
  puncture. A target mentioning only underlying objects can lose the puncture, and two solutions may share the same target
  class type. Keep the projections explicit in mixed-pairing lemmas. Prefer an explicit standardness proof for the specified
  `ExactPairing.tensor` in `Puncture.tensor`, or a wrapper that derives it from standardness of both inputs. Callers can then
  pin down which pairing the proof refers to. `@[instance_reducible]` only changes transparency of `tensorPowPairing`.
- **B · Downstream statement and orientation** (`Defs.lean:202–218`, `briefs/l94-lattice.md` §4.1). Export the unique embedding
  with a block equation and state neutral surjectivity as a theorem. The `: Prop :=` example at line 218 only defines the
  proposition. In the proposed surjectivity proof use both $φ$ and $φ^*$ to control the unit subspaces, as below. Keep
  `hN1` or give a nonzero-site/detail hypothesis. Also, §4.1 needs no finite-dimensionality conclusion about the full family algebra.
- **C · Registry and docs** (`Defs.lean:36,43,58,123,134,165,183`). Use `unit-puncture`, `puncture-tensor`, `puncture-block`,
  `dual-power-pairing`, `gathering-map-raw`, `bank-transport-cut`, and `detail-insertion-raw`, respectively. Update the
  `bank-transport-symbol` Lean form when its arguments change. In `arc-subalgebra` make the conversion from one-based W18 $j$
  to zero-based Lean $j-1$ explicit. No exact registered name or macro collision found in the files searched.

## Checks

1. **Punctures.** `RingSpace z a' Y M` is a synonym for the Hom carrier. Its norm and inner product require a specific
   `ExactPairing z.1 a'`. Bundling it lets the dependent sum specify each norm without making an arbitrary global choice.
   Standardness gives the common trace. I Lean-checked `trace X X₁ h = trace X X₂ h` with two explicitly supplied
   standard pairings (even when $X_1=X_2$), by `@trace_comp_comm` with $f=1_X$, $g=h$. Apply `unitScalar` and
   `ringSpace_inner` to get an isometry on the identity of the Hom carrier. The library gives all ingredients. The useful
   missing named API is that comparison for two explicit pairings, plus its ring-inner-product corollary. Naturality at
   $1_z$ already forces equality of the underlying linear blocks, and the comparison says they have the same Hilbert norm.
   `standard-duals-exist.exists` ensures every unitary centre object occurs. The unit pairing has trace one on $1_1$.

2. **Natural families.** Let $P_\varphi f=fF(\varphi)$. Cyclicity gives
   $\langle P_\varphi f,g\rangle_p=\mathrm{Tr}_p(F(\varphi)^*f^*g)=\langle f,P_{\varphi^*}g\rangle_q$.
   This is the cross-puncture adjoint lemma still to package. `daggerHom`/`dagger_hom_f` provide the centre dagger. Taking
   adjoints of the equation for $\varphi^*$ gives the equation for $\varphi$. `lp.inner_single_left/right` exchange inclusion
   and evaluation. Thus taking star swaps and takes adjoints of blocks. `lp.ext_continuousLinearMap` determines an operator
   from its action on singles, so diagonal products multiply fibrewise. Addition and scalars are pointwise. Closedness is an
   intersection of equalizers of continuous tests at fixed $p,q,f$. A uniformly bounded family acts coordinatewise by
   `Memℓp.mono` with majorant $i\mapsto C\|x_i\|$, and summing squares proves the norm bound. Single vectors prove the
   reverse bound. `Puncture C` and `PunctureSum C Y n` both elaborate in `Type (max u v)`. `lp` needs no countability or
   smallness hypothesis. `open scoped Classical` supplies the needed `DecidableEq` for `single`. Lean accepted the draft's
   `CStarAlgebra` synthesis via `StarSubalgebra.cstarAlgebra` with its placeholder closedness instance. This fits
   `StageTower.Observables.𝔄`. In a finite semisimple dagger centre, cyclicity makes orthonormal simple resolution into an
   isometric splitting of each fibre. Schur and matrix coefficients give restriction/extension with the maximum of the active
   simple-block norms, exactly W18 §1. With infinitely many active simples a bounded product would be required.

3. **Neutral projection and arcs.** A diagonal block preserves multiplication, scalar maps and star by the preceding rules.
   Surjectivity is item 6 below. At $j=0$ the arc action is postcomposition with the regrouped $B\otimes 1$. For any
   underlying puncture object, an orthogonal simple decomposition in $\mathcal C$ splits its Hom space isometrically by
   cyclicity. Postcomposition acts on each piece by the same map for that simple type. The maximum over the finitely many
   base simple representatives bounds its norm for every puncture. `traceForm_ringRotation` gives the same bound at $j$.
   Naturality follows from interchange and the half-braiding equation for a morphism between different sources, slid through
   `bend_apply`. The existing rotation-source theorem only states the endomorphism case. This gives a finite-dimensional
   image and closedness. `traceForm_arcOp`, `arcOp_comp/add/smul/id` give the algebra laws. `arcOp_eq_of_intCast_eq` handles
   negative starts and seams, so pair the algebra with `cellArc M m (j : ZMod M)` for $0<m<M$. At $m=0$ the image is
   scalars by simplicity of the unit and the unitor. At $n=0$ it is the rotated full-ring postcomposition image. For example,
   in $\mathrm{Vec}_{\mathbb Z/2}$ at $Y=1$, the two distinct character lifts of $1$ admit independent natural blocks but a
   common postcomposition scalar. `ProperArc` excludes both endpoints. At $M=0$ both descriptions give scalars.

4. **Gather, bend, transport and insertion.** Checked W10 (3)–(5) and W18 §1 in strict notation. `true` is retained. The head
   `c` branch uses $1_Y\otimes\beta_u$. The head `d` branch uses $e^D_{Y^{N_u}}$ with the detail on its left.
   W10's tail recursion uses $e^{D^{K_u}}_Y$ on the `c` branch. The slide formula reconciles the recursions using
   multiplicativity in both variables. Internal `eqToHom`s reconcile counts after associating, and the outer ones change
   $M$ to `length` on input and counts to $N,K$ on output. `dualPow` reverses the nesting and `tensorPowPairing` uses the
   corresponding cups and caps. The standardness induction Lean-checks using `isStandard_tensorUnit` and an explicit
   `isStandard_tensor` at each successor. `detailBend` is the inverse of A1's right uncapping $\gamma$, with $\eta_E^*$
   on the right. `trace_tensor_dual` gives the isometry of $\gamma$ for the specified nested swap and zigzags give its inverse.
   Suppressing unitors, `cd` gives $(\beta,v,\Psi)=(1,1\otimes i,b_Y)$ and `dc` gives $(e^D_Y,i\otimes1,b_Ye^D_Y)$,
   with postcomposition by the displayed gathering map understood. At $p=1$ the first gives $U_1^{zD'}b_Ye^D_Y L^z_2$,
   the second $b_Y L^z_2$. The word rotates left to its other order and the prefix counts are one and zero. These fix both
   signs in $U^{k(p)}\Psi^{w^{(p)}}U^{-p}$. `insertAux` inserts the unit on the left before applying $i$ and retains order.

5. **Central solution and site.** Lemma 0 constructs the unitary dual lift. `IsCentralPairing` records the resulting central
   $\bar R_D$ and $R_D^*$. Faithfulness transfers the zigzags and the centre dagger supplies the other two maps. Tensor these
   witnesses for $E$ and use the original central pairing to bend across the cut.
   `dagger_transpose` already gives the identity cited as missing in lattice brief doubt 9. `UnitSite.unitaryObj` wraps its
   `obj` and proof in the full subcategory. Vacancy enters item 4 and its use in 7 through `site.vacancy.f` and the centre
   morphism witness. The definition of insertion and the reference embedding each work independently of the vacancy.

6. **Embedding and surjectivity.** The equation at lines 213–215 determines the embedding. Conjugate each coarse block at
   $z\otimes\bar E$ by the reference transport, which is an onto isometry by unitary gathering and the bend calculation.
   Interchange proves its naturality. The diagonal norm bound gives a single bounded operator, and block extensionality
   gives uniqueness. For a nonzero block at $w$, use a puncture on $z=w\otimes E$ and the centre map
   $j=1_w\otimes\bar R_E:w\to z\otimes\bar E$. Positivity of $\bar R_E^*\bar R_E=\dim(E)1$ gives a left inverse
   after scaling the dagger when $E\ne0$. Precomposition by $j$ is onto, so naturality detects the nonzero block.
   If $K>0$, $N\ge1$ and the coarse algebra is nonzero, then $Y\ne0$ and $\dim(E)=\dim(Y)^K>0$ by the nested trace.
   For $K=0$ use the unit, and for a zero coarse algebra injectivity is automatic. Dropping `hN1` admits $Y=0,N=0,M>0$
   in finite-dimensional Hilbert spaces, where a nonzero coarse algebra maps to zero.
   For surjectivity take an orthonormal basis $v_i:1\to z$ of the centre Hom, a finite-dimensional subspace of the base Hom.
   Write $A_z f=(fFv_i)_i$. Cyclicity gives $A_z^*(g_i)=\sum_i g_i(Fv_i)^*$ and $A_z A_z^*=1$. For a prescribed $x$ use
   $T_z=A_z^*(\bigoplus_i x)A_z$. Its norm is at most $\|x\|$. For $\varphi:z\to z'$, $F\varphi$ carries the unit-copy
   space into the unit-copy space, and $F(\varphi^*)$ does so in reverse. The matrix of $\varphi$ between these bases thus
   acts only on copy indices in the intertwining equation and commutes with the repeated $x$. At the unit $A_1$ may use
   the single basis vector $1_1$, giving $T_1=x$. This also gives the norm-preserving lift used in L42 §1.

7. **Hygiene and uses.** For L41 §3, the vacancy identity followed by circuit conjugation gives the `π_α_comp_V` equation.
   For L42 §2 a fixed-size arc bound is insufficient for the heat sequence. The needed input is a common lower bound on
   every puncture: on the all-unit code the same matrix acts with multiplicity $\operatorname{Hom}(Fz,1)$, and the unused
   part uses the violation estimate from the lattice proof. The diagonal norm then transfers the bound through functional
   calculus. For norm-controlled spin lifts, a witness $c^2 1-B^*B=S^*S$ passes through the arc star representation and
   gives $\|B_{[j]}\|\le c$ uniformly in size and puncture. The planned `α` can use the unique `ι` followed by `Ad G`.

The draft elaborates. Block composition, trace comparison and nested standardness passed standalone Lean checks. The other
algebra arguments were checked on paper. The full non-strict cut proof, circuits and all-puncture Hamiltonian estimate remain unchecked.
