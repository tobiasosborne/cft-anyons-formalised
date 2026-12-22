# `cut-code-lifts`: design of the lifts

Orchestrator of the tranche circuit, 2026-12-22. Not reviewed. All three statements are proved in Lean in `Draft.lean`, the third from `moving-vacuum.lifts` and `moving-vacuum.intertwines` as unproved inputs. Where this text and the interfaces differ, the interfaces hold: the bound ν ≥ 0 in module 1, one threshold for all rings in module 2, n ≥ 2 in `pasted-locality`. Not the argument of L39: `modules/cyclic-vector-code-exists/proposal.md` §3.3 "Lifts" with R7.

## Module 1, `window-lifts` (words only)

Ring of n bins, A a set of bins, labels `Fin N`, bases b, B, a set `good` of placements x, X a type with an involution (here A(I) with star) and a function ‖·‖. For good x and a ∈ X an operator
P x a on H^{⊗N} with ‖P x a‖ ≤ ‖a‖ and (P x a)* = P x (a*), such that
(i) P x a commutes with `place l v` for every v and every label l with x_l not in a bin of A, (ii) P x a = P x̂ a for good x, x̂ with `placeMask A x = placeMask A x̂`.
Then there is Λ : X → B(𝒟), supported on A, ‖Λ a‖ ≤ ‖a‖, (Λ a)* = Λ(a*), Λ a ι_x = ι_x P x a for all good x.
*Proof.* `windowOp` with z = 0 and T_c = P x̂ a for a chosen good x̂ with mask c, 0 if there is none. The choice does not depend on a. x̂ has exactly the labels and places of c in the run (R7).

## Module 2, `run-collar` (geometry only)

Let I ⋐ J be proper arcs and n_k → ∞. For all large k there is a run (j, r), 0 < r < n_k, with `cellArc (n k) r j` ⋐ J such that for every real t with `circleTurnPoint t ∉ cellArc (n k) r j`,
I is disjoint from `circleTurnPoint '' Ioo (t − 2/n_k) (t + 2/n_k)`.
Look first for something like it: `exists_cellArc_compactlyInside`, `collar-arithmetic`, `angular-collars`, `fine-arc-generation`.

## Module 3, `cut-code-lifts`

Data D : `MovingVacuumData A R` (definitions.md (d)), A strongly additive, n_k = 8·2^k, any g_k, any bases B_k. For I ⋐ J there is Λ_k : A(I) → B(𝒟_k) for all k with ‖Λ_k a‖ ≤ ‖a‖ and (Λ_k a)* = Λ_k(a*), such that for all large k
- there is a run (j, r) with `cellArc` ⋐ J on which Λ_k a is supported for every a, and
- Λ_k a · ι_x (⊗R(−x_i)) J_k(x) = ι_x (⊗R(−x_i)) J_k(x) · a for all a ∈ A(I) and all x with F_k(x) ≠ 0.
So Λ_kT_k = T_ka exactly, with a threshold that does not depend on a. These are the last four fields of `CyclicVectorCode`; the definition of T_k is not needed here.

*Proof.* good x iff F_k(x) ≠ 0. Choose real lifts y of x (`grid-cut-law.gaps`) and π_x pasted for y, radius ρ_k, W_{k,x_i}, with J_k(x) a vacuum intertwiner of π_x (`moving-vacuum`). P x a = (⊗R(−x_i)) π_x(a) (⊗R(−x_i))*.
Slot i of π_x lives on the enlarged cell (y_i − ρ_k, y_{i+1} + ρ_k), where y_{i+1} − y_i ≤ 2^{-k}(1/16 + 3/(64q)) < 1/n_k and ρ_k < 1/n_k. So it lies within 2/n_k of y_i **and** of y_{i+1}.
(i) If x_l is not in the run, I misses the enlarged cell of l, and `pasted-representation.commute_place` applies. The product ⊗R(−x_i) maps `place l v` to `place l v'`.
(ii) If I meets the enlarged cell of i, then x_i and x_{i+1} are both in the run, so x and x̂ agree there: `pasted-locality` gives π_x(a) = π_x̂(a). The products ⊗R(−x_i) and ⊗R(−x̂_i) differ in slots outside the run only, and these commute with π_x(a) by (i).
Then Λ_k from module 1, and 0 for small k.

*Consumed from the tranche vacuum.* `pasted-locality`: π pasted for (y, r, W), π̂ for (ŷ, r̂, Ŵ), both with n cuts. If for every i whose enlarged cell meets I there is an integer z with ŷ_i = y_i + z, nextCut ŷ i = nextCut y i + z, and the radii and
unitaries at i and i+1 are equal, then π = π̂ on A(I). `moving-vacuum`: F_k(x) ≠ 0 and y real lifts of x with the gaps of `grid-cut-law.gaps` ⇒ there is π pasted for (y, ρ_k, W_{k,x_i}) with J_k(x) a vacuum intertwiner.
