# Review 1 of ring-rotation-power

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, step <1>5: matching the input coordinates also uses `r_{1,l}(p_1 ⊗ 1) = 1`, the triangle of <1>2, with `l = M-k-1`. The text names it only for the application of `D`. Add it to the last sentence on coordinates.
2. **nit**, step <1>6: the induction for `r_{i,0} = ρ` starts at `r_{0,0} = λ_I = ρ_I`. Name the equality of the two unitors of `I`.
3. **nit**, step <1>2: the recursion for `r` is used here and stated only in <1>4. Move the sentence to <1>2. The database entry `tensor-power-iso` does not write the recursion out either, so an orchestrator may add `r_{0,n} = λ` and `r_{m+1,n} = (1 ⊗ r_{m,n})α` to it.

No blocker, major or minor.

## Checked

- **Statement.** The three outputs agree with their types. `source` needs no pairing of `a`. `power` is the conclusion of A1 read with the inverse twist. If `ω t = 1`, it gives `U^M f = ω f`, as the interface notes say.
- **<1>1.** `D = r_{M-1,1}(1 ⊗ ρ_Y⁻¹) ∘ L_Y` on `Hom(a, A_M)`, where `A_M = Y ⊗ A_{M-1}` holds by definition. Its inverse is `U` of `ring-rotation`. Postcomposition with a unitary preserves the form. The case `M = 0` is the identity.
- **<1>3, <1>4.** I rederived both. The induction step of <1>4 is the pentagon on `Y, A_i, A_j, A_l` and naturality of the associator in two places.
- **<1>5.** Let `i_k = r_{k,M-k}(p_k ⊗ 1)` and `o_k = r_{M-k,k}(1 ⊗ p_k)` be the coordinates of `B_k`, and `o_1` the output coordinate of `D`.
  - The recursion gives `o_k = (1_Y ⊗ q)α` with `q = r_{M-k-1,k}(1_V ⊗ p_k)`.
  - By <1>3 and `compose`, `D B_k f = o_1 (q ⊗ 1_Y) α⁻¹ L_{P_{k+1}}(α⁻¹ i_k⁻¹ f)`.
  - By <1>4 with sizes `(k, 1, M-k-1)` and the triangle, `i_{k+1} = i_k α`.
  - By <1>4 with sizes `(M-k-1, k, 1)`, `o_{k+1} α = o_1 (q ⊗ 1_Y)`.
  - So `D B_k = B_{k+1}` exactly. The case `V = I`, for `k = M-1`, needs no pairing on `I`.
- **<1>6.** `i_M = p_M ρ` and `o_M = p_M λ`, the unitors of `full_turn`. The solution of `P_M` is standard by `nested`, starting from `P_1 = Y`.
- **<1>7, direction.** `D^M f = f t` and `D^M U^M = 1` give `(U^M f) t = f`.
- **<1>8.** `D(gh) = (Dg)h` with `g = Uf` gives the claim.
- **Inputs.** Every step uses declared inputs only. The bend-unitary and bend-full-turn outputs used here were accepted in the same round.
- **Numerics.** For `M = 1, 2, 3` and `Y` of dimension 4, `D^M f = f t`, `(U^M f) t = f`, the isometry and `source` hold to 1e-13. `U` was computed from the explicit inverses of the three factors of the bend. The opposite direction `U^M f = f t` fails by order 1, so the test separates them. For `M = 3`, `D² = B_2` with the nested pairing of `Y ⊗ Y`.

The numerical test is `scratch/ring-rotation-power/vecs3.py` (not tracked by git). It works in finite-dimensional Hilbert spaces graded by S3, where the Kronecker product is strictly associative. The puncture `a` has dimension 7 and is a sum of three centre objects with twists -1, exp(2 pi i/3) and 1, in a random graded unitary basis. All pairings and morphisms are random. The test does not see associators or unitors, which I checked by hand, and every trace there is an ordinary matrix trace.
