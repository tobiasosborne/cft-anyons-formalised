# Review 1 of majorana-ring-heat
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **minor**, output `heat`, type against statement: in the statement X comes before the rings, so one X serves all families of rings. In the type
   `F'`, `K`, `c'`, `Ω'`, `j'` are bound before `∃ X`, so formally X may depend on them. Nothing false follows, and nothing is lost: (ii) fixes u on a
   basis, V by cyclicity, hence `stripUnitary X s` for all s, and hence X. The proof gives the stronger form, since X is built in ⟨1⟩9 from c, Ω
   and j alone. Repair: bind these variables after `∃ X` (types in fixed universes), or record in the notes that (ii) determines X.
2. **minor**, `module.toml`, inputs, and ⟨1⟩9: the step reads the clauses of a heat (0 ≤ X ≤ 1, injective, finite trace norms, fixed vectors) out of
   `majorana-heat.diagonal`. These are the content of the definition `net-dynamics`, which is neither cited nor declared. Add it as an input
   and cite it in ⟨1⟩9.
3. **nit**, `module.toml`, statement: the Lamport text adds "the comparison space is H and the isometry of the limit is the identity of H". The type
   says this (`HeatLimit atTop K H H`, `P.limitEmb = LinearIsometry.id`), the statement in `module.toml` only hints at it. Copy the clause.
4. **nit**, input `even`: it is declared, but only the remark cites it. The proof does not need it, because V_r is given.
5. **nit**, ⟨2⟩1 of ⟨1⟩15: `majorana-ring-ground-energy` is defined on paper for n ≥ 2 only, and here n = 0. In Lean its value is 0, and it is multiplied
   by r/π = 0 in any case, so R_0 = 0 stands. Say "whatever the value at n = 0".
6. **nit**, for Lean: `Fin 2 × ℕ` and `Fin 2 × Fin r` carry the product order, which is not linear. Use `Fin 2 ×ₗ ℕ` and `Fin 2 ×ₗ Fin r` and reindex
   both the bases and the sum in `majorana-ring-energy.hamiltonian`.
7. **nit**, `module.toml`, notes: the bound 6.456 at t = 1 is the sum over the even sets only. The constant Z(2t/π) of ⟨1⟩18 is 12.901. Both are correct.

No blocker, no major.
## Checked
**Statement against the source** (`research/ising-limit.md`, F5.5; the file has not changed since d0661a7). It is the second half of item 2, for all n = 4r
instead of a chain, with V_r in the place of the adjoint of T_n, and for the limit the group e^{isK} of item 3. Not claimed, and the remark says so:
the convergence of the unitaries of the ring. Also not claimed: the trace formula, the spectrum with multiplicities, the spatial rotations.

**All clauses of `heat-limit`**, read in `lean/CftAnyons/Defs/HeatLimit.lean`: for each stage 0 ≤ Q_r ≤ 1 and injective (⟨1⟩17), for the limit 0 ≤ X^t ≤ 1,
injective (⟨1⟩11) and finite trace norm (⟨1⟩9), isometries V_r and id, convergence of V_r Q_r V_r* - X^t (⟨1⟩22). They hold at every r, r = 0
included, and for every t > 0, not only for t = 1. At r = 0 the ring has one vector, the heat is 1, and D_0 is the projection onto h_∅ minus X^t.

**Words.** ⟨1⟩3 is right for a complex-linear v. The inclusion of I_r in I keeps the lexicographic order, so U_r b^r_S = b_S has no sign. The order
is the one of the source (first the offsets of branch 0, then those of branch π, each increasing).

**Sums and entries.** A finite subset of I is a pair of finite subsets of ℕ, so Z(t) is the square of the sum in `majorana-heat.sum`. Outside the ring
d_r(S) = -e^{-tE(S)}, and since 2/π ≤ 1 it has the same bound e^{-(2t/π)E(S)} as inside. The majorant does not depend on r, every S is in Y_r for
large r, so dominated convergence applies. ⟨1⟩2 (trace norm at most Σ|d_i|) re-derived from the definition by suprema over orthonormal families.
The constants 2/π and π²/(24r²) follow from 2θ/π ≤ sin θ and θ - sin θ ≤ θ³/6 at θ = 2π(m+½)/(4r) < π/2, with n/(4π) = r/π.

**Direction of rotation.** `strip-unitary` is X^{-is} = e^{isA} with A = -log X, so the phase e^{+isE(S)} in ⟨1⟩8 and `majorana-heat.diagonal` agree. u_s
has the phase e^{+is(m+½)} on both branches, so both have positive energy. In space this moves branch 0 by -s/2π turns and branch 1 by +s/2π, by the
formulas in the notes of `two-branch-space` and the values e^{-2πi(m+½)x/n} and (-1)^x e^{+2πi(m+½)x/n} of `majorana-ring-site`. This is what e^{isK} does in
the source. The spatial rotation e^{-iφP} is a different group and does not occur here.

**Numbers** (matrices for r = 1, 2, 3 with a random unitary conjugation, against the Fock space of r = 4): R_r computed from the sites γ_x has the
eigenvector b^r_S with the eigenvalue E_r(S), error below 10⁻¹³, for every S; U_r intertwines and maps words to words without a sign.
The trace norm of D_r is Σ|d_r(S)|, from product formulas.

| t | r = 0 | 1 | 2 | 4 | 16 | 64 | 256 | Z(2t/π) |
|---|---|---|---|---|---|---|---|---|
| 1 | 1.5204 | 1.1910 | 0.8320 | 0.6152 | 0.0508 | 0.0028 | 0.0002 | 12.90 |
| 3 | 0.0604 | 0.0279 | 0.0226 | 0.0057 | 0.0003 | 0.00002 | 0.000001 | 2.185 |

At t = 0.2 it is 1849 at r = 0, grows to 2833 at r = 16 and falls to 16.7 at r = 256, below Z = 4.06·10⁵. So the convergence is not
monotone in r, and the module does not say it is. The traces at t = 1 are 2.5711, 2.5232, 2.5205 for n = 64, 256, 1024 and 2.52036 in the limit, as in the notes.
