# Review 1 of generating-site-reduction

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol.
Date: 2026-12-17.

Verdict: ACCEPT

The statements and the proof are right. Findings 1 to 4 are gaps in the interface. Fix them before `db.py accept` locks it. No step of the proof changes.

## Findings

1. **minor**, interface `reduction`: the type has only the first sentence. "Consequently, the least cost exists and equals the minimum of $\sum_{\sigma\in S}d(F(\sigma))$ over the $S$ with generating union" is in no type. `minimum` gives a set whose sum is a lower bound, but no type says that this sum is the cost of the indicator, or which indicators are admissible. Add ⟨1⟩4 as an output `indicator`. With `minimum` it gives the sentence.
   ```
   F.IsFPDim d → ∀ S : Finset L.κ,
     (L.Admissible (fun σ ↦ if σ ∈ S then 1 else 0) ↔
       L.one ∈ S ∧ F.Generates (S.biUnion fun σ ↦ F.supp (L.under (Pi.single σ 1)))) ∧
     d (L.under fun σ ↦ if σ ∈ S then 1 else 0) = ∑ σ ∈ S, d (L.under (Pi.single σ 1))
   ```
   The hypothesis on `d` is not needed and may be dropped.
2. **minor**, interface `lower_bound`: the type omits the last sentence, the bound by $1+w$. This is the form in which K10 item 5 states it. Add an output for ⟨1⟩9, or mark the sentence in the statement as a corollary that is not typed.
   ```
   F.IsFPDim d → ∃ A : Finset ι, F.unit ∉ A ∧ F.Generates A ∧
     (∀ B : Finset ι, F.unit ∉ B → F.Generates B →
       ∑ a ∈ A, d (F.basis a) ≤ ∑ a ∈ B, d (F.basis a)) ∧
     ∀ n, L.Admissible n → 1 + ∑ a ∈ A, d (F.basis a) ≤ d (L.under n)
   ```
3. **minor**, interface `existence`: the type omits that the site has a vacancy and generates. Make the conclusion `L.Admissible (fun _ ↦ 1) ∧ F.supp (L.under fun _ ↦ 1) = Finset.univ`. This is also the form that supplies the hypothesis of `minimum`.
4. **minor**, interface notes: two differences from the source are missing.
   - The source defines a generating site by $\mathrm{Supp}\,Y^{\otimes b}=\mathrm{Irr}$ for some $b$. `admissible-site` asks that $\Supp{F(n)}$ generates. The two agree by `support-iteration.generates_iff`, given $d$ and $\coef{F(n)}{\funit}\ge1$. The note "Item 1 is support-iteration" does not say that the translation rests on it.
   - From item 3, the count of at most $2^{|\kappa|-1}$ sets and the Set Cover form for $b=1$ are not covered. The list "Not covered" names only parts of items 2, 4 and 5.
5. **nit**, interface inputs: `fpdim-unique.ge_one` is never cited. ⟨1⟩3 and ⟨1⟩8 need only $d_a>0$ from the definition and $d_{\funit}=d(1)=1$. Drop the input. It is the only module input, so the edge to fpdim-unique in the DAG goes too.
6. **nit**, statement: the Lamport file writes $u$ for the central unit, and the interface writes $\mathbf 1_\kappa$ as in \dref{lift-data}. Use the same letter in both.

## Checked

- **Statement against K10 items 2, 3 and 5 (generator.md §2 at 277bbb3) and its review.** With $n_\sigma$ the multiplicities of $Z$, the support, the cost $\sum_\sigma n_\sigma d_\sigma$, the minimisers $Z_S$ with $S\ni\mathbb 1$, the reduced problem and the bound $1+w$ are the source's. `existence` is item 2 with $b=1$, since $\Sigma_1$ is full. Dominance of $F$ [ENO] is its visible hypothesis, and the notes say so. Item 4 and the braided and neutral-species parts of item 5 are honestly listed as not covered.
- **What lift data give.** The proof uses only $m\ge0$, the row of the central unit, a positive entry in every row and the finiteness of $\kappa$. No step uses half-braidings, adjunction, a product or duals on $\kappa$, or that $F$ is multiplicative. So the results hold for lift data that come from no centre, as the interface claims.
- **No commutativity.** The proof multiplies no elements of $R$. It uses additivity of $d$ and $d(1)=1$. Products enter only through `Generates`, which is used through its definition.
- **⟨1⟩1 to ⟨1⟩4.** Re-derived. The positive entry in every row is needed for $d_\sigma>0$. With a zero row, a minimiser could carry any multiplicity there and `reduction` would be false.
- **⟨1⟩5 to ⟨1⟩7.** Re-derived. The cost difference has no terms outside $S$, since $n_\sigma=0$ there. The family is nonempty because it contains the indicator of the given site. ⟨1⟩7 follows from the strict case of ⟨1⟩5.
- **⟨1⟩8, ⟨1⟩9.** Re-derived. The coordinate at $\funit$ is at least $n_u m_{u\funit}=n_u$. For $r=1$ the empty set generates and $w=0$. For $r\ge2$ it does not, since $\{\funit\}$ is a fusion subset.
- **Numerics.** 250 random lift data with $|\kappa|=4$ that have an admissible site, over $\ZZ S_3$, $\ZZ S_3\otimes$Fib, $\ZZ S_3\otimes$Ising, $\ZZ C_6$, Fib, Ising, $SU(2)_4$ and $SU(2)_6$, with all sites with $n_\sigma\le3$ enumerated. The support identity, the indicator form of every minimiser, the minimum over sets and the bound by $1+\sum_{a\in A}d_a$ hold. The bound $1+w$ was checked for the rings with at most 12 labels.
- **Lean types.** All five types, and the three proposed in findings 1 to 3, elaborate with `LiftData`, `under` and `Admissible` as in the database and its two instance fields declared as instances. `support_only` and `minimum` say their statements. The fixed $n_0$ in `reduction` is an admissible minimiser, as stated.
