# Review 2 of majorana-odd-sector

Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (xhigh). 2026-12-23. Read at 9bb760e4.
Verdict: ACCEPT

Subject: the shortened proof, which cites `localised-odd-sector` and `majorana-multiplet.one`. No blocker, no major. One minor and
four nits. None of them touches an output.

## Findings

1. **minor**, step ⟨1⟩1, last claim. "By the same properties" uses the duality (ii) of `fermionic-localisation`, which holds only if the set
   of turns of the set in question is measurable. The proof does not say why it is. Repair: add "$I$ is open, so its set of turns is open, hence
   measurable" and apply (ii) to $I$. This uses the continuity of the turn point, so declare and cite `circle-turn-point`. In Lean,
   `majorana-one-particle.arc_compl` with `mono` would also do, but it is no longer an input.
2. **nit**, step ⟨1⟩13. "Its hypotheses are in ⟨1⟩1" is true only of the monotonicity and the unit vectors. The rest, that is the Fock
   representation, the even part, the range of $j_1$ and $A(I)=\EvenAlg{c}{\MajSp{I}}$, are the hypotheses of **sector**. Repair: "Its hypotheses are
   those of **sector** and ⟨1⟩1."
3. **nit**, step ⟨1⟩13. The step claims that maps $\pi_I$ exist, and ⟨1⟩14, ⟨1⟩15 and ⟨1⟩20 use one fixed choice. Repair: add "We fix such maps."
4. **nit**, step ⟨1⟩16, last line. $j_1U(x)b_S=W_xB_S$ also uses ⟨1⟩9, which is not cited. The accepted text had the same omission.
5. **nit**, `notes` in `module.toml`. "Suggested proof of sector" and "Proof of commutant" describe the argument that has moved to
   `localised-odd-sector` ($g_I$, $V_I$, $f_0$, $g_0$). Repair: say so there, or delete the two passages.

No declared input is uncited: every one of them occurs in `lamport.tex`.

## Checked

1. **Statement and outputs.** Compared by script with origin/main. The four `[[output]]` entries (name, type, statement, Lean name) are identical,
   and so is the statement environment of `lamport.tex`. The remark lost only its first sentence, which was about the removed choice of $g_I$.
2. **Citations of the general module.** The input types agree with the output types of the cited modules, for all 19 module inputs (by script).
   - `majorana-multiplet.one` says that `majoranaSpace`, as a map on all sets of points, is a fermionic localisation. That is the form of $V$ that
     `commutant` and `intertwiner` ask for. Both also ask for `Nontrivial h`, which is the clause $h\ne\{0\}$ of ⟨1⟩1 for $\ell^2(\NN)$.
   - `commutant`: the hypotheses on $P$ and $S$ are those of our **commutant** for $V=\MajSp{\cdot}$, with $S$ commuting only with products from one arc.
   - `family` takes $V$ on proper arcs with values in the subsets of $h$. The restriction $I\mapsto\MajSp I$ is monotone, by `majorana-one-particle.mono`
     with an empty difference. The unit vector asked for is orthogonal to $\MajSp I$ for the real part, in the order $\RePart\ip fg$ with $f\in\MajSp I$.
     This is the order of `real-orthocomplement`. The vector exists: $\MajSp{I^{c}}$ is standard, since $I$ and $I^{c}$ have interior points, and a standard
     subspace of $h\ne\{0\}$ is not $\{0\}$. No localisation and no `Nontrivial h` is asked for here.
   - ⟨1⟩13 states the four clauses of `family` as they are: normal family on all arcs, one unitary $K\to H$ for each arc, generator formula, transport.
   - The transport clause needs $Wc(f)=c(rf)W$, $jR_0=Wj$, $j_1U_0=Wj_1$ and $r\MajSp I=\MajSp J$, and all four operators unitary. ⟨1⟩15 gets
     them from ⟨1⟩6, ⟨1⟩7, ⟨1⟩9 and ⟨1⟩5. ⟨1⟩5 is an equality of sets, as asked. $a\in A(I)$ in both places. $W\Omega=\Omega$ is not needed.
   - `intertwiner`: the generator formula and the relation for $T$ on $\EvenAlg{c}{\MajSp I}$ are the hypotheses of our **intertwiner**. Nothing more is assumed of $\pi$.
3. **Numbering.** I renumbered the old text by the map 3→2, 4→3, $n$→$n-1$ for 5 to 13, 14 to 16→13, $n$→$n-3$ for 17 to 25, and compared it with the new
   text. Outside the replaced passages (⟨1⟩1, ⟨1⟩2, ⟨1⟩5, ⟨1⟩13, ⟨1⟩15, ⟨1⟩21 and the remark) the only difference is a repeated reference
   to ⟨1⟩13 that was merged. Steps are numbered without gaps, and every reference points back to an earlier step. The scope "to ⟨1⟩20" is right.
4. **Nothing left over from removed steps.** $g_I$, $V_I$, $f_0$, $g_0$, the complementary arc and the real decomposition of $h$ no longer occur. The second claim of
   the old ⟨1⟩6, on complementary arcs, is gone, and nothing uses it. ⟨1⟩3 stays and is still used, in ⟨1⟩14 and in ⟨1⟩22, substep ⟨2⟩4.
5. **Fields of `covariant-sector`** in ⟨1⟩20, substep ⟨2⟩1: nontrivial ⟨1⟩17, family and localisable ⟨1⟩13, irreducible ⟨1⟩14, group law ⟨1⟩10,
   continuity ⟨1⟩11, turn ⟨1⟩12, covariance ⟨1⟩15, heat ⟨1⟩19. None is missing. The steps on basis and heat are unchanged. I read them again and agree.
6. **No circularity.** The closure of the module inputs has 233 modules and does not contain `majorana-odd-sector`. The modules that use it are
   `majorana-index-four` and `majorana-sectors-realised`, and neither is in the closure. Every module in the closure is verified, except `localised-odd-sector`, which is accepted.
7. **Inputs.** Every `\mref`, `\dref` and `\tref` of `lamport.tex` and `prose.tex` is declared. The one truth, `mathlib-orthogonal-decomposition`, is
   blessed and is used in ⟨1⟩3. `prose.tex` follows the same argument as the Lamport proof.
8. **`db.py check`** reports one error, the expected one, that this module changed since acceptance.

I did not run Lean, and I did not review the proofs of `localised-odd-sector` again.
