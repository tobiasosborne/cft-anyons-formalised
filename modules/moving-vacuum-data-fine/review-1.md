# Review 1 of moving-vacuum-data-fine

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

None.

## Checked

- The statement implements `briefs/l68.md` §2.3. The Lean type has the same net hypotheses and quantifies over each even natural number `m ≥ 18`. Its witness `D` has `D.m = D.q = m`, and `i : Fin D.m` ranges over exactly the reference indices once `D.m = m` is used. Both pointwise equations use real division and agree with the prose.
- In ⟨1⟩1 the gap is $1/M$ at every cut, including the seam where the next cut is $\xi_0+1=1$. Thus the lower gap bound holds with equality and the upper bound follows from $M\ge18>16$. The two adjacent radii sum to $1/(4M)<1/M$. The reference radius is positive and at most $1/144<1/128<1/32<1/8$. The initial jitter and stage radius add to $5/(64M)\le8/(64M)=r_i$. For every $k$, $0<\rho_k=1/(16M\cdot2^k)\le1/288<1/128$. I also checked these inequalities with exact fractions at $M=18,20,64,1024$.
- Compared with `moving-vacuum-data-exists`, all reference cut indices, radii, schedule parameters and tensor powers in the construction use $M$. The occurrences of $1/128$ specify the base transition, the family domain or a bound for applying that family. The constant $1/288$ is the uniform stage-radius bound, attained at $M=18$, $k=0$. The fixed absorbing arc still has radius $1/8$, as required by `moving-vacuum-data`.
- Checked the exact outputs cited in ⟨1⟩2–⟨1⟩3 and ⟨1⟩8. Haag duality, spatial split and the local implementers supply `two-copy-base.base`. The base transition, separability, the same implementers and their projective continuity, and the given rotations supply `two-copy-family.family`. The spatial split and the same rotations supply `transition-gate-rules.absorb_family`. The verified pasting and vacuum-copy outputs take the constructed cuts and transitions, with $M\ge2$ and $M\ge3$ respectively, and the net hypotheses listed in ⟨1⟩8. In particular, strong additivity and rotation covariance supply inner continuity through `circle-net-consequences.inner`.
- In ⟨1⟩4, covariance at one turn and $R(1)=1$ give exact periodicity. The descended families in ⟨1⟩5–⟨1⟩6 retain covariance and the required properties at every real lift. In ⟨1⟩7–⟨1⟩8 the reference transitions use the new radii, and the vacuum-copy output gives both the isometry condition and the intertwining identity for the same pasted representation. Together these supply every field of `MovingVacuumData`.
