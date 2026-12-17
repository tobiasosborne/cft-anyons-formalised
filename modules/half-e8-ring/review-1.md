# Review 1 of half-e8-ring

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface notes. The notes explicitly exclude the identification with the even part of the $E_8$ module category, which is the main scope boundary. Replace “everything the source then deduces from the table” with the listed outputs. The quotient presentation in the source summary is implicit, and the quantum-integer equalities in the notes are outside the stated outputs. If the latter are meant to be proved here, put $h=\pi/30$ and use $\sin(3h)/\sin h=1+2\cos(2h)$ and $\sin(5h)/\sin(3h)=1/(2\sin(\pi/10))=1/(\varphi-1)=\varphi$. The second chain uses the first two substeps of $\langle1\rangle10$ and $\varphi^2=1+\varphi$.
2. **Minor**, interface types `site` and `nonintegral`. Bind $d$ with the properties in `fpdim`, or name the constructed character before referring to it. The existential in `fpdim` does not bind the symbol in later output types. The proof of both outputs works for every witness with the listed values.

## Checked

- Compared all five outputs, the table and the scope notes with the definitions database, the H1 register entry and the note and linked review at `277bbb3`. The four labels, unit, multiplication, self-duality and dimension formulas agree in the stated ring-level scope. Positivity is exactly the defining condition for `IsFPDim` once multiplicativity and unitality hold. Uniqueness is unnecessary for the outputs.
- Independently reconstructed the table by adjoining $t$ with $t^2=1+t$ to $\mathbb Z$, then $x$ with $x^2=1+(1+t)x$ to that ring. Both relations are monic, giving basis $1,x,t,xt$ via the two polynomial quotients. With $y=xt$, direct reduction gives $yt=x+y$, $xy=x+2y+t$ and $y^2=1+2x+3y+t$. Checked the matrix columns and products in steps $\langle1\rangle3$–$\langle1\rangle5$ and all 256 associativity coefficient identities in exact integer arithmetic. The unit coefficient is one exactly on the diagonal, including the unit square.
- Checked the trigonometric identities and root choice in steps $\langle1\rangle8$–$\langle1\rangle10$. The positive root $D=1+2\cos(\pi/15)$ satisfies $D^2=1+(1+\varphi)D$. Together with $\varphi^2=1+\varphi$, this gives the character by evaluation in the two polynomial quotients and gives the six products of step $\langle1\rangle11$. All character values are positive, with $2<d_x<3$ and $1<d_t<2$.
- Recomputed $X^2$ by exact table summation and from $X=(1+x)(1+t)$, obtaining $4+9x+14y+6t$. Applying the character to the factorisation gives $d(X)=(1+\varphi)(1+d_x)$. The four squared values sum to $(1+\varphi^2)(1+d_x^2)$.
