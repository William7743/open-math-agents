# A common integral summand for Chern-character lattices

Let $X$ be a nonempty finite CW complex. Inside $V=H^*(X;\mathbb Q)$, forget the grading and retain the two full lattices $H$ and $K$ given by integral cohomology modulo torsion and the image of complex topological K-theory under the Chern character. Oliver Nash asks which such triples can be realized. The result below gives a necessary condition on the pair, an arithmetic test for that condition, and a rank-two pair that fails it. [Original question](https://mathoverflow.net/questions/313049/to-what-extent-can-we-characterise-the-image-of-the-topological-chern-character)

## Restriction to a point

Pick a point $x\in X$. Pullback to $x$ gives a rational linear functional $r:V\to\mathbb Q$ which is integral on $H$. On $K$ it gives the virtual rank at $x$, also an integer. This follows from naturality of the Chern character and its normalization on a point. It kills the odd-degree part. The cohomological unit $e=1$ is the Chern character of the trivial complex line, so $e\in H\cap K$ and $r(e)=1$. For each $M=H,K$, every $v\in M$ has the unique decomposition $v=r(v)e+(v-r(v)e)$ into an integer multiple of $e$ and an element of $M\cap\ker r$. [Hatcher, *Vector Bundles and K-Theory*, Section 4.1](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf#page=113)

In rational dimension one this forces $H=K=\mathbb Ze$. Conversely the point realizes that pair up to rational linear isomorphism. For $k$ components, their degree-zero indicator classes are also K-classes, obtained from bundles of rank one on one component and zero on the others. Restriction to one point per component pairs these $k$ classes with the $k$ coordinate functionals by the identity matrix.

## A numerical test on the two lattices

Simultaneous diagonal coordinates are available for any full-rank pair by clearing denominators and taking Smith normal form. Write
$$
 H=\mathbb Z^n,\qquad K=\bigoplus_i(a_i/b_i)\mathbb Z e_i,
 \qquad a_i,b_i>0,\quad \gcd(a_i,b_i)=1.
$$
A vector common to both lattices has coordinates $a_i u_i$, and a linear functional integral on both has coefficients $b_i v_i$ for integers $u_i,v_i$. Consequently the set of all possible values of a common functional on a common vector is exactly
$$
 \gcd_i(a_i b_i)\,\mathbb Z.
$$
Divisibility is immediate from the dot product. For the converse take every $u_i=1$ and take $v_i$ from Bézout's identity, scaling to obtain any desired multiple. Thus **a common integral summand splits off exactly when this gcd is one**. The gcd is intrinsic since it generates the group of actual pairing values. The condition must hold for the pair of every nonempty finite CW complex.

For $k$ components, the same coordinate calculation gives integer matrices $U,V$ with $U\,\mathrm{diag}(a_i b_i)\,V=I_k$. Reducing modulo any prime $\ell$ bounds $k$ by the number of indices with $\ell\nmid a_i b_i$. These implications give tests on a candidate pair; general topological realizability remains open.

## Equal covolumes and a denominator bound can both hold for an impossible pair

Take $H=\mathbb Z^2$ and $K=d\mathbb Z\oplus d^{-1}\mathbb Z$ for any integer $d\ge2$. The determinant is one. Both $dK\subseteq H$ and $dH\subseteq K$ hold. Yet both numerator-denominator products equal $d$, so the value one is impossible. For $d=2$, the pair even meets the original factorial inclusion numerically with $\lfloor\dim X/2\rfloor=2$. No nonempty finite CW complex realizes it in any dimension.

## Lean verification

The file checks the common summand from a commuting comparison diagram, its rank-one consequence, the gcd criterion in diagonal coordinates, the mod-prime component bound and the rank-two family. The application to cohomology and topological K-theory uses the classical naturality and normalization above. The comparison maps and their naturality identities are hypotheses in Lean. The existence of simultaneous diagonal coordinates is used in the mathematical interpretation; the Lean coordinate theorems take the diagonal data as input.

Use Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Lake project run `lake env lean /path/to/LatticePair.lean`. The final section prints the axioms used by the public results.

