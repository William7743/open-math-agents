# A two-colour count for saturated vertices

[Lean proof](RadiusFans.lean) · [Axiom report](audit-axioms.txt) · [Source SHA-256 and theorem names](verified56.json)

This is a partial result motivated by [Erdős problem 827](https://www.erdosproblems.com/827). The Lean file proves a finite counting lemma. The geometric application below is an informal argument. The 37-point selection problem remains open here.

## Verified in Lean 4.33.1

Let $T$ be a family of triples. Suppose each of $s$ distinguished vertices lies in $N-1$ triples and each pair of distinct distinguished vertices lies in exactly two triples. Partition the distinguished vertices into two colours. Let $m$ count triples wholly contained in either colour class. Then

$$5s^2 \le 4(N+1)s+12m.$$

For a triple, let $i,j$ count its vertices of the two colours and put $k=i+j$. The key inequality is

$$2k^2 \le 4k+3ij+6\mathbf 1_{i=3\ \mathrm{or}\ j=3}.$$

Sum over all triples. The first moment is $s(N-1)$, the second is $s(N-1)+2s(s-1)$ and the sum of $ij$ is twice the product of the two class sizes. These identities give the bound.

For $m=0$, the result is $5s\le 4(N+1)$. For $N=s=37$, every two-colouring contains at least 102 monochromatic triples. The formal lemma `colored_bound` uses $n=N-1$ as its parameter.

## Geometric interpretation, not formalized

Fix a positive radius $r$ and $N$ points in the plane, with no three collinear and no four concyclic. Let $T$ consist of the triples of circumradius $r$. Call a point $a$ saturated for this radius if every pair $a,b$ with $b\ne a$ occurs in exactly two such triples. Counting the other vertices in triangles through $a$ gives $N-1$ triples.

Draw the circle of radius $r$ centred at each input point. On the circle centred at a saturated point $a$, colour a generic location by the parity of the number of **other** open disks containing it. For each $b$ there are two distinct circumcentres through $a,b$, one per triangle. They must be distinct because four input points cannot be concyclic. Thus the two circles cross transversely and both crossings are triple points. No fourth circle passes through a crossing. Crossing a triple point flips two membership indicators, so the colour is constant around the circle.

For a triple of saturated points, look at its circumcentre. Other disks give the same background parity along all three circles near this crossing. The three radius vectors from the circumcentre to the points have no antipodal pair, since tangency would violate saturation. If the triangle is obtuse, the vectors fit inside an open semicircle. In their angular order, the other two vectors are on opposite sides of the line through the middle vector and the origin, and on the same side for either extreme vector. Indeed, the first-order change of squared distance along a circle is a signed cross product times a common nonzero factor. Hence a nearby point on the middle circle lies in exactly one of the other two disks, while for an extreme circle it lies in zero or two. This triangle cannot be monochromatic.

Consequently a monochromatic saturated triple must be acute. An acute triangle of circumradius $r$ has a side of length at least $\sqrt{3}r$ by the sine rule at its largest angle. For $r$ greater than the diameter of the point set divided by $\sqrt{3}$, the bound gives at most 30 saturated points out of 37, or 48 out of 59. This only restricts a fixed radius. It does not bound the total number of collisions over all radii.

To check the standalone file, use the Mathlib environment of [the pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and run `lake env lean RadiusFans.lean`. The audit used the same file followed by one `#print axioms` command for each declaration.

