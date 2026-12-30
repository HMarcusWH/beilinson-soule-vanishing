# Three tests for a binary complex

This is an independent investigation of the higher-weight problem. The [Lean project](lean/PencilAudit.lean) proves the finite matrix test below. The application to algebraic K-theory is a paper argument conditional on lower weights. The last example explains why none of the three tests should be assumed to succeed.

## Where the problem comes from

Fix a characteristic, a weight $q\ge2$ and $n\ge2q$. Assume vanishing in all smaller positive weights $j$ in degrees at least $2j$ over fields of that characteristic. At a least failing weight this is available by definition. It suffices to test over infinite fields, for example after passage to an algebraic closure using finite transfer and filtered colimits.

We use two inputs.

* The bounded presentation in [Köck, Theorem 1.2](https://arxiv.org/pdf/2605.28461#page=3) lets us take a generator given by a binary acyclic multicomplex supported on $\{0,1,2\}^n$. In any direction it is a pair of objectwise exact sequences $0\to A\xrightarrow{a_i} B\xrightarrow{b_i} C\to0$, indexed by $i=0,1$. All maps commute with the arrows in every other direction. A diagonal direction gives the zero class.
* Over a field $F$, a one-parameter family regular at 0 and 1 and exact there and generically has equal endpoint classes after projection to weight $q$. By localization with the Adams weight shift the residues of the generic class have degree $n-1$ and weight $q-1$. They vanish by hypothesis. Thus the generic class is constant. Over the two local rings use a rational polynomial in Adams operations inducing the weight projector over fields. The difference from the constant lift is generically zero and has zero specialization by the two-term self-intersection formula at each point. For details of this argument see [Linear layers, §1](../../foundation/source/roadmap/LINEAR-LAYERS.md) and [Kupers, Rudenko and Sierra, §10.5](https://arxiv.org/pdf/2606.23863#page=103). Exactness over each endpoint local ring follows by inverting the minors giving split exactness of the complexes of vector spaces at that endpoint. The cycles in the remaining directions are given by kernels in a termwise split short exact sequence, with exactness following from the kernel sequence. Iterating this argument gives the required acyclicity for the bounded multicomplex.

## Three affine matrices

Freeze all directions but one. Use Hom in the category of diagrams in the remaining directions, with maps commuting with both signs of every arrow. These are finite-dimensional vector spaces. A sufficient condition for the selected class to vanish is that **one** of the following matrices has generic rank equal to the rank at both endpoints.

1. For $a(t)=(1-t)a_0+ta_1$, take $\operatorname{Hom}(B,C)\to\operatorname{Hom}(A,C)$, $b\mapsto ba(t)$.
2. For $b(t)=(1-t)b_0+tb_1$, take $\operatorname{Hom}(A,B)\to\operatorname{Hom}(A,C)$, $a\mapsto b(t)a$.
3. Choose splittings at the objects of the diagram, identifying each of the two presentations of $B$ with $A\oplus C$. Each arrow is block upper triangular with fixed diagonal and an off-diagonal entry $e_i$. Interpolate those entries linearly. This gives a diagram $B(t)$ because each off-diagonal entry of a product is linear in the off-diagonal entries of its factors. For a tuple $f$ of linear maps from the objects of $B(t)$ to those of $B$, take all equations $f_y B(t)_u-B_u f_x$ for arrows $u:x\to y$. This defines the third matrix on the full tuple space.

For the first matrix the endpoint kernels each have dimension $\dim\operatorname{End}(C)$ by passage to the quotient. For the second use $\dim\operatorname{End}(A)$ by factoring through the kernel. For the third the endpoint diagrams are isomorphic to $B$.

To prove sufficiency, take a common complement to the two endpoint kernels and a common complement to the two images. Equal-dimensional subspaces have a common complement by separating their intersection and taking a diagonal in the remaining direct sum. The square block from the first complement to the quotient by the second is invertible at both endpoints. Solve the projected kernel equation with that inverse. The rank hypothesis makes the projected equation equivalent to the full equation generically. The remaining free coordinates can be interpolated at the endpoints. This constructs a rational kernel section taking the desired two values, regular at both points.

In the first two tests these endpoint values are the complementary arrows. The composites vanish, and exactness holds on an open set containing both endpoints by the rank minors. In the third take the chosen isomorphisms to $B$ as endpoint values. The interpolated intertwiner is generically invertible, so transport the injection and projection from $B(t)$ along it. In each case keep the first short exact sequence fixed and move the second from the first to its prescribed value. One endpoint is diagonal. The specialization argument gives the claim.

## A bounded rank test

Take two linear maps of rank $r$ with common source and target. Using common complements as above, choose coordinates with

$$
 M_0(k,u)=(u,0),\qquad M_1(k,u)=(Lk+Hu,D(Lk+Hu)).
$$

Here $\dim V=r$ for the space of $u$ and $H$ is invertible. For $a\ne0$ with $H-aI$ invertible, solving the first block equation determines $u=-(H-aI)^{-1}Lk$. The second block is $aDu$. Hence

$$
 \operatorname{rank}(M_1-aM_0)=r+\operatorname{rank}(D(H-aI)^{-1}L).
$$

For the affine pencil take $a=1-1/t$. Put $h=\dim\ker D$. The following three conditions are equivalent over an infinite field.

* Generic rank equals $r$.
* $DH^iL=0$ for $0\le i\le h$.
* The rank is $r$ at any chosen $h+1$ distinct admissible parameters $a$.

Indeed set $J_0=\ker D$ and $J_{i+1}=J_0\cap H^{-1}J_i$. A plateau persists and each strict step costs one dimension. Thus $J_h$ is invariant. If it contains the image of $L$, it also contains each resolvent image at a regular parameter. Conversely, for $x=Lk$, take $w_i=(H-a_i I)^{-1}x\in\ker D$. These $h+1$ vectors are dependent. In a shortest dependence $\sum_i c_iw_i=0$ we have $\sum_i c_i\ne0$, since otherwise applying $H$ and subtracting one $a_i$ times the dependence gives a shorter dependence. Applying $H$ now puts $x$ in their span and makes the span invariant. This proves the equivalence with the bounded test. Generic rank equals $r$ exactly when the larger minors vanish identically, since the rank cannot generically be smaller than an endpoint rank.

[Finite rank test](lean/Research/PencilRank.lean) and [the depth bound](lean/Research/PencilDepth.lean) formalize this calculation after coordinate selection. The finite sample argument works over any field provided the required sample points are supplied. The Lean project does not define binary complexes, construct their K-classes or prove specialization.

## All three ranks can jump

Work over the rationals. A one-direction binary complex with two consecutive nonzero spaces can have arrows $I$ and $I+T$ for a nilpotent operator $T$. Intertwiners are then just maps commuting with $T$. Take $A=C$ of Jordan type $(2,1)$ with basis $e,te,h$, and $B$ of type $(3,2,1)$ with basis $e_0,e_1,e_2,f_0,f_1,g$ ordered along the strings.

* Send $e,te,h$ by $a_0$ to $e_1,e_2,g$ and by $a_1$ to $f_0,f_1,e_2$.
* Send $e_0,f_0,f_1$ by $b_0$ to $h,e,te$ and $e_0,e_1,g$ by $b_1$ to $e,te,h$. All other basis vectors have image zero.

The first two ranks rise from 3 to 5. For the third pencil the off-diagonal entries are $h\mapsto e$ and $te\mapsto h$. At a parameter different from zero and one the interpolated middle term has two strings of length three. The dimension of its intertwiner space to $B$ falls from 14 to 12, so the third rank rises from 22 to 24. [The example script](examples.py) checks the maps, both splitting isomorphisms, the ranks at the endpoints and three interior or exterior samples. This is a failure of a sufficient test, with no implication of a nonzero selected class. It occurs in a two-direction diagram. Direct sums with elementary factors give useful test cases for proposed extensions of the criterion.

The next step is to use the binary ladder and exact-sequence relations to reduce an input with simultaneous jumps to diagrams for which at least one test succeeds. No such reduction is assumed here.

## Reproduce

Run `python -IB examples.py` here. In the lean directory use Lean 4.35.0 and run

```text
lake exe cache get
lake build PencilAudit
lake env lean PencilAudit.lean
python -IB check_pencil.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. The recorded build and both export checks cover 41 named theorems. See [the audit log](audit.log) and [the statement list](statements.txt).
