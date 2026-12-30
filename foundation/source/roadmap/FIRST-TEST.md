# Finite closure on the marked-pair rows

29 December 2026 · Research argument for review · [Two tests](PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation) · [General triples](GENERIC-TRIPLES.md) · [Affine functionals](SECOND-DIAGONAL.md)

This note assembles the proposed proof of the **first** marked test. It is an argument over $k=\overline{\mathbb Q}$ with rational coefficients and finite sums. The proof uses the [moving theorem](mixed-paper/open.tex) and the [second diagonal theorem](SECOND-DIAGONAL.md) in their stated scopes. Those are written arguments, not Lean theorems. Neither the [second marked test](PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation) nor the universal conjecture follows here.

**Claim.** With the maps of the pair complex,
$$
          \ker q\cap\operatorname{im}\rho=\rho(\ker\delta).
$$
Equivalently every $b\in K=\ker\partial\cap\operatorname{im}\delta$ admits a finite lift with $\delta h=b$ and $\rho h=0$.

The point concerning opens is as follows. In arguing by linear separation we first fix one functional on the entire obstruction space. All necessary open conditions may depend on this functional. The moving theorem then supplies representatives meeting them. We will not specialize any equation between arbitrary functions from an open to its boundary.

## 1. Reduction of a functional on a general domain

Use [the list model](FINITE-COMPANIONS.md#3-the-finite-first-test). An obstruction class is an element of $H'/H_0\subset H_4(C^{(2)})/H_0$. Choose a rational functional on this ambient quotient. Extend it to the four-chains modulo boundaries and the specified relations. Restrict it to simple lists and call the result $f$. It has the sign and diagonal properties of [the second diagonal theorem](SECOND-DIAGONAL.md) and annihilates all interpolating five-list boundaries. Thus on a nonempty open of $i,j,k,p$ we have
$$
          f=U\mathcal L+d^*N+P .                                \tag{1}
$$
Here $0$ is distinguished, $i,j,k$ are the remaining positions, $p$ is the pole sum and $\mathcal L$ is the [pointwise logarithmic period](LOG-PERIODS.md). The sum of the three edge terms is written $d^*N$ with deletion of arms starting at plus, absorbing the overall sign in $N$ if needed. The function on a pair of arms uses their two reciprocal scalar labels up to a common factor. $P$ depends only on the projective class. All scalar representatives are permitted. We may average the three terms for the inversion and permutation symmetries.

We show that on a possibly smaller open $P$ is a sum of a functional on the individual axis periods and a term $d^*N_0$ independent of scalar labels. Indeed $P$ kills alternating boundaries at fixed pole sum on general positions, by (1). We give details because a projective filling without attention to domains might use triangles outside the given open.

Use $I,J,\Pi,L,U_+,V_-,d_U,d_V$ of [the projective calculation](PROJECTIVE-PERIODS.md#3-two-contractions), writing $U_+,V_-$ for the two eigenspaces of $J$ to prevent confusion with the functional $U$. Extend $P$ by zero off an invariant open of general triangles, respecting the companion and inversion signs. It then satisfies $P=P\Pi$. Whenever we use the identity $P d=0$, all the deletion faces in that application must be in the given open. Put $v_y=X_y-t_{-y}X_{-y}$. Take a fixed general auxiliary point $a$ and the element
$$
 u=\tfrac12\big((1-t_{-a})(X_a+t_{-a}X_{-a})+
                              X_{2a}+t_{-2a}X_{-2a}\big).
$$
Thus $Ju=u$, $d_U u=1$ and $d_V u=0$.

For a general triangle $z=\Pi(t_p X_i\wedge X_j\wedge X_k)$ apply the boundary identity to $u\wedge z$. The part with the wrong $J$ sign disappears. This gives
$$
                 P(z)=P(u\wedge d_U z).
$$
For each general $r$ consider the scalar function
$$
       B_r(p,y)=P(u\wedge t_p (1+J)X_r/2\wedge v_y).
$$
Apply the boundary identity to $u\wedge t_p(1+J)X_r/2\wedge v_y\wedge v_z$. Only contraction in the last two factors survives the $J$ projection, giving $D_z B_r(p,y)=D_y B_r(p,z)$ where $D_z g(p)=g(p)-g(p-z)$. The parameters in all these identities can be general simultaneously. In the first identity vary $a,p,i,j,k$ and in the second vary $a,p,r,y,z$. Each deletion face uses a signed choice of three different variables for the three positions, possibly with $2a$ in place of $a$, and the pole sum is $\pm p$ plus an integral sum of the variables. Each such face map is dominant. A single general $a$ leaves a dense open in the other variables.

Apply [integration on an open](IDENTIFY-PERIOD.md#1-integrating-a-difference-equation-on-an-open) with auxiliary parameter $r$. Thus
$$
               B_r(p,y)=g_r(p)-g_r(p-y)+c_r(y)
$$
on a joint open. In $d_U z\in U_+\wedge V_-$ expand the first factor in the free basis and then project it by $(1+J)/2$. The second is written in $v_y$ using the negative projector. The resulting terms all belong to this integration open for general input, since they retain two independently variable positions and the independent pole coordinate. One can choose one of each pair $y,-y$ in this expansion, or simply use both with half weights. For precision, using the free basis of $L$ in the second factor and applying $(1-J)/2$ gives $v_y/2$. Apply the displayed identity term by term. The difference terms factor through $d_Vd_U z$ and the constants through $\epsilon d_U z$, since the expansion on each factor is fixed and linear. For the first assertion the first factor is expanded in the free basis before projection, while $d_V v_y=1-t_{-y}$. The sign of this contraction in the second slot is common to all terms. Equivalently a finite combination of these $d_U z$ with both images zero evaluates to zero.

By [the contraction identities](PROJECTIVE-PERIODS.md#3-two-contractions) these two maps are respectively the individual axis periods and ordinary deletion, up to fixed projections and nonzero factors. Factor linearly on their combined image and extend to the direct sum. Absorb the ordinary part into $N$, averaging to maintain oddness. Thus (1) becomes
$$
                 f=U\mathcal L+d^*N+A\,\mathcal A                 \tag{2}
$$
where $\mathcal A$ denotes the axis period and $A$ a functional on its symbol space. Each axis term respects the diagonal relation. Indeed the contributions based at $0,i$ cancel under the transposition of these two points, because $[-i;p-i-j]=[i;p-j]$ by [the two sign relations](PROJECTIVE-PERIODS.md#2-axis-periods-including-points-of-order-two). The same holds for all six pairs.

## 2. Deletion modulo the diagonal relation

There is a subtlety in (2). Deletion of a lift of a cycle to distinguished chains might be diagonal instead of zero. We handle it on the ordinary, unrestricted label complex.

Write $A_n$ for alternating unmarked lists of $n$ positions with arbitrary distinct scalar labels, and $M_n$ for lists with a distinguished entry and no diagonal relation. Write $\Delta$ for summation over the distinguished position. Use simple lists. Take the translation and affine label coinvariants and odd inversion as in [the finite companion calculation](FINITE-COMPANIONS.md#4-homology-with-unrestricted-labels). Define the ordinary triple functional $W=N\Delta$. By diagonal compatibility of every other term in (2), $W$ kills the ordinary deletion of four-lists for general positions and general projective scalar ratio. To use all four choices of distinguished entry take the intersection of the four opens and their permutations. The changes of distinguished coordinates and of pole parameters are invertible. Passing from positions and a pole sum to projective scalar data gives an open after excluding the images of the bad locus under the generically finite two-choice correspondence.

In fact for general positions this vanishing holds for **all** distinct scalar labels. Cone a given four-list with a new position and scalar value. After choosing the new position generally, the four other facets have suitable positions. Their projective ratios vary nontrivially with the new scalar, because the other three labels of each facet are distinct. Choose that scalar generally. The double deletion identity proves the assertion. This argument requires $N$ on all allowed triples of labels at suitable positions. This holds by §1 and [the construction of the edge functions](SECOND-DIAGONAL.md#1-the-alternating-defect-in-ordinary-labels): every nonzero unequal pair can be completed using a general third value.

We spell out the restriction to opens in ordinary list homology. Choose nonempty invariant opens $O_n$ of ordered positions for $1\le n\le4$ closed under taking the prescribed faces, so that $O_3$ supports $W$ and $O_4$ supports its cocycle identity for all scalar labels. We can insist that every tuple in $O_n$, $n<4$, admits a dense open of extensions to $O_{n+1}$. In detail, begin by imposing the conditions and all their face conditions in degree four and taking the permutation, translation and inversion stable open. Take the projections successively to lower degrees, intersecting over orderings. These are nonempty opens by openness of projection and irreducibility. They contain every face in the previous degree, and $O_1=E$ by invariance. The spaces $A_n^O$ allow all distinct labels on these positions.

The inclusion $A^O\to A$ induces an isomorphism on degree-three rational homology after coinvariants and odd inversion. Indeed before coinvariants a finite cycle in degrees at most three can be coned to one common fresh position and one common fresh label. For the augmentation in degree one use the same coning on differences. For
$$
          G=T\times\operatorname{Aff}_1(k),\qquad
          I_0=\ker(A_1\longrightarrow\mathbb Q)
$$
the complexes starting with $A_2^O$ and $A_2$ are therefore projective resolutions of the same $I_0$ through the terms needed for $H_1(G,I_0)$. Projectivity follows as in the unrestricted calculation from finite stabilizers with orientation signs. The inclusion lifts the identity. It thus induces an isomorphism by comparison of resolutions, compatible with inversion. There is no need to specify open conditions in degrees above four.

Now consider any finite linear combination $Z$ of simple four-lists in the domain of (2) with positions in $O_4$. Suppose it is a cycle modulo the diagonal, its axis period is zero, and $\mathcal L(Z)=0$. Lift to $M_4$ with the same support. Deletion is $\Delta B$ for an ordinary triple cycle $B$ supported on $O_3$, because $\Delta$ has a degreewise equivariant retraction by averaging the position coefficients. By the [mixed tensor computation](FINITE-COMPANIONS.md#4-homology-with-unrestricted-labels), $Z$ bounds in the unrestricted complex. Indeed the additive projection of $\mathcal L$ is $-6$ times the mixed tensor by [the normalization calculation](LOG-PERIODS.md#5-removing-the-additive-component). The unrestricted computation uses the same result for simple lists: the distinguished resolution with simple labels has the identical augmentation, free stabilizer action in positive list sizes after normalization, and fresh cones. Alternatively the inclusion in the unrestricted complex with derivatives gives the same connecting class in ordinary homology, where repetitions away from the distinguished quotient vanish.

Thus $B$ bounds in the full ordinary complex by the connecting map, and by the preceding isomorphism it bounds in $A^O$. It follows that $W(B)=0$. Evaluating (2) on $Z$ gives $f(Z)=0$. In particular on the whole space of cycles on this domain with zero axis period, $f$ factors linearly through $\mathcal L$. Extend the factor to a functional on $D\otimes V$ in the [notation of the pointwise period](LOG-PERIODS.md). Write it as $e_r\otimes\gamma\mapsto F(r)(\gamma)$ with $F:T\to\operatorname{Hom}(k^\times,\mathbb Q)$ odd.

## 3. Generic stars really are available

A general ordered pair of complete cubic fibres with marks has dimension four modulo translation. Its data are two independent ordered triples of points with one sum equality, modulo one common translation. Disjointness is an open condition. Two such fibres determine their base-point-free pencil. Choosing a third fibre generally shows that forgetting any one fibre from the space of general complete triples is dominant onto this pair space. All reorderings of the entries give the same conclusion, or one can use the finite ordering cover of the pair space, which is irreducible by the linear presentation. The [moving theorem](mixed-paper/open.tex) therefore lets us require any finite collection of general pair conditions at all switch images.

We detail the passage to lists. Start with a cycle of complete triples in this open. Use the [finite switch lift](QUARTIC-SWITCH.md#5-an-explicit-projection-on-triples) to write $b=\delta h$. All terms of $w=\rho h$ have general complete pairs with arbitrary markings in the stated sense. Use [the marked-pair reduction](MARKED-PAIRS.md#4-splitting-the-error-with-zero-residual-totals). Each individual one-mark change $B_U(a,b;c)$ uses independent data
$$
                       U=[u]+[v],\quad a,b,c
$$
modulo simultaneous translation, subject to open exclusions. The remaining entry of the first row is $a+b+c-u-v$. All choices of which point is marked are invertible permutations of the full data. Forgetting another point of the second row to form an ordered residual pair is dominant onto the space of two general pairs modulo translation.

For the symmetric corrections use the [twelve-rectangle construction](MARKED-PAIRS.md#42-twelve-rectangles-suffice). A residual pair in those coordinates has three free parameters $(t,a,b)$. The extra point $u$ is free. The first two triangle fillings use respectively
$$
                 (t,a,b,t-u),\qquad (u,a,b,u-t).
$$
Both are invertible changes of the four parameters. The second comparison with parameters $-t,-a,-b,u-a-b$ is also invertible. On any such triangle the fourth value is forced by the sum of all four being three times the first parameter. Each permutation used for a rectangle therefore preserves generality. The resulting two complete rows in the displayed construction have a general common sum and general point data modulo translation. Indeed the first entry in the first row is zero and the first in the second row is the first parameter, with all other points recovered linearly from the triangle or conversely. This proves generality for each introduced one-mark change, including the exchanges.

After these changes the ordered residual totals vanish. Use the [two cones giving stars](MARKED-PAIRS.md#5-all-remaining-errors-are-sums-of-stars). Choosing the first auxiliary point $t$ gives stars $E_U(a,b,t;c)$. These specify four positions $a,b,t,c$ and pole sum $u+v$, up to translation. This is a dominant map to the four parameters in (2). The possible signed reflections fixing $U$ are invertible changes of the data. In the second cone the stars have the form $E_U(a,b,s;t)$ where $a,b$ are an old residual pair and $t,s$ are fresh. Again the map to positions and pole sum is dominant. No averaging or cancellation needs an extra coincidence between entries of a single star. At any use of a fresh point one takes a common choice for the finitely many requirements using it.

It follows by pulling the specified opens back through these finitely many maps and projecting the fresh variables that one fixed nonempty open of initial triples suffices. This argument imposes conditions on each individual term, without requiring the initial triples to be independent of one another. It applies as well to any sum of symmetric rectangles with zero combined residual image whose individual complete pairs are general. In both cases the star chains are cycles after forgetting the pole pair and imposing the diagonal. Their axis periods vanish by the [axis calculation](PRIVATE-POINTS.md#1-the-period-at-a-distinct-pair), since the marked image is $\rho h$ or zero. The order-two convention is that of [the projective proof](PROJECTIVE-PERIODS.md#2-axis-periods-including-points-of-order-two). We may exclude order-two differences on the individual general stars.

## 4. Testing the factor on general rectangles

Since $f$ kills $H_0$, the functional $F$ of §2 annihilates the period of every rectangle cycle admitted by §3. Only general such cycles will be used. We show $F$ vanishes for general arguments.

First take the alternating four-triangle combination of [the pointwise calculation](LOG-PERIODS.md#3-a-four-triangle-relation). Every constituent triangle with parameter $t$ and entries $x_i,x_j,x_k$ is general for general $(t,x_1,x_2,x_3,x_4)$. Its complete pairs are general by the invertible change to the three parameters $a=t-x_i,b=t-x_j,c=t-x_k$ and the fourth determined by their sum. Consequently equation (5) there holds upon evaluation by $F$ on a common nonempty open. The change to $u,z_1,z_2,z_3$ and $t=u\pm v$ is dominant for each choice of sign: the sum of the four $x_i$ and their first three pair sums determine the $x_i$ up to finite division choices. Thus equation (6) there holds for general $u,z,z',w,w',v$, using the common auxiliary third argument as in that proof. More precisely, we may impose the required opens on **all** choices in the finite isogeny fibre, by removing the image of the exceptional locus. The evaluated expression depends only on the indicated pair sums and $2u$, regardless of the choice of half. The sigma calculation uses lifts chosen additively for each application.

For general $u,z,z',w,w'$ the equation holds for all but finitely many $v$. The [two-ratio argument](LOG-PERIODS.md#4-separating-a-point-coordinate-and-a-multiplicative-class) applies with exactly these quantifiers. It gives
$$
      F(u+z)+F(u-z)=F(u+z')+F(u-z')
$$
on an open of triples. Equivalently $F(r)+F(s)$ depends only on $r+s$ for general $r,s$. To see this without selecting halves uniformly, for general $u$ the expression is constant on an open in $z$. The two choices of $(r,s)$ with the same sum and varying difference are thus compared on a dense open in the three free variables, since the finite map from $(u,z,z')$ is dominant.

Here is the extension of this general equation that is needed. It gives $F(y+h)-F(y)=A(h)$ for general $h,y$ by comparing two pairs with equal sum. For a general $h$ the constant is well defined by using an intermediate general $y$ for any two tested values. Composing differences gives $A(h+k)=A(h)+A(k)$ generally. For arbitrary $r$ define $\bar A(r)=A(h+r)-A(h)$ with $h$ general. This value is independent of general $h$ even at a fixed exceptional $r$: compare $h,h'$ using
$$
       A(h+r)+A(h')=A(h+h'+r)=A(h)+A(h'+r)
$$
at general $h,h'$. Both pairs used are general since translation by a fixed $r$ is invertible. A common intermediate choice gives the well-defined value on a dense open of $h$. Successive increments at a general $h$ now prove additivity for arbitrary $r,s$. The extension agrees with $A$ generally, so $F-\bar A$ is constant generally and zero there by oddness.

Next take the [three-step comparison loop](FINITE-LIFT.md#1-a-loop-with-arbitrary-evaluation-points). At general parameters $(t,u,v,a,b)$ all complete pairs are general by the invertible changes of §3. In the expanded answer every point argument of the evaluated period is a nonconstant integral linear form, or identically zero. This also follows before collecting from [the ordered evaluation](LOG-PERIODS.md#2-evaluation-on-ordered-markings), since each complete pair is general and its individual marked differences vary. Thus we can evaluate using $\bar A$ in place of $F$. It follows from [the loop identity](LOG-PERIODS.md#5-removing-the-additive-component) that this linear functional on the mixed tensor kills the loop evaluations on a nonempty open.

For a general nontorsion $t$, choose distinct torsion $u,v$ in the nonempty open of pairs leaving a nonempty open of $a,b$. This uses the Zariski density of torsion pairs. The loop gives $-6t\otimes[f(a)/f(b)]$ with $f$ a nonconstant function with divisor $[t+u]+[v]-[t+v]-[u]$ as in [the prescribed-scalar calculation](FINITE-LIFT.md#2-prescribing-a-scalar). At one suitable $b$, varying $a$ generally already supplies a cofinite subset of $k^\times$ and hence spans the entire second factor. Thus $\bar A(t)=0$. This holds for every nontorsion point in an open, and torsion maps to zero by additivity. Differences of points in that open exhaust $T$. Therefore $\bar A=0$ and $F$ vanishes on a nonempty open of the curve.

## 5. Conclusion of the first test

Return to an arbitrary $b\in K$. The exceptional points of $F$ are finite. The symbols in $\mathcal L$ on a general four-list have point arguments $p$ minus a sum of two positions. Require all these arguments on the stars of §3 to avoid the exceptional points. This is a finite further open condition on individual stars and is met by the same argument. The [moving theorem](mixed-paper/open.tex) replaces $b$ by a cycle supported in the resulting open of complete triples modulo quartics. The image of $b$ in the first test is unchanged by that replacement. For the new representative, (2) and §§2–4 show that the chosen functional annihilates its class.

If a nonzero class of the first test existed, some rational functional on the ambient quotient would detect it. The preceding argument for that very functional is a contradiction. This proves the claimed equality, subject to the written inputs identified at the beginning of the note. All the vector spaces here are algebraic direct sums or quotients of such spaces. Linear separation produces existence of a finite correction, without any effective bound on the number of terms.

The remaining elliptic quotient is therefore the middle homology problem $H/a(N)$ of [the pair complex](PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation), provided the proof above and the inputs withstand review. A nonzero class of a specific chosen lift in $H$ is insufficient since changing the lift can move it by $a(N)$.
