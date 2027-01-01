# A lone pentad

**Claim.** Over any field, a pentad with vanishing deletion in rational alternating projective coinvariants is zero in those coinvariants. Consequently $B_1(q)=0$ in [the notation of the support test](Forest.md). Here is a direct proof.

Each unordered projective orbit contributes a rational line with a choice of orientation, or zero when it has an odd stabilizer. This follows by taking the signed permutation module one orbit at a time. For a quadruple, write its invariant as the image of the fourth entry after sending the first three to $\infty,0,1$. Changing the order by an even permutation gives the three transforms

$$
 r,\quad 1/(1-r),\quad (r-1)/r.
$$

Indeed the Klein four group acts trivially and a three-cycle generates the remaining even transforms. The three odd transforms are $1-r,1/r,r/(r-1)$. Their fixed points off $0,1,\infty$ give exactly the harmonic values $-1,2,1/2$ in characteristic different from two, and none in characteristic two. In characteristic three these values coincide.

Suppose a pentad has zero deletion. Among five signed faces one must be zero, since all nonzero faces must balance in pairs. This already excludes characteristic two. Set aside one harmonic face. Pair the four others with cancelling signs, pairing any remaining harmonic faces together. All harmonic quadruples are projectively equivalent as unordered sets and either permutation parity is possible for them.

Take one pair. Its two faces share a triple that contains the entry omitted by the face set aside. Reorder and normalize the pentad to $(\infty,0,1,u,v)$ with this entry at $\infty$, and with the chosen pair obtained by omitting $u$ and $v$. Reordering multiplies the whole signed boundary by the same sign after matching the induced face orders. The two faces now occur with opposite deletion signs. Thus $u$ and $v$ differ by an even transform. Since they are distinct, after swapping them if necessary, $v=(u-1)/u$.

The two faces omitting $0$ and $1$ also have opposite deletion signs. Their invariants in some order are

$$
 x=v/u=(u-1)/u^2,\qquad y=(v-1)/(u-1)=-1/(u(u-1)).
$$

The equality $x=y$ would give $u^2-u+1=0$ and $v=u$. Clearing denominators, $x=1/(1-y)$ gives $u^2+1=0$, and $x=(y-1)/y$ gives $u^4-u^3+u^2-u+1=0$. In the first case $v=1+u$, and $t\mapsto ut+1$ fixes infinity and cycles $0,1,1+u,u$, an odd permutation.

In the second case put $s=u+1/u$, so $s^2-s-1=0$. The harmonic face $(0,1,u,v)$ has invariant $u(v-1)/(v(u-1))=-1/(s-2)$, forcing $s\in\{3,3/2,0\}$. Substitution gives respectively $5,-1/4,-1$. Only characteristic five with $s=3$ remains. Then $(u+1)^2=0$, so $u=-1$ and $v=2$. This pentad is the complement of one point of $\mathbb P^1(\mathbb F_5)$. Send the missing point to infinity over $\mathbb F_5$. Multiplication by $2$ on the five remaining points is a four-cycle with one fixed point. This proves the claim in all cases.
