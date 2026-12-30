# Tests with genuinely elliptic fixed faces

29 December 2026 · Research proof for review · [Two-letter theorem](UNPAIRED.md) · [Elliptic packets](elliptic_packets.py) · [Joint routing](unpaired_faces.py) · [Torus triangles](torus_triangles.py)

We give three tests of the [two-letter reduction](UNPAIRED.md). The first has a nonzero four-boundary in the fixed frame. The next two impose different auxiliary choices on adjacent pieces of ordinary fixed boundaries. The last section checks a different filling of the diagonal torus, starting from the 1,944 projective charts of the supplied brief. All claims of minimality or failure refer to specified matrices over the rationals.

## 1. A fixed torus with twelve unpaired orbits

Let $E$ be $y^2=x^3-x+1$ over $k=\overline{\mathbb Q}$ and $F=k(E)$. Take
$$
      (s_1,s_2,s_3,s_4)=(x+3,y+5,x+7,y+11),\qquad S_A=\prod_{i\in A}s_i.
$$
Write $P(i_1,\ldots,i_j)$ for the ordered list $1,s_{i_1},s_{i_1}s_{i_2},\ldots,S_{\{i_1,\ldots,i_j\}}$. Use the actual fixed points, before any projective identification. Set
$$
          a=\sum_{\pi\in S_4}\operatorname{sgn}(\pi)P(\pi),\qquad c=da.
$$
The 72 interior deletion terms cancel in pairs by adjacent transpositions. The 48 endpoint terms are all different in this frame, and the two ends of the resulting chain are identified only after allowing changes of frame. In the fixed projective quotient the 24 five-lists have twelve orbits. Reversing the permutation corresponds to $z\mapsto S_{\{1,2,3,4\}}/z$ followed by reversing the five entries. Both reversals have positive sign. Thus each of the twelve coefficients is $2$ or $-2$. There are no other identifications or odd stabilizers by §3. No opposite orbits are available for the paired bypass.

**Every one of these orbits has field of ratios $F$.** For disjoint nonempty subsets $A,B$ there is no point at which $S_A=S_B=1$. The script checks this for all 25 unordered choices. For $S_A-1=a_A(x)+b_A(x)y$ take the norm $a_A^2-(x^3-x+1)b_A^2$. Its degree is the pole order of $S_A$ at infinity, namely $d_A=\sum_{i\in A}d_i$ with $d_i$ equal to $2,3,2,3$. This also follows from the degrees of the two polynomial terms, of opposite parity when both are nonzero. The reductions retain the degrees and each tested pair of norms is coprime. This proves the claimed disjointness in characteristic zero.

After rescaling, each four-face is $(1,A,AB,ABC)$ with $A,B,C$ products over three disjoint nonempty blocks. Its ratio is
$$
                     \frac{(BC-1)(AB-1)}{(ABC-1)(B-1)} .
$$
No zero of a numerator factor cancels a denominator zero by disjointness. The pole orders of the products at infinity agree. Hence the degree of the ratio is $d_A+2d_B+d_C$. For an ordering with degrees $(i,j,h,l)$ the five degrees, by omission, are
$$
  j+2h+l,\quad i+j+2h+l,\quad i+2j+2h+l,\quad
      i+2j+h+l,\quad i+2j+h.
$$
Successive differences recover $i,j,-h,-l$. The common divisor of the degrees is therefore one. The index of the joint field of ratios in $F$ divides every one of them. This proves the assertion. A purely transcendental overfield of this joint field over $k$ cannot exist, since restricting a dominant rational map to a suitable line would give a nonconstant rational map from a projective line to $E$.

**The two-letter filling.** Let $g_i$ act by $z\mapsto s_i z$ and set
$$
  w_i=\sum_{\pi(1)=i}\operatorname{sgn}(\pi)P(\pi(2),\pi(3),\pi(4)).
$$
Then $c=\sum_i(g_i-1)w_i$ by grouping the endpoints. In the last-end terms, moving the missing index from last to first contributes a minus sign. The $w_i$ are not individually closed. For either $p=0$ or $p=\infty$ put $b_i=d[p,w_i]$. Each $b_i$ is closed, and
$$
        \sum_i(g_i-1)b_i=d[p,c]=c
$$
because all $g_i$ fix $p$. With independent $u,v$ the actual six-chain is
$$
                   \sum_i\big([b_i,u,v]-[b_i,u/s_i,v]\big).           \tag{1}
$$
In mixed lists with a single moving coordinate $u/s_i$ put it back to $u$ by multiplying **all** entries by $s_i$. Its boundary is $[c,u]$ by (3) of the [two-letter note](UNPAIRED.md#1-statement). No fixed five-list or one-variable six-list occurs in (1). In particular all columns satisfy the rational patch test.

**Exact support calculation.** Each $b_i$ has 18 terms. The common-label part of (1) has 48 terms after cancellation. Thus for either choice we have 120 columns, 384 rows and 336 rows off the prescribed support. The combined menu has 192 columns and 564 rows. Use the same 564 rows for all restrictions below, including zero rows. The number in the second rank column is the rank on the 516 rows outside the target.

| Available columns | Count | Rank | Outside rank | Result |
|---|---:|---:|---:|---|
| First choice minus its last term | 119 | 119 | 119 | Separator on 11 rows |
| First choice | 120 | 120 | 119 | Unique |
| Second choice | 120 | 120 | 119 | Unique |
| All except the common terms | 144 | 143 | 143 | Separator on one row |
| One common term deleted | 191 | 190 | 190 | Separator on one row |
| One private term deleted from each | 190 | 190 | 190 | Separator on 19 rows |
| One private term deleted from the first | 191 | 191 | 190 | Unique |
| Both | 192 | 191 | 190 | Affine line |

The difference of the two solutions spans the kernel by the last rank. They agree on the 48 common terms. The remaining 72 terms on each side are disjoint, with nonzero coefficients. Every solution other than the two given has support 192. The exact minimum **in this combined menu** is 120, attained twice. The count is for labelled lists. The orientations and uniqueness of their rows are checked in §3. Each of the two solutions gives 3,600 signed triangles before combining. The Laurent expansion of the boundary has 4,320 nonzero exterior coordinates in the formal calculation described there.

## 2. Two hub restrictions on ordinary boundaries

Return to $E$ and let $\beta(\lambda)=(\infty,0,1,x,y,p_\lambda)$ with $p_\lambda=x^2+\lambda$. Take either $a=d\beta(3)$ or $a=d\beta(3)-d\beta(5)$ and cancel the common five-face in the latter. Write the signed terms of $a$ as $\epsilon_j\alpha_j$ and take $b_j=\epsilon_j d\alpha_j$. There are six and ten terms, respectively. All fixed five-list orbits are distinct in each case. We have $\sum b_j=0$ in free chains by double deletion. The test target is
$$
            \sum_j[b_j,u+\sigma_j],\qquad \sigma_j=1009j^2+37j,
$$
where $j$ starts at one, in order of increasing $\lambda$ and then increasing omitted position. This is a single-index cycle, since the shifts are projectivities. In the common identity frame the fixed points of each summand are translated by $-\sigma_j$.

Here five of the six, or eight of the ten, fixed five-lists are prohibited as pure patches. For $\lambda=3,5$ the following checks show why. Number positions from zero.

* Omitting $\infty$ leaves, among others, the ratios $x(p_\lambda-1)/(p_\lambda(x-1))$ and $y(p_\lambda-1)/(p_\lambda(y-1))$. They have degrees six and seven. Numerator and denominator have equal pole order at infinity. Possible common affine zeros would require respectively $x=0,p_\lambda=0$ or $x=1,p_\lambda=1$, and $y=0,p_\lambda=0$ or $y=1,p_\lambda=1$. None occurs for the chosen parameters.
* Omitting zero gives $(y-1)/(x-1)$ of degree two, with poles at infinity and $(1,-1)$. The second ratio $(p_\lambda-1)/(x-1)$ takes different values at $(0,1)$ and $(-1,1)$, the two zeros of the first ratio. The difference excludes a rational expression in the first, so together they generate $F$.
* Omitting one gives $y/x,p_\lambda/x$ of degrees three and four. Omitting $x$ gives $y,p_\lambda$ of degrees three and four. Omitting $p_\lambda$ gives $x,y$. The coprime degree test applies in each case.
* Omitting $y$ gives exactly $k(x)$, since $x$ itself remains a normalized coordinate.

Use (7) of the [joint move](UNPAIRED.md#5-joint-moves-and-avoidance). In the first example the first three omissions go to $v$ and the other three to $w$. In the second the first two omissions of each six-list go to $v$, the other three to $w$. The bridge $r$ has nine and twelve four-lists respectively. In the second case every term of $r$ contains an auxiliary point. It never uses the common original pentad as a cap.

| Inputs | Rows in target | Other rows | Columns | Outside rank | Dimension attained | Triangles |
|---|---:|---:|---:|---:|---:|---:|
| Six | 30 | 102 | 39 | 38 | 1 | 1,170 |
| Ten | 50 | 161 | 62 | 61 | 1 | 1,860 |

Both column families are independent. In each problem remove all bridge terms, or just the last one. The outside rank becomes the whole column count. Even the one direction disappears. A short separator adds the row $[Q,u+\sigma_j]$ of the spoke at $v$ for the last missing bridge quadruple $Q$ and the row $[Q,v]$. It vanishes on the retained columns and pairs to $\pm1$ with the target. Each required interior row still occurs in a column. The full reduction against the span of the individual packets hits no packet separately. It hits their indicated sum.

## 3. What the specializations and expansions prove

We record positive equalities by permutation identities, cancellation, or simultaneous scalings using the field functions themselves. For **inequalities** specialize the integer data at
$$
   p=1\,000\,009\,183,\quad x=85\,469\,387,\quad y=2,\quad
      u=4\,351\,753,\quad v=78\,123\,965,\quad w=992\,840\,283.
$$
The programs check primality by trial division, the curve equation and the needed distinctness. For each five-list they record the pair of normalized remaining coordinates under all 120 permutations, using determinants at infinity. All 120 pairs on each list are different. The sets are disjoint between claimed distinct orbits. This test excludes equivalence even over an extension by the uniqueness of a projectivity on three ordered points. An equality in characteristic zero between these rational expressions would specialize to equality wherever the indicated denominators remain nonzero. The same test does not infer a positive identity in characteristic zero from modular agreement.

Each construction holds on a nonempty Zariski open of the indicated parameters. In §1 vary the four additive constants and impose coprimality of the finitely many norms, the nonzero cross-ratio denominators and the inequalities of normalized pairs. The witnesses above prove nonemptiness. In §2 one can vary $\lambda,\mu$ and the shifts. For the degree tests avoid $0,1,2$ and the roots of $\lambda(\lambda+1)^2+1$ and likewise for $\mu$, and keep the two values distinct when both occur. Avoid the finitely many coincidences of normalized pairs by imposing their nonidentity in the function field. An identity of rational functions on $E$ after adjoining any independent letters is a finite list of polynomial equations on the parameters after clearing denominators and reducing by $y^2=x^3-x+1$. The formal chain formulas are valid also at exceptional values as long as each individual column remains defined and admissible. No lower bound from the matrices is carried over to a specialization with additional identifications.

For the comparison to stars in §2 expand each $[R]$ and $[1-R]$ in the free rational space on unordered pairs of point names by its signed determinant formula. For §1 one must also respect scaling. For monomial exponents $\alpha<\beta$ use the formal symbols of $\alpha$ and $1-z^{\beta-\alpha}$ in the factorization
$$
             z^\alpha-z^\beta=z^\alpha(1-z^{\beta-\alpha}).
$$
The order is lexicographic on the exponents of $s_1,\ldots,s_4,u,v$. Brackets at zero and infinity are treated separately. The tag of a word in §1 subtracts the first nonzero finite exponent vector from all such vectors, recording zero and infinity separately. This identifies the simultaneous scaling on the single-index faces. Both expansions verify every five-term sum inside the prescribed six-lists and every coefficient of the entire boundary of (6). A specialization of the formal symbols to actual functions preserves the identities. The verification needs no assertion of linear independence of those functions. The five-list ranks are computed **before** applying the star map.

## 4. A separate torus test on the original labels

Use instead $F=k(s_1,\ldots,s_4)$ with independent parameters. The bar class is the alternating sum over the 24 orders of the four diagonal maps $z\mapsto s_i z$. The [projective-patch calculation](PROJECTIVE-PATCHES.md) detects its nonzero source and its zero image in the full cover. This test realizes the latter on the 1,944 charts of the periodic grid of side three, as proposed on pp. 4–6 of the brief.

For each origin $x\in\{0,1,2\}^4$ and permutation of increments, list the five successive lattice positions $a$ and attach
$$
                  z_a=s^{\lfloor a/3\rfloor}t_{a\bmod 3}.
$$
Both operators act coordinatewise. Sort by independent index, including the sign of the sorting permutation in addition to the sign of the increments. All 4,860 face pairs have opposite signs. The common scaling on each pair is checked. There are 4,212 pairs of identical scale, and 162 across each of the four coordinate seams. In normalized bar words an increment survives only on a wrap. Thus exactly 24 words survive with the expected signs.

Choose the common fixed point $\infty$. Let $P_i$ be the field of ratios of chart $i$, $B_i$ the field after adding $\infty$, and $C_T=k(R(\infty,T))$ for a retained triple $T$. For the signed edge from $i$ to $j$ with common ordered face $Q$ and incidence sign $r$, take
$$
 r s_Q\big([P_i,P_j,B_j]-[P_i,B_i,B_j]\big)+
 r\sum_{l=0}^3(-1)^l s_{(\infty,T_l)}[B_i,B_j,C_{T_l}],
 \qquad T_l=Q\setminus l.                                             \tag{2}
$$
In this formula $s_Q$ and $s_{(\infty,T)}$ denote the Steinberg symbols on those words, distinct from the four parameters used in the monomial expansion. Five-term balance on $(\infty,Q)$ identifies $s_Q$ with the alternating sum of the four other symbols. The two prism triangles give the original edge, the negative lifted edge and the two verticals. The four remaining triangles cancel the lifted edge and leave a sum of legs. The verticals vanish by balance at each chart and the legs by double deletion.

The script verifies containment in **each of the three fields** for each symbol used. In a field chart with first three columns $a,b,c$, use the normalized column
$$
                \phi(z)=((z,b)(c,a),(z,a)(c,b)).
$$
The program checks the normalizations and the polynomial identity
$$
           (\phi(z),\phi(w))=(b,a)(c,a)(c,b)(z,w)
$$
on the generic chart with and without infinity. Thus every ratio from a sublist is the indicated rational function of the normalized coordinates. For each occurrence in a triangle, its witness consists of four positions in the chart, and comparison up to **one** common Laurent scaling. The normalized coordinates remaining in $P_i,B_i,C_T$ are respectively two, three and one algebraically independent coordinates by the independent-variable argument in the [two-letter proof](UNPAIRED.md#4-realizing-the-formulas-by-triangles). The membership test is applied to the unexpanded symbol. Individual summands of its exterior expansion need not belong to the same three fields.

For the global boundary calculation use the four monomial generators and the binomials $t_j-s^{a-b}t_i$, $i<j$, from
$$
            s^b t_j-s^a t_i=s^b(t_j-s^{a-b}t_i).
$$
These are distinct Laurent primes up to association, hence have independent classes modulo constants. All 29,160 triangles and 87,480 position witnesses are saved. The computation retains 372,360 exterior rows, 70,800 with nonzero right hand side. Removing the last triangle leaves 15 nonzero differences. Changing the scale on just one point and moving to a chart missing an index both fail the membership test.

There is an exact small solve for this matrix. On a triple $a<b<c$ take the wedge of the two binomial factors for $ac,bc$. In its symbol it has coefficient $\pm1$ and no other triple of $Q$ can use both factors. On each edge take the marker of $T_0$ in $(P_i,P_j)$ and $(P_i,B_j)$ and all four markers in $(B_i,B_j)$. These six rows are private to the edge since the graph is simple. The fields are distinguished by transcendence degree and by the variable indices on which their functions depend. Divide each row by the sign of its marker in the corresponding triple symbol. In the column order of (2) before signing, the equations are
$$
          x_0=r,\qquad -x_0-x_1=0,\qquad
                   (-1)^l x_1+x_{2+l}=0\quad(0\le l\le3).
$$
RE2 solves the common block at $r=1$ and separates the problem with the last column removed. The script checks this matrix on each of the 4,860 edges. Thus the original 29,160 columns are independent, and the complete row check proves existence as well. This gives uniqueness within the specified list of triangles.

## 5. Reproducibility

The input for the proposals is the privately supplied *RE2-Beilinson-Soule-Brief.pdf* (SHA-256 beginning **7fe4e4b7**) and *RE2-Beilinson-Soule-Replay.zip* (**72b3f758**). No private input is needed for these three scripts. The engine is [the integrated revision](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/f90f802c2f7c275b2c979cc412bfe827d7e65563). Follow [the build directions](INTEGRATED.md) and let NATIVE denote the full executable path. Use the Python interpreter for the source adapter, including its dependencies.

~~~sh
python -X utf8 -IB roadmap/elliptic_packets.py --engine ../RE2-76 --native NATIVE --out ../elliptic-packets-2
python -X utf8 -IB roadmap/unpaired_faces.py --engine ../RE2-76 --native NATIVE --out ../unpaired
python -X utf8 -IB roadmap/torus_triangles.py --engine ../RE2-76 --native NATIVE --out ../torus-patches
~~~

Use fresh output directories for production. For the independent review replace the two arguments **--native NATIVE** by **--replay** and use the existing directories under checks. The scripts rebuild the problems, disable the native producers for review, recheck every stored certificate and require the complete files to match. For §1 this is 24 receipts, for §2 another 24, and for §4 four. Mutations of solution coordinates and genuine changes to dual witnesses must fail. Changing just the sign of a one-coordinate separator is a valid rescaling, and is verified as such before corrupting its row.

The independent geometric and coefficient checks are in Python, while [the underlying chain identities](UNPAIRED.md#7-formal-scope-and-provenance) are in Lean. No computation in this note tests generation of the full elliptic quotient.
