# Moving a closed switch lift to a prescribed open

29 December 2026 · Research proof for review · [Pair complex](PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation) · [Earlier rank for the three sums](LOW-SWITCHES.md) · [Moving unmarked triples](GENERIC-TRIPLES.md)

Work over $k=\overline{\mathbb Q}$ with an elliptic curve $E/k$ and rational coefficients. Use the signed finite spaces $S,C,A_3$ of switches, pairs of marked fibres and unmarked triples, respectively. Take simultaneous translation coinvariants and impose odd inversion. Use the maps $\rho:S\to C$, $\delta:S\to A_3$ and the ten-switch quartic lift $\theta$ of [the exact sequence](PAIR-COMPLEX.md). Put $N=\ker\rho\cap\ker\delta$.

**Theorem.** Let $h\in S$ satisfy $\rho h=0$. Fix any nonempty open in the normalized space of switches, and any finite-dimensional subspace $B$ of $E(k)\otimes\mathbb Q$. Then
$$
          h=\theta w+n+h',\qquad n\in N,\qquad \rho h'=0.
$$
Every switch in $h'$ belongs to the prescribed open. At either end, translate the pencil sum to zero. The nine entries span dimension six modulo $B$. The same open conditions can be imposed for every ordering, normalization, reversal, and other marking and switch image in the finite orbit.

For the normalized parameter space one may center the first residual pair and order its two points. The other pairs are arbitrary, disjoint, of mutually distinct sums and disjoint from the first. Include an ordering of the two distinct completions. This is a space of dimension five. The link chart in §1 gives irreducibility on a dense open. A general tuple permits all the indicated finite changes. Equivalently one can prescribe an open of complete triples and mark the three rows. The assertion only concerns each individual switch.

**Consequence.** The second marked test reduces to general switches with arbitrary joint coincidences. In particular it would suffice to prove the following local assertion on some nonempty open for each rational functional $f$ on $A_3$ killing $\delta\theta$. There is a rational functional $g$ on the whole marked-pair space such that
$$
                         f(\delta s)=g(\rho s)                       \tag{1}
$$
for every switch $s$ in the open. Indeed apply the theorem with this open to any closed $h$. Then $f(\delta h)=f(\delta h')=g(\rho h')=0$. Rational separation gives $\delta h\in\operatorname{im}\delta\theta$. Conversely if the second test holds for every $h$, $f\delta$ kills $\ker\rho$ and factors through $\rho$ everywhere. The theorem supplies no $g$ by itself.

## 1. Parameters and generic extensions

Use an algebraically closed extension $\Omega$ of $k$ of infinite transcendence degree. A constant is a point over $k$. All uses of genericity below are over the field of the finite data in use, including $k$, unless other parameters are specified.

Use pairs $U,V,W$ with mutually disjoint supports. Write $p,q,r$ for their sums and $P,Q$ for the pencils at the two distinct completion parameters $m,n$. We have $s=p+q+r=m+n$. Center $U$ at zero by translation, writing $U=[u]+[-u]$. In centered coordinates $p=0$. The axes in its [link](PAIR-LINK.md#2-the-graph-and-the-good-cubes) are
$$
                    a=m-q,\qquad b=n-q,\qquad r=q+a+b .
$$
They are distinct up to sign and off $U$. In the generalized Jacobian $G_U$ of modulus $U$, use $e_x=[x]-[0]$ and $z=e(V)$, the sum on $V$. Then
$$
           e(W)=z+e_a+e_b,\qquad
           P=z+e_a,\qquad Q=z+e_b.                                 \tag{2}
$$
The pencil notation on the right uses the class of any other complete fibre. The group is a surface, an extension of $E$ by the multiplicative group for reduced $U$ and by the additive group for double $U$. For $q\ne0$, $z$ recovers $V$ uniquely. One obtains a chart by varying $u,a,b,z$ freely subject to open exclusions. At reduced $U$ the surface is birational to the space of pairs $V$, so this chart is irreducible. Double $U$ causes no extra component since the two simple roots in the determinant calculation persist under general deformation of the three pairs.

Write $d$ for the transcendence degree of the normalized switch. Ordering the points of a pair and choosing a center involve only finite choices. Thus $d\le5$. An axis at $U$, with its sign disregarded, is attached to two marked rows of the switch. For example $a$ occurs at $(U,V;P)$ and with sign reversed at $(U,W;Q)$. For any row through $U$ the axis is determined by that row. The three pairs have two axes each. Changes of center translate the axis by a point of order dividing two.

In uncentered coordinates the [pentad obtained with a fresh mark](QUARTIC-SWITCH.md#4-extending-a-switch-by-a-fresh-fourth-mark) $t$ has pairs and total
$$
      U,V,W,A=C_P(t),D=C_Q(t),\qquad M=s-t,
$$
where $C_P(t)$ is the fibre through $t$ with one copy of $t$ removed. Their sums are $p,q,r,m-t,n-t$. We may cancel the original switch by adding this quartic. Six of the other switches keep two old pairs and the marked row they give at one end. The other three keep just one old pair. At $U$ the latter is the opposite square in the link prism, obtained by translating the square of (2) along the added axis. The axes are unchanged up to signs and exchange. Conversely every good such prism gives the full pentad by [the link calculation](PAIR-LINK.md#3-quartics-at-the-fixed-pair).

Two dimension tests follow.

- A replacement at a marked row of dimension $e$ has dimension $e+1$. That row determines its pencil, and only the third fibre and its mark are left. The old dimension is at most $e+1$. Call that deletion **active** if equality holds.
- At $U$ put $j=\operatorname{trdeg}_k(u,a,b)$. The opposite square has dimension $\min(j+2,d+1)$. In the centered chart its new even vertex has class $z+e_a-e_t$, up to a change of starting vertex. If $z$ has relative dimension one, translating its curve by the varying $e_t$ gives a dense union on the surface. Otherwise all translates would coincide and their differences would stabilize the curve, whereas sums $e_x+e_y=e_x-e_{-y}$ include an open set. The zero and two dimensional cases follow by translation. Call $U$ a **tied pair** if $d=j+2$.

Neither dimension decreases. In an active replacement the new switch has the same locus up to the permitted choices, since the mark at the missing fibre is a free point of $E$. In a tie at $U$ the even vertex is generic on $G_U$ over the three base parameters, also for the opposite square.

## 2. Removing special pairs and axes

First arrange that no $u$ is constant. Use [the three steps of the link moving lemma](PAIR-LINK.md#7-eliminating-a-finite-list-of-pair-classes), counting occurrences of constant pair classes. Every new pair obtained from a good odd vertex by a generic step has nonconstant difference over the old field. In fact for a fixed pencil $P$ the residual difference of $C_P(t)$ varies with $t$. A constant difference would give a nontrivial translation preserving every fibre, impossible for a map of degree three to the line. In the step with one old pair, translate the entire finite cubical filling twice by fresh axes and correct its boundary by the two prisms, exactly as in [the good-cube proof](PAIR-LINK.md#5-moving-away-from-bad-vertices). A twice translated old vertex now varies on the full surface, since the sum of two fresh directions is generic on it. The intermediate boundary vertices come from good old odd vertices or already allowed old even ones. Hence the same proof avoids all constant classes at once. All summands involving only the distinguished old pair in its link cancel by the link boundary identity. The other terms use only new or already nonconstant classes.

Call a flag consisting of a distinguished pair $U$ and one of its two axes $a$ **bad** if $\operatorname{trdeg}_k(u,a)=1$. We next remove all bad flags. An important point is that in the generic pentad of §1 all the flags at each new pair are good. To see it, the two entries of $A$ have difference $D_P(t)$ up to sign. Each axis there, up to sign and finite choices of halves, is
$$
                    m-p_i-(m-t)/2,\qquad p_i\in\{p,q,r\}.           \tag{3}
$$
Indeed subtract the sum of one other pair and half the sum of $A$ from a completion parameter $M$ minus an omitted sum. If both other sums used are old this gives the negative of (3) for the remaining old index. The case involving $D$ gives (3) directly.

Normalize $m=0$. In particular the expression in (3) has nonzero coefficient on $t$. If it were algebraically dependent over $k$ with $D_P(t)$, the locus of those two coordinates would be a curve over $k$. The ordered residual curve of $P$ would then be a translate of a curve over $k$ by a simultaneous translation on its two entries. Indeed their sum is $-t$, their difference is $D_P(t)$, and after translating the entries by $p_i$ their sum is the negative of twice (3). Taking inverse images under a finite isogeny and choosing an irreducible component preserves definition over the algebraically closed field $k$.

That translated component determines the translated pencil, including its sum $3p_i$. For a noncyclic pencil it is the full irreducible correspondence, and the two partners of a general point determine its fibre. In the cyclic case a component gives one generator and its square gives the other partner. This reconstruction also gives a pencil over $k$, for example by taking the span of two general reconstructed fibres. Consequently $p_i$ is constant, and so is the old pair in the fibre of $-p_i$. This contradicts the preceding move. The same proof applies to $D$.

At old pairs in a replacement with two old pairs, only the old flags of the retained row can be bad. The other axis depends with coefficient one up to sign on $t$. At a single retained old pair the two flags are exactly the old ones. Thus every new switch has at most two bad flags. If two survive, they belong to the same pair or are the two flags at the ends of one marked row.

**Two flags at opposite ends of a row.** After removing terms with more than two bad flags, group these switches by the indicated actual row. The row forces its two bad flags in every switch meeting it. It is the only such row in each switch, since at two different pairs each chosen axis occurs at just one of the two ends of their common residual edge. Transport to a representative and average with signs over the finite stabilizer. The row coefficients sum to zero. Extend each switch with one common generic mark at its pencil. The terms keeping that row are identical up to the incidence signs and cancel. Every other term has fewer bad flags. Two bad flags at different pairs without a common row are removed by one generic extension each.

**Two at the same pair.** In the link of $U$, translate the square to its inversion by six successive prisms. As in [the inversion construction](FRESH-LABELS.md#4-translating-a-link-square-to-its-inversion), the required even translation is $-e(V)-e(W)$. We can choose six directions so that every three are jointly generic over the old data. Indeed the degree-six series with prescribed restriction at $U$ is a projective space of dimension four, with the nonzero restriction imposed as an open condition. After prescribing any three points off $U$ the remaining degree-three series has dimension one by Riemann--Roch and the surjectivity of restriction. Thus an ordered generic divisor has the claimed property by the dimension bound, for every three indices. All choices of signs of directions used to reverse a prism preserve genericity.

Read the first three steps forward and the last three backward from the inverted square. At each step the new direction is generic over the incoming data in that order. The opposite square retains the two bad flags at $U$. Every other term has at most one by the preceding calculation. The opposite squares telescope by the cubical boundary signs. Inversion in this link negates the switch in the signed quotient. Hence the prism sum removes twice the input up to sign, and we divide by two. This move uses no marked-row cancellation.

**One flag.** Fix the unique bad flag, centering $U$ and calling the specified axis $b$. Group over its orbit and average over the finite stabilizer of $U$ with signs. An edge in the link parallel to $b$ recovers this occurrence, since every switch meeting the corresponding marked row at this axis contains the flag. Thus the original squares have zero combined boundary on those edges. We spell out the filling since it is important to keep the other flags good.

Use positions $z$ of an oriented edge $z\to z+h_b$ in $G_U\times\mathbb Z/2$, where $h_b=(e_b,1)$. The link square of axes $a,b$ is represented by a step $z\to z+h_a$ in the position graph. Its two sides parallel to $b$ give the graph differential. Inversion acts as $-J$ where $Jz=-z-h_b$ and $J$ negates the step label. This follows by reversing the $b$ direction after inversion. Hence the input is a $J$-invariant graph cycle. For $b=-b$ use the literal lift $(1-T_{h_b})/2$ of the oriented position quotient, where $T$ means translation. This is a section because translation by $h_b$ has order two and acts by minus one in the quotient. It commutes with the graph differential and inversion. These are the [parallel-edge conventions](PRISM-DESCENT.md#2-a-graph-of-parallel-edges).

Allow all positions temporarily. Write the graph cycle as a rational combination of closed walks. For each walk $\gamma$ starting at $z$ join $z$ to $Jz$ by seven new steps with each direction generic over the old data, one free step and six as above. Commute the steps of $J\gamma$ past that path, cancel it with its reverse, then commute each opposite step back to cancel the corresponding original step. This fills $\gamma+J\gamma$ by commutation squares. Equal directions need no commutation and opposite steps cancel. All steps are good axes relative to $U$, including the old steps because the bad flag was unique. Average using $J$.

Translate the finite filling twice by fresh axes as in the first paragraph of this section, correcting its old boundary twice by prisms. Append $b$ as the last direction of each graph square to get a link cube, and use the whole corresponding quartic. In each prism correction the generic-extension argument applies to the starting square. All surviving terms outside the four faces through $b$ have good flags. For a twice translated graph square the base is generic on $G_U$ over the old axes and $U$, in its designated parity. All four other pair classes are translates of this generic point by fixed group elements. Their ordinary sums have the form $Q+c_i$, where $Q$ is generic on $E$ and $c_i$ are fixed over those parameters. Each such pair has freely varying difference over $Q$. The pentad total has the form $2Q+c$. Each axis at one of the four pairs is the total minus two distinct other sums and half the sum of that pair. The coefficient on $Q$ is $1/2$ or $-1/2$ according as one or neither of the subtracted sums belongs to $U$. Thus all those flags are good. The other two link faces at $U$ have the two good graph axes. The four faces through $b$ in each cube give exactly the graph differential and cancel in the full sum except for the given block. This proves that the block can be removed entirely.

At the end of §2 all six occurrences in every remaining switch have $\operatorname{trdeg}_k(u,a)=2$ in their respective coordinates. Generic extensions preserve this property. So do inversion prisms read from both ends as above.

## 3. Simultaneous dimension equalities

We continue to impose the condition just obtained. Use the least $d<5$ among terms in the current chain. A tied pair $U$ forces $d=4$ and $j=2$ by §1. The locus of its two axes and $u$ has dimension two. Put
$$
                  \alpha=(q-r)/2,\qquad \beta=(m-n)/2 .
$$
They are signed halves of the sum and difference of the axes. Either may be constant. The following rules determine the order of the moves.

**Two tied pairs.** At the other pair $V$, its class and the difference of the two remaining sums encode, up to finite choices, the difference within $V$ and $r=q+a+b$. These are independent over $u,a,b$, since $z$ in (2) is generic on the surface. The two axes at $V$ also recover the difference $m-n$. Thus a tie at $V$ forces $\beta$ constant. Conversely if $d=4$ and $m-n$ is constant then every pair is tied, by the dimension bounds. No row is active in that case, since a fixed row at $m$ and the constant difference determine $n$, hence the switch. Indeed the third pair is the residual pair at the missing mark $p+q-n$ in the pencil at $m$ when the first two pairs are retained.

**Active rows at a tied pair.** Neither deletion retaining $U$ at either end can be active. It retains $u$, one axis and a generic even vertex over them. This gives dimension four. We claim the deletion of $U$ can be active only if $\alpha$ is constant, in which case both ends are active.

To check the claim fix the base data $u,a,b$ and order $V=[y]+[q-y]$, $W=[z']+[q+a+b-z']$. The ordered surface in the coordinates $q,y,z'$ has finite translation stabilizer, and its translation class recovers $u,a,b$ up to finite choices. Moreover it dominates every elliptic projection given by a rational matrix of rank one or two. Here are details, also covering constant differences and sums of the two axes.

At generic $q$ the two lines of unordered pairs of sums $q,q+a+b$ are identified by an isomorphism by (2). The two double covers by ordering are distinct. An isomorphism of the ordered elliptic curves would have the form $z'=\lambda y+c$, with $\lambda$ among the finitely many automorphisms fixing zero, and $2c=q+a+b-\lambda q$. The two endpoints of the evaluation ratio are preserved. At $y=u$ this requires $z'=u$ or $z'=q+a+b-u$. Comparing the variable parts in $q$ forces $\lambda=1$ or $-1$ respectively, then $c=0$ or $q+a+b$. Either is impossible since $a+b\ne0$. Thus the ordered surface is irreducible.

The only values of $q$ where a whole coordinate curve occurs in a fibre are $0$ and $-a-b$, since at every other value the matching is a projectivity. At zero take a general $y$ away from $\pm u$. The pair of sum zero has class zero, so the resulting pair of sum $a+b$ is exactly $[a]+[b]$. Conversely at a general $z'$ the limiting $V$ must meet $U$ by this same calculation and therefore equals $U$. Both orders occur by the two involutions. The limits exist by properness and dominance over either parameter plane. This gives precisely the coordinate curves at $y=\pm u$ and at $z'=a,b$. At $-a-b$ interchange the two sides and use $-a,-b$. The differences of these exceptional values and of the fixed coordinates recover $a+b,2u,a-b$ up to finite choices and force the translation stabilizer to be finite. Failure to dominate a projection of rank one or two would make general fibres contain entire cosets of the connected kernel by dimension, contradicting this stabilizer. The same statements up to finite choices hold under a fixed isogeny, by pulling back components and translations.

At the first end the retained marked pair on deleting $U$ has coordinates up to finite choices
$$
             a+b,\qquad 2y-q,\qquad 2z'-q-a-b,\qquad a-q/2 .
$$
The last three form an isogeny and translation of the surface coordinates. If $a+b$ varies, the base has dimension one over its general value. Over that value the translated surfaces vary, since their translation classes determine the base up to finitely many possibilities. Their union has dimension three in the last three coordinates. Hence the retained row has dimension four. If $a+b$ is constant the row has dimension at most three and therefore exactly three by §1. The proof at the other end interchanges $a,b$.

**Two opposite active ends with different deletions.** This is impossible for $d<5$. Center the common retained pair $U$, and choose axes so the two retained rows use $(U,V;P)$ and $(U,W;Q)$. In (2) both rows give $u,a$ up to signs and finite choices. Over $u,a$ set $z'=z+e_a+e_b$. Activity says $b$ is generic over $z$ and also over $z'$ in this base. Thus the irreducible loci of $z,z'$ over the algebraic closure of the base are translates of one another by $e_a+e_b$ for general $b$. Indeed the locus of $(z,b)$ is the product of the locus of $z$ and the whole curve, and likewise for $(z',b)$. This forces the locus of $z$ to be the whole surface, since the differences of two $e_b$ fill an open set. Hence $d=2+2+1=5$.

## 4. A simultaneous exceptional-coordinate correction

Consider the case of dimension four and constant $m-n$. We need an element of $N$ that reads one on the given switch, allowing the other terms only in positions that preserve all good flags and no longer have a constant completion difference. The [peak correction](HIGH-SWITCHES.md#2-a-correction-that-preserves-every-marked-equation) suggests the assignment of the first fifteen coordinates. Here we also force zero on a further forty-five.

Normalize $m=0$ and use the six residual entries as coordinates, the third entry of each row being the negative of the sum of the other two. They satisfy one relation modulo constants, namely that their sum is constant. Moreover every rational projection of rank one or two modulo this relation has the full indicated image dimension. For a proof use the tied chart at $U$. In the centered coordinates of (2) the six coordinates of the whole triple are related by invertible rational linear changes up to finite choices to $u,a,b,q,y,z'$. This follows by recording the three within-pair differences and the two differences of pair sums and the end difference. The base $u,a$ has dimension two with $a-b$ constant. Over that base, the surface of §3 has full image under each rank-one and rank-two projection. For a projection involving base and surface coordinates first take the rank on the three surface coordinates. Quotient the output by that image subspace. The remaining forms involve only the base, and are independent modulo $a-b$ by the rank assumption. This proves the assertion. In particular it applies when a form acquires a constant term by the chosen normalization.

Use the ordered-array computation of [the switch orbit](SWITCHES.md#3-exactness-at-the-incidence-space). It has forty signed triple vertices and 540 signed switch coordinates. In each chart and for each choice of a retained pair of rows and one mark on each, take the signed sum over the three choices on the third row. There are $40\cdot3\cdot9=1080$ equations. Vanishing of these sums implies both $\rho=0$ and $\delta=0$, before collecting any coincident actual rows. Use the same signed specialization as in that calculation, adding multiplicities and discarding trivial switches.

At a chart let $x_i$ be the selected entries after centering at the first pencil sum, and $d_i$ the differences of the two residual entries. An axis at $i$ has label $x_j+x_i/2$ up to sign and choices of halves. The following table is obtained by testing the integer forms on the six coordinates modulo the one constant relation. For comparison the score of the earlier computation is $6\sum v_i^2+(\sum v_i)^2$, where $v_i$ is $3x_i$ evaluated at six copies of $-1$.

| Score | Switch coordinates | Rank of the three $x_i$ | Least rank of $(d_i,2x_j+x_i)$ |
| --- | ---: | ---: | ---: |
| 972 | 15 | 2 | 2 |
| 567 | 180 | 3 | 2 |
| 324 | 180 | 3 | 2 |
| 243 | 120 | 3 | 2 |
| 0 | 45 | 3 | 1 |

Every score-zero coordinate has a constant within-pair difference. Append the fifteen coordinate rows of score 972, then the forty-five of score zero. The ranks are $496,511,521$ successively. On the sixty added rows prescribe the displayed original oriented switch on its own row and zero on every other row, with the original 1080 right sides zero. The [198-term rational vector](closed-switch-witness.json) satisfies all 1140 equations. This is a finite identity by direct substitution. Its negative control reverses one sign and fails a marginal equation.

Subtract the specialized solution. The remaining coordinates have three independent selected forms modulo the constant relation and the two forms in every axis test are independent. The marked entries therefore have no rational linear relation modulo constants, so no difference of completion parameters or pair sums can be constant. The two-form statement and the projection argument prove the required transcendence degree two at every flag. Switching within the finite orbit preserves $d$ by invertibility. Thus every new switch has dimension four and good flags. This step makes no assumption that the forty vertices stay distinct in a specialization.

## 5. Removal at minimum dimension

Only finitely many levels occur. At each minimum $d<5$ ignore terms of larger dimension in the steps below. Whenever a marked row is active its dimension is $d-1$, so every other switch meeting it has dimension at most $d$. Thus its marked equation is available at that level. All terms produced have good flags by §2 and §4.

**Constant completion difference at dimension four.** Remove each such term by §4.

**Activity at both ends.** By §3 the missing pair must be the same at each end. Hold the other two actual pairs fixed. They and the two parameters $m,n$ recover the switch. Indeed the missing pair is obtained by marking the point specified in §3. The two parameters are jointly generic over the normalized pair of pairs. Each is transcendental over the other and the fixed data by activity. Hence every switch meeting either of these rows also has this property, since the free parameter at that row is generic. There can be no other active deletion.

Orient this as an edge $m\to n$ of pencil parameters. After putting the two fixed pairs first and averaging over their finite unordered stabilizer with signs, the edge sum is a cycle by the marked-row equations. As in [the two-pair cone](PAIR-LINK.md#7-eliminating-a-finite-list-of-pair-classes), choose a common fresh mark $t$. If the fixed sums are $p,q$, the three terms retaining both pairs are the triangle on $m,n,p+q-t$ with the ordinary boundary signs, up to common orientation. Thus the original edges are removed, and the added edges at the new parameter cancel **as switches**. The only possible other tie is at the missing pair, by §3. In that case the difference of the two fixed sums is constant. The opposite square at the missing pair has that difference as its end difference up to sign and has dimension four. Apply §4 to each such square. The outputs of §4 have no constant pair difference. A two-ended block with nonconstant difference of fixed sums has no tie at the missing pair, by §3, and therefore produces only larger dimensions after cancellation. Do all blocks with constant fixed difference first, applying §4 to the opposite squares, then do all other two-ended blocks. This avoids any assumption on the activity of the outputs of §4.

**One tied pair with neither difference constant.** No other pair is tied and no row is active by §3. Translate the link square at this pair to its inversion with six prisms as in §2. Every intermediate opposite square has the same base up to signs and exchange of the axes. Their sum and difference both stay nonconstant. With a generic position on the surface, these squares therefore still have a unique tie and no active rows. As in §2 one may read three steps from each end. In each prism all eight terms other than its two opposite squares have strictly larger dimension by the tests of §1. Telescoping and division by two remove the given term. This also accounts for the case where the two axes have an algebraic relation over the class of the distinguished pair.

**Activity at one end.** Orient at that end. Group by the actual pencil there and the inactive marked fibres. To see the grouping directly, over the field of a normalized pencil every marked row is specified by one point of $E$. Each two rows recover the pencil. An active mark is precisely a point transcendental over the pencil and the other marks. Removing one such point leaves the activity of the others unchanged, and adjoining such a point has the same property. Hence every active deletion recovers the same block. Averaging over the finite stabilizer gives a literal cycle in the active marked fibres under alternating deletion, with the augmentation for one active fibre. The signs are obtained by placing the active fibres first.

Cone each block by a common generic marked fibre at its pencil. Use the complete pentad for each enlarged list. The terms of dimension $d$ are exactly the signed deletions among the enlarged active entries. Indeed each new active row is a generic replacement, and all inactive deletions, opposite-end deletions and opposite squares increase dimension by §1. The tied terms cancel the block by the ordinary cone identity. Finally a term without any tie or activity disappears with one generic extension.

These steps exhaust the minimum. The preceding arguments include all higher terms of each quartic. In particular every step preserves $\rho h=0$. Repeating gives a representative of dimension five term by term.

## 6. Specialization and checks

In dimension five a switch is generic. All changes of chart are finite choices or invertible transformations on the finite orbit. In particular the normalized complete triple is generic, since forgetting its marking and complementary pencil is generically finite. Conversely one may order each row of a general complete triple, choose any one point of each row and switch. All branches with ordered entries dominate the same irreducible space of unmarked complete triples. One way to see the assertion with ordered entries is to work over a generic noncyclic pencil. Its ordered-fibre curve is geometrically irreducible by the $S_3$ monodromy and the three rows are independent choices on it. Thus the finitely many open conditions may be imposed together.

The six coordinates of a general normalized triple are independent modulo constant points. At a fixed generic noncyclic pencil the ordered-fibre curve admits no nonzero linear form on its two entries constant on the curve. Otherwise the curve would be an elliptic coset, whereas its two projections both have degree two and its translation stabilizer is finite by the residual-sum calculation in [the moving argument](mixed-paper/open.tex). Here the forms considered are nonzero rational rows. Use the three independent row parameters to conclude.

All constructions over $\Omega$ used only finite data. Spread out over an irreducible variety over $k$, retaining every required incidence, admissibility inequality and prescribed open condition on a nonempty open. Apply [the simultaneous specialization lemma](mixed-paper/open.tex) to a basis of the span of the final coordinates modulo constants. Enlarge $B$ by the finitely many constant terms needed to express those coordinates in the basis. This preserves rank six modulo the original $B$ on one specialization back to $k$. The exact identities and the two kernel conditions persist by construction. This proves the theorem.

For the exceptional-coordinate calculation, use the [release and Python pins](ALPHA11.md#4-replay) and run from the source directory.

~~~sh
python -X utf8 -IB roadmap/closed_switches.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/closed_switches.py --replay roadmap/closed-switch-witness.json
~~~

There are 2160 ordered flags in the orbit after canonical ordering and 12960 ordered tests of the two axis forms. The independent substitution in the second command checks the 198 nonzero coefficients without solving. No assertion about a geometric locus is inferred from a finite-field sample. The arguments in §§1–5 are on paper.

The remaining lifting problem is (1) on an open, with the same $g$ on every occurrence of each row, or the equivalent primal equation $\ker\rho=\operatorname{im}\theta+N$. This calculation concerns the second marked test only. The [first marked test](FIRST-TEST.md) requires its own argument.
