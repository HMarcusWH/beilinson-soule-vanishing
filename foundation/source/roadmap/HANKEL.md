# Finite Hankel completions and the price of a filling

29 December 2026 · Research proof for review · [Free paths](FREE-PATHS.md) · [One simplex](ONE-SIMPLEX.md) · [Source crosswalk](GLN.md)

Work over an algebraically closed field $F$ of characteristic zero. The first result turns the search for a finite trace primitive of a specified size into one matrix completion problem. The second determines how an integral obstruction forces that size to grow. The third gives a terminating algorithm for the minimum rank for a scalar on two labels. This example is in degree one, outside the proposed vanishing range. Section 6 gives the uniform question for that range.

## 1. The finite test

Use $N\ge 2$ old letters. A function $f$ of finite words obeys the signed laws if
$$
 f(iw)=-f(wi),\qquad f(uiiv)=f(uv).
$$
Odd values vanish by rotating around the word. The value at the empty word vanishes by applying both identities to $ii$. A **full** function vanishes whenever any old letter is missing. Both signed laws are required on all words, with repetitions allowed.

Write $H_j(f)=(f(uv))_{|u|,|v|\le j}$. Its limiting rank is the dimension of the span of the columns $c_v:u\mapsto f(uv)$, called the Hankel rank. A linear realization is a tuple of endomorphisms $D_i$ with $f(w)=\lambda D_w b$ for one functional $\lambda$ and one vector $b$. Such a realization bounds the rank by the dimension of its state space. In the other direction the columns admit $D_i c_v=c_{iv}$, since evaluation at $u$ on the left is evaluation at $ui$ on the right. Take $b=c_\varnothing$ and $\lambda$ evaluation at the empty word.

Let $f$ be full, satisfy the signed laws and have rank $d>0$. Add one new letter $X$. We seek a finite-rank function $B$ of the enlarged alphabet satisfying the laws, with
$$
                 B|_{\text{old}}=f,\qquad
                 B|_{\text{omit }i}=0\quad(i\text{ old}).           \tag{1}
$$
Call this a filling. The zero input has a filling of rank zero. For $R\ge d$ make the following finite test.

1. Assign one scalar $h(w)$ for each word through length $2R$. On words omitting $X$ or an old letter use (1). The prescriptions agree on overlaps.
2. Impose both signed laws wherever the longer side has length at most $2R$.
3. Set every minor of order $R+1$ of $H_R(h)$ equal to zero.

**Theorem 1.** There is a filling of rank at most $R$ if and only if this test is soluble. No lower bound on the rank of the unknown block has to be imposed. The constructed solution need only agree with the sample up to an intermediate cutoff.

**Proof.** Necessity follows by restriction. In a realization of positive dimension $a$, vectors $D_w b$ of length at most $a-1$ span all reachable vectors. Indeed an equality between two successive spans makes the smaller invariant under every letter, and if $b\ne0$ the first span already has dimension one. The dual statement holds for the rows. Thus a series of dimension at most $a$ vanishing on this range vanishes identically. In the column realization all vectors are reachable and the rows separate them. Consequently
$$
                         \operatorname{rank}H_{d-1}(f)=d.
$$
Choose the **least** $d\le j\le R$ with $\operatorname{rank}H_j(h)\le j$. It exists by the minor test. If $j=d$ use the old submatrix. Otherwise use minimality. In either case
$$
                j\le\operatorname{rank}H_{j-1}(h)
                    \le\operatorname{rank}H_j(h)\le j.              \tag{2}
$$

Factor $h(uv)=\lambda_u b_v$ through dimension $j$ for $|u|,|v|\le j$. Both the short rows and the short columns, of length below $j$, have full rank. Set $D_i b_v=b_{iv}$ for short $v$. Every relation is respected, since for short $u,v$
$$
                   \lambda_u b_{iv}=h(uiv)=\lambda_{ui}b_v.
$$
This first proves well-definedness using separation, then proves $\lambda_uD_i=\lambda_{ui}$ using spanning. Now $B(w)=\lambda_\varnothing D_w b_\varnothing$ agrees with $h$ up to length $2j$ by splitting into two words of length at most $j$.

For rotation compare the series $w\mapsto B(iw)$ and $w\mapsto-B(wi)$ by a direct sum of dimension $2j$. For cancellation, the matrix $D_i^2-I$ pairs to zero between all short rows and columns. For the old restriction compare in dimension $d+j$ and for each omission in dimension $j$. All required lengths are available. This proves (1) and the two laws on every word. $\square$

The result through this point holds over any field of characteristic zero. The minor condition can equally be expressed by a factorization through a vector space of dimension at most $R$. This is the formulation used in Lean.

## 2. Rank is a sum of squares

For clarity, we specify which complexes use this test. Write $\Gamma_N=*_{i=1}^N C_2$ with the letters as generators, and let $P$ be the even subgroup. Its free basis consists of the consecutive pairs. On even words a signed function is conjugation invariant under $P$ and negated by conjugation by any odd letter. Giving such a representative function and setting odd values to zero is equivalent to giving an element of $\mathcal T^-$ of [FREE-PATHS](FREE-PATHS.md). In one direction use the two vertices to take alternating steps. In the other, a realization on the even subgroup induces a realization on the two cosets. A full function is a Moore cycle. With $X$ first, (1) is precisely a Moore boundary. The retraction of [FREE-PATHS §3](FREE-PATHS.md#3-projection-onto-ordinary-characters) commutes with every restriction, so a virtual trace admitting this test has a virtual trace filling.

Let $D$ be a simple $P$-representation, and $\iota D$ its conjugate by an odd letter. Ignore fixed points and choose one from each remaining pair. Use the signed basis
$$
              f_D=\operatorname{tr}D-\operatorname{tr}\iota D
$$
on the even subgroup, extended by zero. The characters of a finite collection of inequivalent simples are independent, by density, so these form a basis for the signed trace space $\mathscr X^-$. The integral signed lattice has these basis vectors with integer coefficients.

**Theorem 2.** For a signed virtual trace $h=\sum c_D f_D$,
$$
             \operatorname{rank}H(h)=4\sum_{c_D\ne0}(\dim D)^2.      \tag{3}
$$
The minimum filling rank of such an input is exactly four times the minimum sum of squares over its virtual trace fillings. For rational coefficients the same minimum is attained over $\mathbb Q$ in the signed basis whenever it is finite.

**Proof.** Induce each $D$ to $\Gamma_N$, marking the two cosets by signs $+,-$. The image of the even algebra on the direct sum of the pairs in the support is the product of the full diagonal blocks $M_e(F)\oplus M_e(F)$, $e=\dim D$. Indeed the simple factors are pairwise inequivalent, so their two-sided kernels are distinct maximal ideals and density applies on each quotient. Right multiplication by an odd generator gives all the off-diagonal blocks. Thus the image of the full group algebra is $\prod M_{2e}(F)$. The functional on this product is the sum of the supertraces weighted by the nonzero $c_D$. Pairing by multiplication and then applying this functional is nondegenerate, by testing individual matrix units. Its matrix pulled back to words is precisely the Hankel matrix, proving (3).

For a general finite-rank signed function $B$, take
$$
 A=F[\Gamma]/\{y:B(xy)=0\text{ for every }x\in F[\Gamma]\}.
$$
The denominator is a two-sided ideal since one may rotate a homogeneous word with the sign given by its parity. It is graded by parity because $B$ vanishes on odd words. Thus $\dim A=\operatorname{rank}H(B)$ and the two pieces have equal dimension by multiplication by an odd letter. The restriction of $B$ to $A_0$ is a trace. The power-sequence retraction gives a combination of the simple traces of $A_0/\operatorname{rad} A_0$, as is seen by a semisimple section in [FREE-PATHS §3](FREE-PATHS.md#3-projection-onto-ordinary-characters). Its nonzero signed pairs already use $2\sum e^2$ dimensions in this quotient. Applying (3), the retraction cannot increase the Hankel rank. It preserves all the equations (1). Finally on any fixed finite support those equations are a rational matrix system, by composition multiplicities. Consistency over $F$ implies consistency over $\mathbb Q$. $\square$

For an integral signed input $f$ let $t(f)$ denote the order of its class modulo simultaneous integral solutions of (1). Thus $t(f)$ is the least positive integer $t$ for which $tf$ admits an integral signed filling, and is infinite if no such integer exists. For a finite minimum $R$ we have
$$
                         t(f)\le(N+1)^{R/8}.                        \tag{4}
$$
Indeed use an optimal support in (3). Its columns are linearly independent since otherwise a column could be removed. In a restriction of a simple of dimension $e$ the sum of the absolute signed multiplicities is at most $e$. Stacking all faces gives a column of Euclidean norm at most $\sqrt{N+1}\,e$. Choose a nonsingular maximal square minor. Cramer's rule gives an integral solution after multiplying by the absolute determinant, so $t(f)$ divides it. Hadamard bounds it by the product of these norms. Use $e\le (\sqrt{N+1})^{e^2-1}$ for $N\ge 2$, which follows by induction from $e=1$, and apply (3).

## 3. All spectra on three faces can be made scalar

Write $[a]$ for the signed pair of the scalar two-arrow list $(1,a)$, $a\in F^\times$. Then $[a^{-1}]=-[a]$, $[1]=[-1]=0$. Use the three face coordinates in the order
$$
     (1,x,y)\longmapsto ([x],[y],[y/x]).
$$
Here $X$ is the third label, so that the original pair occurs first in the displayed vector. The order of the faces in this vector plays no role in the single-face conditions.

**Scalar replacement.** A triple of matrices of dimension $e>0$ has exactly the same three signed face coordinates as a sum of $3e-2$ scalar triples. In particular this costs at most $e^2$ scalar triples.

**Proof.** The three spectra with multiplicity give lists $x_i,y_i,z_i$ with $\prod x_i z_i=\prod y_i$ by determinants. There is no requirement that the matrices be simultaneously diagonalizable. Write the multiplicative group additively for this calculation, so the gap of a row is $x-y+z$ and the sum of all gaps is zero. For a single row this gives a genuine scalar triple. For two rows $r,s$ define
$$
 U=x_r+z_r,\qquad V=y_r-x_s,\qquad W=y_s-z_s.
$$
Replace them by three zero-gap rows and one residual row,
$$
 (x_r,U,z_r),\qquad (x_s,y_r,V),\qquad (W,y_s,z_s),
                 \qquad (-W,-U,-V).
$$
All three signed marginals are unchanged. The last row has the sum of the two old gaps. Repeat on the shortened list consisting of the residual row and the untouched rows, recording the three zero-gap rows each time. This gives $3(e-1)+1$ rows. The difference $e^2-(3e-2)$ is $(e-1)(e-2)\ge0$. $\square$

The construction works with arbitrary coefficients held fixed through each replacement. Consequently the minimum of (3) for a prescribed triple of two-letter marginals is exactly **four times the smallest scalar support** giving the marginals. One inequality follows by replacing every block. The other follows since scalar triples are already valid representations. Repeated outputs can be collected and zero coefficients removed. This observation applies to a minimum over arbitrary representatives in $\mathcal T^-$ by Theorem 2.

## 4. A sharp order obstruction and a finite search

Suppose $a\ne\pm 1$. For the input $[a]$ put $t=\operatorname{ord}(a^2)$, with $t=\infty$ allowed.

**Theorem 3.** We have $t([a])=t$. The minimum rank $R(a)$ is infinite for $t=\infty$. Otherwise
$$
              8\log_3 t \le R(a)\le 24\lfloor\log_2 t\rfloor.       \tag{5}
$$
In the finite case $R(a)$ is computable by a terminating search of scalar triples in finite groups of roots of unity, including a proof of minimality against arbitrary finite-rank signed coefficients.

**Proof of the bounds.** Send $[x]$ to $x$ in $F^\times/\{\pm1\}$, using multiplicative notation for the receiving group. This is well-defined on the signed lattice. On every triple the alternating combination of its three coordinates has value one, by the determinant equation. Hence a lift of $s[a]$ forces $a^s=\pm1$.

Writing $(x,y)$ for the scalar triple $(1,x,y)$, the sum
$$
                  (u,uv)-(uv,uv)-(v^{-1},1)
$$
has face vector $([u]+[v]-[uv],0,0)$. Maintain an integral lift of $j[a]-[a^j]$. Start with $j=1$ and the empty lift. To double $j$, double the coefficients and use the displayed sum at $(u,v)=(a^j,a^j)$. To add one, use it at $(a^j,a)$. The binary expansion of $t$ takes at most $2\lfloor\log_2 t\rfloor$ steps. The endpoint $[a^t]$ is zero. This proves the claimed order and the upper bound after division by $t$. The lower bound is (4). In particular all these nonzero inputs have rank four and the null ones have unbounded minimum filling rank.

**Proof of termination and completeness.** Let $k$ be a candidate scalar support size and suppose it is minimal. Use independent columns $C$ in the three signed marginals and write $Cw=b$, where $b$ is the first coordinate in the old face with label $a$, choosing its orientation positively. Select a nonsingular $k$-row minor $D$ with $\delta=|\det D|$. Its rows include the target row, since otherwise $Dw=0$. We have
$$
                             t\mid\delta,\qquad
                   1\le\delta\le\lfloor3^{k/2}\rfloor.             \tag{6}
$$
The second bound uses at most three unit entries per column.

We can make every label a $2\delta$-th root of unity, preserving the target and the signed combination. Here are the details of this specialization. Work additively in $G=F^\times$. Attach to every row its oriented eigenvalue, with its sign reversed in the middle face, so that the three entries on each scalar column sum to zero after including self-inverse entries. The result is a homomorphism $\lambda:\mathbb Z^{\mathrm{rows}}\to G$ with
$$
                \lambda(b)=a,\qquad \lambda(C_j)=\epsilon_j,
                       \qquad 2\epsilon_j=0.
$$
The $\epsilon_j$ account for the self-inverse terms suppressed from the signed rows. Let $p$ project onto the selected rows. It is injective on the rational span of the columns, which contains $b$. Thus on the subgroup generated by $p(b)$ and the $p(C_j)$ the very same assignments are consistent. Extend to $\mathbb Z^k$ by divisibility of $G$. Concretely diagonalize the inclusion of that subgroup by Smith form and take the required roots. Every $\delta$ times a coordinate vector belongs to the subgroup spanned by the $p(C_j)$, by the adjugate formula. Hence every resulting value is killed by $2\delta$. Pull back along $p$, undo the middle sign and leave every suppressed self-inverse term unchanged. The full triple relation holds on each column. Relabelling preserves the signed marginals even if new labels coincide or become self-inverse.

For each $k$ up to the binary bound test all $\delta$ in (6), and solve the rational column systems on $\mu_{2\delta}$ with at most $k$ columns. Every such solution is genuine. The preceding argument guarantees that the first successful $k$ is optimal. $\square$

### Small exact values

Take $a$ primitive of order $m$. In this table $(x,y;c)$ denotes coefficient $c/t$ on the triple $(1,a^x,a^y)$.

| $m$ | $t$ | Minimum rank | Coefficients |
|---:|---:|---:|---|
| 3 | 3 | 12 | $(1,0;2),(1,2;1),(0,1;1)$ |
| 4 | 2 | 8 | $(1,0;1),(1,2;1)$ |
| 5 | 5 | 16 | $(1,0;2),(1,2;2),(0,2;-1),(1,3;1)$ |
| 6 | 3 | 12 | $(1,0;1),(1,4;1),(1,2;1)$ |
| 7 | 7 | 20 | $(1,0;4),(1,2;3),(0,2;-1),(3,5;1),(3,2;-1)$ |
| 8 | 4 | 16 | $(1,0;2),(1,2;2),(0,2;-1),(4,2;-1)$ |

For $k=1,2,3$ the maximal absolute determinants with entries in $[-1,1]$ are $1,2,4$. A maximum is attained on sign matrices by multilinearity. Normalize the first row and column and enumerate the at most sixteen possibilities. This proves minimality through $m=6$. At $m=7$ only $k=4,\delta=7$ remains to be excluded by (6). In $\mu_{14}$ the eighth power sends everything into $\mu_7$ and fixes $a$. At $m=8$ only $k=3,\delta=4$ remains, already on $\mu_8$. Thus testing scalar supports in $\mu_m$ itself through the indicated sizes finishes both exclusions. The replay below performs these finite tests.

## 5. What a length test alone misses

There is always a solution of (1) without a rank condition. Freely reduce a word in the involutory letters, then cyclically reduce it, multiplying the value by $-1$ on deleting an equal pair at the two ends. Give value zero if the cyclic core contains $X$. Otherwise evaluate $f$ on the core with the accumulated sign. The result is well-defined. One can equivalently project to the conjugacy classes meeting the old subgroup, extending $f$ to those classes by the sign of the conjugator. In a free product the old subgroup meets a conjugate by an outside element trivially, by the reduced normal form. The empty value is zero. This also proves both signed laws. No omission of an old letter can be repaired by reduction, so (1) holds.

This particular solution has **infinite rank** whenever $f\ne0$. Take a cyclically reduced old word $v$ with $f(v)\ne0$ and choose an old letter $y$ different from its first letter. For all $k>0$ the word $(Xy)^k v$ is cyclically reduced and has value zero. If any signed series $g$ of rank at most $r$ satisfies $g(v)\ne0$, its Hankel submatrix on the rows $(Xy)^i$ and columns $(yX)^j v$, $0\le i,j\le r$, has nonzero constant diagonal. If the first $r$ positive values all vanish this matrix is triangular, a contradiction. Thus **every** rank-$r$ filling must give a nonzero value on at least one of these words with $1\le k\le r$, for each such $v,y$.

In particular the finite-length laws and face tests without the minor conditions admit compatible solutions in every degree, even for the nonzero class of a non-torsion scalar. The filtration on the formal word space separates functions. Passing to these quotients loses the finite-rank homology problem.

## 6. A uniform question over finite fields

Here is the quantifier needed for Beilinson–Soulé. We use the paper comparisons in [TWO-STRINGS](TWO-STRINGS.md), [ONE-SIMPLEX](ONE-SIMPLEX.md) and [FINITE-FACES §7](FINITE-FACES.md#7-a-single-exponent-test). Use $q\ge2,\ n\ge2q$, with vanishing for the lower positive weights in the characteristics being considered. In weight two the lower-weight condition is automatic. Throughout this section matrix sizes, group orders and coefficients are bounded independently of the size of the ground field.

Fix $e,M\ge1$. On $N=n+1$ labels take arbitrary invertible $e$-by-$e$ arrows $Y$ for which the loop group on each proper face has order at most $M$. Set $L=M!$ and choose rational numbers $c_k$ by
$$
          \sum_{k=1}^n c_k k^i=[i=q]\qquad (1\le i\le n).
$$
Use the signed cycle
$$
     f_Y=\tfrac12(1-\iota)\sum_{k=1}^n c_k
                           (\psi^{Lk}[Y]-e[1]).                   \tag{7}
$$
In arbitrary characteristic take this in the rational representation complex, using composition multiplicities. At characteristic zero also view it as a trace function. All its proper faces vanish since each element on a face has order dividing $L$. The order bound loses no input as $M$ varies. The cited comparisons say exactly that vanishing in this bidegree on all fields under consideration is equivalent to filling (7) for every such $Y$ over algebraically closed fields. Indeed the relative simplex class comes from a bar class. The operation in (7) extracts $L^q$ times its weight-$q$ image and vertex interchange acts by $-1$. Conversely one relative simplex suffices for any bar cycle, up to a nonzero rational factor.

For **any characteristic** measure the cost of a signed representation filling as the sum of the squares of the dimensions of its supporting simple pairs. Make all constructions over the algebraic closure, including when $Y$ is defined over a finite field.

**Theorem 4 (conditional on the paper comparisons and lower weights).** For fixed $n,q$ the following are equivalent.

1. The target vanishing holds over every field.
2. For every $e,M$ there is a number $s(e,M)$ bounding the cost of a filling of (7) for every admissible $Y$ over every finite field. Output matrices are allowed over the algebraic closure.
3. For every $e,M$ such a uniform bound holds over all algebraically closed fields of all characteristics.

The same assertions work with characteristic fixed to a prime $p$ and only finite fields of that characteristic. In characteristic zero one may replace the finite fields by $\overline{\mathbb Q}$. In that case the bounded cost test is equivalent to Theorem 1 with $R=4s$, enlarging $s$ if needed to exceed a fixed input bound.

**Proof.** For a fixed cost cap $s$ the test is a first-order formula over the integers in the language of rings, with only the entries of $Y$ free. We give details since directly quantifying over rational coefficients in varying characteristics would give a different test.

- The face bound can be expressed using a list of at most $M$ matrices containing the identity and the generators and closed under multiplication and inverses.
- Use Newton identities, exterior powers, tensor products and direct sums to express (7) with cleared denominators as a difference of two actual lists of bounded sizes. Inverses can be specified by equations. All dimensions are bounded in terms of the fixed parameters alone.
- Enumerate the finitely many possible positive dimensions of the supporting simples with sum of squares at most $s$. Simplicity is a first-order condition, by testing invariant subspaces in every smaller positive dimension. On each face and on the input enumerate the possible dimensions of the Jordan–Hölder factors. A flag, its adapted basis and the quotient matrices express this by polynomial conditions. One may normalize by the first available arrow to work on the loop group. Isomorphism uses an invertible intertwiner.
- There are finitely many coincidence patterns for the resulting simple factors, including their vertex interchanges. For each pattern the signed restriction equations with right side (7) are a fixed rational matrix problem. **Solve these over $\mathbb Q$ before forming the formula**, keeping the soluble patterns. Equality in the ordinary rational representation group can also be used by expanding each signed pair as a difference. All multiplicities, even ones divisible by the field characteristic, are retained.

Let $E_s$ be this increasing family of formulas. If there is no uniform bound for one format, the theory of algebraically closed fields with indeterminates for an admissible tuple and all $\neg E_s$ is finitely satisfiable. Compactness supplies a tuple over an algebraically closed field with no finite filling, contradicting (1) by the comparison. This proves (1) implies (3). The converse and (3) implies (2) are immediate. For (2) implies (3), a fixed cap successful over every finite field succeeds over each $\overline{\mathbb F}_p$ since all finitely many input entries are defined over a finite subfield. Completeness in each characteristic and the transfer principle for algebraically closed fields give the same universal sentence in all characteristics. Equivalently a failure in characteristic zero transfers to every sufficiently large prime. The fixed-characteristic variants use completeness separately. In characteristic zero there is a uniform input rank bound from the two actual lists above, and Theorems 1 and 2 finish the proof. $\square$

The compactness argument is in the spirit of [Beke's isoperimetric criterion](https://faculty.uml.edu/tbeke/iso.pdf) for a different homology comparison. The cap in this statement concerns simple representations and **rational** coefficients. For a fixed format the truth of a proposed cap is decidable by quantifier elimination over algebraically closed fields and finite characteristic splitting. This gives a search for a sufficient cap, with no proved stopping bound in the target range. At each individual finite-field input all tuples have finite image and [FINITE-FACES §2](FINITE-FACES.md) already gives a filling. The word “uniform” is essential.

## 7. Replay and scope

```sh
(cd lean && lake build BeilinsonSoule.HankelOrbit)
python -X utf8 -IB roadmap/hankel_lifts.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/hankel_lifts.py --engine ../RE2-alpha11 --solver SOLVER --lean LEAN --out ../alpha11-hankel
```

Use a fresh output directory and the release pins in [ALPHA11](ALPHA11.md). The Lean modules [HankelBasis](../lean/BeilinsonSoule/HankelBasis.lean), [HankelFlat](../lean/BeilinsonSoule/HankelFlat.lean), [HankelCutoff](../lean/BeilinsonSoule/HankelCutoff.lean), [HankelExtension](../lean/BeilinsonSoule/HankelExtension.lean) and [HankelMinimal](../lean/BeilinsonSoule/HankelMinimal.lean) prove Theorem 1 with a factorization as the rank witness. `Hankel.finite_test` uses $d+1,R+1$ in place of the positive parameters $d,R$. The sample is a total function of which only the indicated values are read. [ScalarSpectra](../lean/BeilinsonSoule/ScalarSpectra.lean) proves the simultaneous replacement in §3 for every abelian group, every coefficient labelling and every odd marginal test, starting from the determinant equation. [HankelOrbit](../lean/BeilinsonSoule/HankelOrbit.lean) proves the forward-orbit bound in §5 for an arbitrary cancellable pair of words and its signed specialization.

The [script](hankel_lifts.py) checks the binary lifts for orders 3 through 1,024. It uses exact rational elimination from the Encabulator on the small supports. It also constructs a nonzero minor of the size in each row of the table by reducing the root of unity to an element of **exactly** the designated order modulo 65,521 and checking both the modular rank and the ordinary rank of the lifted residue matrix. The modular calculation, with denominators invertible, proves nonvanishing in characteristic zero. The optional W66 run at $m=3,4,5,6$ checks integral failure at scale one and an integral witness at scale $t$, followed by a separate check of each certificate and rejection of the altered orientation. The certificates concern the specified finite supports. The general representation comparison, determinant bounds, finite specialization, compactness and motivic implications are on paper.
