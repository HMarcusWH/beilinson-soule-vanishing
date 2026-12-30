# Beilinson–Soulé | Four remaining problems

Research note • 30 December 2026 • Source inspection, algebraic reductions and exact finite tests

**Main calculation.** Over the rational function field in one variable, all 32 independent triple cycles satisfying the two symmetry conditions on a particular twelve-label support have explicit lifts on sixteen labels. The final table in §1 and `family_lifts.json` give the result and witnesses.

**First target.** For unpaired fixed faces, try to lift a single anti-invariant three-list cycle through the kernel of the affine orbit map. This is equivalent to the required closed-difference decomposition over the same field. The reduction below isolates the obstruction. The universal lift remains open.

**Second target.** For elliptic quartics, follow the relative class all the way to its unmarked image. In the finite blowup lattice model through seven points, all 16 tested types have zero unmarked gap. Two have a nonzero marked gap. The calculation does not address arbitrary birational holonomy.

**Higher weights.** Bound the dimension of the image of old cycles after enlargement. This permits unbounded intermediate dimensions. The required mathematical bound is open.

**Formal status.** Seven standalone additive lemmas compile in Lean. The geometry, comparison theorems and unconditional rational Adams endpoint remain to be formalized. Neither the conjecture nor priority for a new reduction is claimed.

## Sources and scope

I checked [Zeta23](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81), [OpenAI mathematics in the HMarcusWH fork](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15) and [gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) at the linked revisions. I searched the mathematics collection's 382-family catalogue and formalization index, searched a matching checkout of gln with 129,497 tracked Lean files, and traced selected source declarations across the three repositories. This is targeted source review. It does not certify every declaration or rebuild any of the three projects. The manuscript inputs below have their own proof status.

The working targets come from *Projective-stars(3).pdf* §§1–3, 5 and 8, *Plane-models(1).pdf* §§1–5, *Finite-marked-lifts(9).pdf* §1, *Quartic-fillings(10).pdf* equation (20), *Semisimple-detection(9).pdf* Theorem 1.2 and Corollary 1.3, *Signed-words-and-finite-rank(8).pdf* §§2 and 6, and *One-relative-simplex(9).pdf* §5.2. The [project baseline](https://github.com/HMarcusWH/beilinson-soule-encabulator/tree/82de364c52b31b5dee701f2e5e9312b6f3e7c33e) supplies context. Later manuscript statements take precedence over older status descriptions. *Projective stars* and *Plane models* already cite subdivision, elementary expansions, height arguments, incidence calculations and native Step 4. The useful extra leads below are the coinvariant connecting map, the common lift, the filtration correction, and the finite rank test.

## 1. Unpaired fixed faces

### Exact reduction over a characteristic-zero field

Let $X=\mathbb P^1(F)$, $G=\mathrm{PGL}_2(F)$, and $C_j=\bigwedge^j\mathbb Q[X]$ with alternating deletion $d$. Write $J_L M$ for the rational span of $(g-1)m$ with $g\in L$. Define $B=\ker(d:C_4\to C_3)$ and $D=dC_4=\ker(d:C_3\to C_2)$. The last equality follows from coning. The obstruction in *Projective stars*, Theorem 1.1, is

$$
\mathcal O=(B\cap J_G C_4)/J_G B.
$$

A cancellation of four-list orbits concerns the numerator. The denominator insists that each translated input is already closed.

**Homological reading.** Apply the coinvariant exact sequence to $0\to B\to C_4\to D\to0$. The kernel of $B_G\to(C_4)_G$ is the image of the connecting map from $H_1(G,D)$. This is precisely where [gln's coinv_ker](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/CoinvariantsSequence.lean#L63-L92) applies once the sequence is packaged in representations and the restricting subgroup is taken to be the whole group. There is also a mathematical simplification here. The stabilizer of any four-element subset injects into its permutation group because three distinct fixed points determine a projectivity. Each oriented orbit module is induced from a finite stabilizer with its orientation character. Finite-group averaging over the rationals makes that character projective, and induction and direct sums preserve projectivity. Thus $H_1(G,C_4)=0$ and $\mathcal O\simeq H_1(G,D)$. This does **not** make $D$ projective. In Lean the orbit-module identification and the comparison with the exterior complex are extra work.

### One affine group and one inversion suffice

Let $H$ be the affine subgroup fixing infinity and $s(x)=1/x$. For each degree put $A_j=J_H C_j$ and $N_j=\{u:su=-u\}$. Since $s^2=1$ over rational coefficients, $N_j=(s-1)C_j$. Since $G$ is generated by $H$ and $s$, telescoping gives $J_G C_j=A_j+N_j$. These statements also hold for the stable submodule $B$.

The cone $p(w)=[\infty,w]$ satisfies $dp+pd=1$ and commutes with $H$. Hence $A_4\cap B=J_H B$ by applying $dp$ to a closed sum of affine differences. Also $N_4\cap B=(s-1)B$ by division by two. Therefore

$$
\boxed{\mathcal O\ \simeq\ \frac{dA_4\cap dN_4}{d(A_4\cap N_4)}
       =\frac{D\cap A_3\cap N_3}{d(A_4\cap N_4)}.}
$$

**Proof and witness recovery.** Write $c=a-b$ with $a\in A_4$, $b\in N_4$. Closedness gives $da=db=z$. Changing the decomposition changes $z$ by the boundary of an element of the intersection. Given any common boundary, take the difference of two lifts to recover a closed $c$. If $dt=z$ with $t\in A_4\cap N_4$, then $a-t$ and $b-t$ are closed and stay in their respective spaces. Conversely, a decomposition $c=u-v$ with closed $u\in A_4$, $v\in N_4$ gives $t=a-u=b-v$. This proves the first isomorphism. The cone at infinity lifts every element of $D\cap A_3$ to $A_4$. Applying $(1-s)/2$ to any lift covers $D\cap N_3$. This proves the second equality. To recover two moving labels, express $a-t$ by coning its affine difference presentation and write $b-t=(s-1)(-(b-t)/2)$. Apply equation (2.2) of *Projective stars* separately to the resulting closed inputs.

**The new task is concrete.** Given a closed alternating triple sum that is odd under inversion and zero in affine coinvariants, construct a four-list primitive with those two symmetries simultaneously. Equivalently start at $b=(1-s)p(z)/2$ and correct it by an inversion-odd four-cycle to force zero affine orbit sum. The two projections cannot simply be commuted. Inversion moves infinity. This is a reduced presentation of the obstacle, not its elimination.

The standalone Lean file checks the common-lift equality and the correction equivalence. The exterior-algebra and group-action arguments just given are paper proofs. The relevant donor identities are [cone and deletion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Operators/BoundedChains/BarycentricSubdivision.lean#L17-L29), [subdivision naturality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Operators/BoundedChains/BarycentricSubdivision.lean#L61-L88), [coinvariant membership](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/CompactSupports/QuotientCoinvariants.lean#L43-L80) and [the bar-chain comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/GroupHomology/InhomogeneousChainMap.lean#L121-L161). The subdivision code uses integral list chains. Its naturality needs equivariant choices. Alternation, repeated entries and rational coefficients must be handled in the recipient.

### A ten-point test and a genuinely useful enlargement

Take the inversion-stable rational set $S=\{\infty,0,1,-1,2,1/2,-2,-1/2,3,1/3\}$. For a finite inversion-stable support use all oriented subsets of size three and four. Test affine equivalence by actual rational affine maps, including the orientation sign. Kill an orbit if an odd symmetry fixes the unordered subset. The affine kernels are restrictions of the ambient kernels. An affine map identifying two lists need not preserve all of $S$.

Let $T_S$ be the closed anti-invariant affine-kernel triples, and $L_S$ the boundaries of anti-invariant affine-kernel four-lists. For $S\subseteq S'$ the relevant remaining dimension is

$$
\dim(T_S+L_{S'})-\dim L_{S'}.
$$

| Pair added | New target dimension | New image rank | Old directions still missing | Four-list terms in one lift of the saved target |
|---|---:|---:|---:|---:|
| None | 31 | 30 | 1 | — |
| −3 and −1/3 | 71 | 69 | 1 | — |
| 4 and 1/4 | 59 | 57 | 1 | — |
| 5 and 1/5 | 54 | 52 | 0 | 17 |
| −5 and −1/5 | 55 | 54 | 0 | 17 |
| 5/2 and 2/5 | 56 | 55 | 0 | 18 |
| −5/2 and −2/5 | 52 | 51 | 0 | 20 |
| 3/2 and 2/3 | 69 | 68 | 1 | — |
| 6 and 1/6 | 54 | 52 | 1 | — |

The 5 and 6 extensions have the same dimensions and different effects on the old obstruction. A search ranked only by the new gap cannot distinguish them. The 17-term lift is a witness, with no minimality claim. This is a rational test of the reduced presentation. It is not the elliptic twelve-orbit example.

The replay stores a 15-term target, a 23-entry separating functional on the original support and four explicit lifts. One implementation uses signed normalization and integer elimination. A second uses direct affine maps and exact rational SymPy nullspaces. It independently checks the ranks, the separator and every supplied lift. For a general field the universal goal is that **each original finite support** admits some finite extension killing its old quotient. Sufficiency follows by taking the finite support of a proposed cycle. Necessity follows by taking the union of the supports of primitives for a finite basis, then closing under inversion.

**Separate manuscript replay.** For the two cones in *Projective stars* §5, I reconstructed the alternating product paths using formal exponent labels. Both 120-column systems have rank 120. Their 192-column union has 564 rows and rank 191. Removing all 48 common columns leaves rank 143 and augmented rank 144. This verifies the formal incidence calculation. It does not repeat the separate elliptic function field and cross-ratio arguments.

### An exact one-parameter family with all old directions filled

Work over $F=\mathbb Q(a)$ with $a$ indeterminate. Use the following order for the labels, starting at index zero. Put $P(x)=(x,1/x)$, with the two entries appended separately.

$$
\begin{aligned}
S_{10}&=(\infty,0,1,-1,P(2),P(-a),P(a+1)),\\
S_{12}&=(S_{10},P(2a+1)),\\
S_{16}&=(S_{12},P(a+2),P(1-a)).
\end{aligned}
$$

**Finite-support result.** Every element of $T_{S_{12}}$ is in $L_{S_{16}}$. The target has dimension 32 over the rationals. The replay provides 32 independent inputs and a primitive for each. Thus the same four extra labels work for every rational linear combination. In particular any original closed difference whose common boundary is supported on these twelve labels admits the decomposition from the proof above.

| Support | Target dimension | Image rank | Local gap | Missing directions from the first twelve |
|---|---:|---:|---:|---:|
| First ten | 21 | 18 | 3 | — |
| First twelve | 32 | 30 | 2 | 2 |
| Twelve and $P(a+2)$ | 54 | 48 | 6 | 1 |
| Twelve and $P(1-a)$ | 55 | 49 | 6 | 1 |
| All sixteen | 84 | 74 | 10 | 0 |

Neither pair alone suffices. Both together kill the entire old quotient even though the gap measured on the full support grows to ten. The ten remaining directions are relative to that support only. No obstruction in the full field follows from this calculation.

**How to check the symbolic statement.** Each finite label is a ratio of polynomials of degree at most one. Two finite slots $u,v$ determine the affine normalization $x\mapsto(x-u)/(v-u)$. Its numerator and denominator have degree at most four. Equality of two normalized slots after clearing denominators therefore has degree at most eight. Nine distinct regular evaluations with the same matching of slots prove the identity. Infinity must match infinity. All points stay distinct at the chosen evaluations.

The primary calculation uses the integers 101 through 109. It groups oriented orbits with the correct signs, forms the deletion and inversion equations and eliminates over the rationals. The independent check uses 117 through 125, enumerates candidate permutations and checks the cross-multiplied identities directly. It also checks each primitive's boundary and inversion sign and the rank of the resulting triples.

For an independent upper bound, specialize the first twelve labels at 117. Every generic affine identification persists, since two distinct finite source slots and their two distinct images still determine a regular map with nonzero slope. Additional identifications can enlarge the affine kernel. The other equations are unchanged under the ordered-basis identification. The specialized target has dimension 32 by exact elimination. This bounds the generic dimension above, and the 32 independent certified boundaries attain the bound. The proof does not require ranks to be constant under specialization.

**A smaller witness.** The 15-term triple from the rational example lifts on the first twelve generic labels by the same 17-term formula. Eight affine matches and one odd stabilizer cancel its affine image. The replay lists all nine slopes and translations and checks each identity by symbolic simplification. It cannot lift on just the first ten generic labels. Such a lift would specialize at $a=2$ on ten distinct labels, contradicting the rational separator above. The sixteen-label statement concerns the indeterminate. At $a=2$, for example, $1-a$ collides with $-1$. Even at distinct specializations extra affine symmetries can introduce targets outside the generic span.

**Limit of this step.** The result covers a structured family with one free parameter. A general cycle can involve many algebraically independent coordinates. The missing argument is a generation or reduction theorem that brings those cycles into families with known lifts.

## 2. Elliptic pencils and the relative image

### Correct target

Write $\rho$ for signed marked deletion, $\delta$ for unmarked output and $\theta$ for the ten-switch lift of a legal pentad. Keep each residual pair as an effective divisor with multiplicity, the actual plane, the centre and the orientation. A test of sums alone forgets precisely the incidences at issue. In particular four residual pairs admitting a unique simultaneous completion cannot serve as two different pencils. I have not independently derived the ten-plane impossibility from its original construction. I used the uniqueness constraint in the question and the pencil definitions in *Plane models*.

The first marked test asks whether the unmarked cycles under study have lifts $h$ with $\rho h=0$. *Finite marked lifts* Theorem 1.1 uses geometric inputs and is not one of its Lean declarations. The second test is

$$
\delta(\ker\rho)=\operatorname{im}(\delta\theta).
$$

For a fixed closed lift the equation is $\delta\theta z=\delta h$. Its equivalent form $h=\theta z+n$ allows $n\in\ker\rho\cap\ker\delta$. This follows by subtraction since $\rho\theta=0$. The stronger equation $h=\theta z$ can fail. The new Lean lemma `unmarked_iff` checks this distinction with separate codomains for the two maps.

For a finite menu, take $Z$ to be a column basis of $\ker\rho$. Its unmarked gap is

$$
\operatorname{rank}[\delta\theta\mid\delta Z]-
\operatorname{rank}(\delta\theta).
$$

For enlarged menus replace $Z$ by the embedded **old** cycles if the question concerns progress on original support. Every new row has to be retained. *Quartic fillings* equation (20) gives the analogous correction system $pk=0,\ D_0 k=D_0x$. Test $D_0x$ against the image of $D_0$ on $\ker p$. A separator for that image only excludes the current enlargement.

### Exact calculation through seven blowups

I reconstructed the line-class graph of *Plane models* §4.1 from the quadratic changes (A2). A triple of exceptional classes changes $H$ to $2H-e_i-e_j-e_k$. Each changed exceptional class becomes the line through the other two. The three shared rulings survive. A pentad is a complete five-plane set produced from four marks. Delete models contracting a forbidden class through the centre. Retain all surviving switches and only whole pentads. Compute signed two-mark deletion $J$, the pentad matrix $T$, and the unmarked map obtained by identifying coincident fibres in each plane. A repeated fibre makes an alternating triple zero.

I also enumerated the subsets of the exceptional-class orbit with pairwise positive intersection, including the empty subset. These are **candidate incidence patterns**. A common point requires positive intersection of distinct curves. Positivity alone does not establish that the curves meet at a common point. Partition the patterns under permutations of the exceptional basis and reflection in $H-e_1-e_2-e_3$. These generate the model changes used here. The transformations preserve all incidences and simply permute the bases up to orientation sign. Thus testing one representative per orbit suffices for this lattice model. The replay verifies disjoint orbits and exhaustion, with 4,282 subsets in 16 types.

| Blowups | Forbidden classes | Subsets in orbit | Planes | Switches | Rank J | Rank T | Marked gap | Unmarked gap |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 1 | 5 | 10 | 9 | 1 | 0 | 0 |
| 4 | 1 | 10 | 3 | 3 | 3 | 0 | 0 | 0 |
| 4 | 2 | 15 | 1 | 0 | 0 | 0 | 0 | 0 |
| 5 | 0 | 1 | 16 | 80 | 65 | 15 | 0 | 0 |
| 5 | 1 | 16 | 11 | 40 | 35 | 5 | 0 | 0 |
| 5 | 2 | 40 | 6 | 12 | 12 | 0 | 0 | 0 |
| 6 | 0 | 1 | 72 | 720 | 530 | 190 | 0 | 0 |
| 6 | 1 | 27 | 56 | 480 | 370 | 110 | 0 | 0 |
| 6 | 2 | 135 | 40 | 272 | 225 | 47 | 0 | 0 |
| 6 | 3 | 45 | 24 | 96 | 95 | 0 | 1 | 0 |
| 7 | 0 | 1 | 576 | 10080 | 6749 | 3331 | 0 | 0 |
| 7 | 1 | 56 | 504 | 8280 | 5669 | 2611 | 0 | 0 |
| 7 | 2 | 756 | 432 | 6560 | 4620 | 1940 | 0 | 0 |
| 7 | 2 (partner) | 28 | 432 | 6480 | 4589 | 1891 | 0 | 0 |
| 7 | 3 | 2520 | 360 | 4920 | 3602 | 1318 | 0 | 0 |
| 7 | 4 | 630 | 288 | 3360 | 2615 | 744 | 1 | 0 |

The seven-point **partner pair** is missing from the table in §4.1. Take $a=H-e_1-e_2$ and $a'=-K-a$, where $-K=3H-\sum e_i$. They meet with intersection number two. The ordinary pair there has intersection number one. Both retain 432 models, yet the partner case has 6,480 switches and 2,160 pentads. Its ranks 4,589 and 1,891 exhaust the switch space. This is an additional finite check, without a claim about priority or realizability for every elliptic curve.

**Why the rational conclusions hold.** The script checks $JT=0$ integrally, computes the rank of $T$ by fraction-free elimination and obtains a lower bound on the rational rank of $J$ by binary elimination. Their sum exhausts the number of switches except in two cases. There the code constructs a 96-entry signed vector, checks all marked equations, proves it increases the rational rank of $T$ by one, and checks its unmarked image is literally zero. These upper and lower bounds meet. Changing one used incidence sign breaks closure. The two gaps are thus accounted for without assuming the marked sequence is exact. The counts apply to the specified lattice and same-plane identifications, with no inference about arbitrary geometric pairings, other blowups, or the after-quotient kernel of a different complex.

### The remaining map

*Plane models* Theorem B1 covers pairings of virtually free holonomy. Under the separate numerical reduction, equation (C2) asks for the image of

$$
H_4(H,G;\chi)\xrightarrow{\partial}H_3(G;\chi)
\xrightarrow{\Psi}K/R_5.
$$

Here $G$ retains the centre and $H$ forgets it. A relative witness must include the signed three-cycle and the bounding four-chain in the larger group. A lift of the same absolute class with zero output does not by itself resolve the difference between the two lifts.

Theorem C5 gives a filtration with subquotients of $(L_3\otimes\chi)_C$, $H_1(C;L_2\otimes\chi)$ and $H_2(C;L_1\otimes\chi)$. Its statement does not give a splitting. Use (C16) to represent the coefficient defects by differences of inclusion and conjugation from simultaneous stabilizers. The following is a sufficient strategy, still open.

1. Start with the first filtration piece. Evaluate surviving stabilizer differences after the actual switch map and forgetting marks. Seek a quartic certificate or an explicit null output.
2. On the next piece, find a representative of the same edge value with certified zero output. Subtract it and prove that the difference drops to the preceding piece. Repeat on the last piece. Quotients and signs must descend before this argument can be used.
3. For each stage retain a chain-level equality for the correction. [gln's filtration lemma](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/TotalComplexFiltration.lean#L294-L347) explicitly subtracts a total boundary with two adjacent components when its second-page value vanishes. It is an implementation model for the required drop. [The packaged group extension result](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/DoubleComplex.lean#L14-L20) has finiteness hypotheses and does not instantiate the geometric filtration. The new `lowerStep` lemma proves the induction once the drop and zero-output matches are supplied.

For comparison, [gln's incidence calculation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Combinatorics/IncidenceCohomology/FirstCohomology.lean#L37-L78) uses [a connected difference graph over a prime field](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Combinatorics/IncidenceCohomology/Statements.lean#L6-L22). It is useful for diagnostic ranks but does not calculate the rational switch quotient. The [math low-degree boundary transfer](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/CategoryTheory/Globular/ElementaryExpansion.lean#L9-L30) explicitly requires lower-degree bijections, injectivity at the comparison degree and surjectivity one degree higher. Forgetting the marks cannot be silently assumed to satisfy those conditions.

## 3. Arbitrary support and higher weights

The most useful replacement for a small-support inequality is a bound on how many independent classes **survive**, even when input size, matrix size and intermediate rank are unbounded.

### An exact quantifier for the semisimple route

Use *Semisimple detection* Theorem 1.2 as a manuscript hypothesis, in fixed characteristic and assuming the lower positive weights. Set $k$ to the algebraic closure of the prime field. For each fixed $r,n,q$ with $n\ge2q$, let $V$ denote $H_{n+3}(D^{q+1}(k(t_1,\ldots,t_r)))$ in the paper’s arrow grading. The draft reduces the corresponding vanishing question to finiteness of these dimensions. In particular its Corollary 1.3 singles out $H_7(D^3(\overline{\mathbb Q}(t)))$ for the weight-two curve problem. This uses the draft comparison, not a result of any donor.

Take a directed family of finite-dimensional subcomplexes exhausting the actual rational complex. Include all faces, close under the differential, and account for any identifications in the actual complex. Let $V_i$ be the homology in question. Then

$$
\dim V\le b\quad\Longleftrightarrow\quad
\forall i\ \exists j\ge i:\quad \operatorname{rank}(V_i\to V_j)\le b.
$$

**Proof.** Each finite collection of cycles or bounding chains occurs together at a later stage. If the limit dimension is at most $b$, choose a finite basis of the kernel of $V_i\to V$ and take a common later stage containing bounding chains for all of it. Conversely, $b+1$ independent classes in the limit would have representatives together at some stage and remain independent at all later stages. Equivalently, if $Z_i$ is the old cycle basis transported into the later chain space and $B_j$ spans its boundaries, the test is $\operatorname{rank}[B_j\mid Z_i]-\operatorname{rank} B_j$. A cofinal exhaustion must include all needed relations as well as the visible symbols. In a presentation with non-injective chain maps, use their actual images.

This allows the newest stage to carry arbitrarily many transient classes. It makes the two extensions by 5 and 6 in §1 a useful negative control. The same new-stage dimensions give different old ranks. For a general field one can work with directed families. The [countable cofinal sequence construction](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/ArtinGroups/Realizations/DirectedCoverSequence.lean#L8-L32) only applies when the index is countable or a countable cofinal subfamily is supplied.

### Concrete sufficient bound to pursue

On the cycles of each finite stage seek a map $T_i$ to at most $b=b(r,n,q,\mathrm{char})$ rational coordinates. Prove that every cycle in its kernel becomes a boundary after some enlargement. Finite dimensionality of the stage combines the finitely many kernel witnesses at one later stage. The preceding rank criterion then applies. The coordinates may change with the stage. They need no compatibility across unrelated inputs if the same bound holds.

- [gln, finite range from kernel containment](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/TotalComplexFiltration.lean#L348-L369) is the closest algebraic lemma. It factors the output through the detector quotient over a Noetherian ring. Its proof of finite total homology uses only the relevant filtration steps. It does not construct the detector.
- [gln, a finite sum of retractions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/HeckeAlgebras/SchwartzHomology/ShapiroFiniteGeneration.lean#L26-L49) gives another sufficient pattern for group homology. Seek a chain-level decomposition of the identity up to homotopy through finitely many bounded-image models. The number of models times the individual bound must be controlled independently of the size of the original chain.
- [math, finite feasibility](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Optimization/LinearProgramming/Feasibility.lean#L10-L15) and [the precise certificate type](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/LinearProgramming.lean#L119-L131) give a way to ask for corrections in each finite menu. Represent an equality by both inequalities. Their two nonnegative multipliers subtract to a signed separator with zero pairing on the columns and nonzero pairing on the target. For rational equalities plain exact elimination suffices. The polynomial running time of a finite solver does not bound the necessary size of the menu.
- [math, elementary expansion](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/CategoryTheory/Globular/ElementaryExpansion.lean#L34-L43) is a result for cellular globular models. Its transferable lesson is to construct a comparison with an explicit inverse up to boundaries. [The directed contractibility theorem](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/ArtinGroups/Realizations/DirectedCoverSequence.lean#L34-L49) needs downward closure, contractibility of the pieces and a bounded strict rank. [Its Artin application](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/ArtinGroups/Realizations/RestrictedLiftedContractible.lean#L15-L30) uses sphericality. Neither supplies a contraction of the marked complex.
- [Zeta23, common admissible data](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4/NativeTensor/Compare.lean#L14-L25) and [the simultaneous two-channel estimate](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4/NativeTensor/C1.lean#L44-L58) are useful guides to quantifiers. [Scaled energy decay](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/RHReference/CompactEnergyRate.lean#L13-L28) needs a strict exponent gap. A sequence of nonzero rational coefficients can approach zero. Exact boundary membership needs an algebraic argument, or a separately proved separation bound. [The finite stopping tree](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/OPICARound6/PrimeFactorPaths/StoppingAlgebra.lean#L68-L100) gives a finite path alternative only.

### Two distinct routes to keep separate

The *Signed words* route fixes degree, weight, matrix dimension and proper-face group bound. Its Theorem 6.2 relates a uniform cost cap to pointwise existence over the specified algebraically closed fields via definability and compactness. In characteristic zero its finite Hankel test reaches word length twice a candidate rank. In positive characteristic the input retains integer multiplicities of simple factors. A trace calculation alone can lose them. No bound on those costs follows from the rank criterion without the corresponding comparisons.

The *One relative simplex* transfer gives representatives after multiplication, stabilization and primitive projection. It can reduce the number of input summands while increasing block dimension and face complexity. Using it to invoke a small-support theorem requires checking the latter's degree, admissibility and size notion after the transfer. I did not identify a general support-independent estimate in the three repositories.

## 4. Lean work and evidence boundaries

### New file in the replay

I compiled `Transfer.lean` with Lean 4.37.1 and Std only. It has no project imports, proof holes or custom axioms. The compiler reported only the standard axioms `propext`, `Classical.choice`, `Quot.sound` as dependencies where needed. These are seven abstract proofs, separate from the count in the screenshot. The file was not built against the target project's Mathlib version or added to any repository.

| Declaration | What the proof actually supplies |
|---|---|
| `commonLift_iff` | One equal-boundary pair admits a shared lift exactly when its difference is a difference of two closed inputs. |
| `sumCriterion` | The universal version for two difference-closed subspaces and a subtraction-preserving map. |
| `sharedSection` | A common section suffices if both membership facts are available. |
| `correction_iff` | Correct one chosen lift by a cycle in its own space. |
| `unmarked_iff` | Equality after forgetting marks is the marked relation up to a simultaneous null vector. |
| `lowerStep` | One filtration step, provided an edge match and a descent implication are supplied. |
| `factorOnRange` | Kernel containment gives a set-level factorization through a detector. The linear finite-generation argument is the separate gln result. |

### What to formalize next

1. Define the signed oriented-list representation and the actual deletion complex. Prove the affine cone retract, the involution projection, the generation identity, and convert the common lift to the project's two-label filling. [List-to-bar retraction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/GroupHomology/InhomogeneousChainMap.lean#L95-L105) is useful for handling conventions. [Shapiro in an actual consumer](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/HeckeAlgebras/SchwartzHomology/ShapiroFiniteGeneration.lean#L300-L310) illustrates the induced-module transition.
2. Define residual divisors with multiplicity, the two complete pencils, the centre and the signed marked maps. Prove realizability, the incidence identities and both marked comparisons. Bind the relative connecting map to the unmarked output before proving it zero. No finite rank computation discharges these hypotheses.
3. For the all-weight route build a directed system with honest face maps, prove the rank-of-image criterion, then supply a bounded detector and kernel corrections. Construct the primitive and Adams comparisons over the stated fields. The [directed cohomology comparison example](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/CompactSupports/DirectedQuasiIsomorphisms.lean#L48-L65) illustrates the two distinct requirements of reflecting boundaries and lifting cycles. Its Alexander–Spanier context differs from this problem.
4. State the final target for each field $F$, every positive weight $q$ and each $n\ge2q$, with actual rational $K_n(F)$, the Adams operations and their simultaneous weight-$q$ eigenspace. Prove this subspace is zero. Keep a separate weight-two target for $K_4^{(2)}$. A theorem over a freely supplied vector space with assumed comparison or vanishing is conditional. Transfer from a single Adams operator requires the rational weight decomposition or the appropriate eigenspace equivalence.
5. Copy the verification design from [Zeta23's endpoint audit](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4/audit/Audit.lean#L53-L88), [negative controls](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4/verify.py#L137-L156) and [short final application](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4/NativeTensor/Finish.lean#L3-L8). Reject a changed target, extra axioms, forbidden reverse dependencies, or any of the intended suppliers importing the terminal conclusion. The [historical verification receipts](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/verification/native-tensor-step4/README.md#L3-L12) belong to Zeta23. The [math challenge file](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/LinearProgramming.lean#L147-L170) contains statement stubs. The proof of the feasibility result is in the [solution module](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Optimization/LinearProgramming/Feasibility.lean#L6-L19). Keep those roles separate.

### Other donors checked and why they are secondary

| Source | Appropriate use and limit |
|---|---|
| [Zeta23, singular response](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/OPICARound3/KernelSafeSchur.lean#L62-L80) | Characterizes the range of a symmetric finite complex operator via kernel projection. It presupposes range membership to choose a preimage. Exact rational incidence elimination avoids a change of fields. |
| [Zeta23, codimension-one completion](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/CodimOneMatrixCompletion.lean#L256-L274) | Requires a symmetric matrix and zero pairings on all basis differences. No such restriction has been proved for the marked defect. |
| [Zeta23, leakage](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/OPICARound4/ArithmeticFrontier/SourceColumnCore.lean#L67-L76) | A self-adjoint quadratic inequality extends from a core only with a bound on the entire complement. This cannot identify algebraic coinvariants. |
| [Zeta23, zero extension](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/NestedFinite.lean#L143-L168) | Shows how to preserve specified data on enlargement in a Fourier model. The geometric analogue must check rows created by all new transports. |
| [math, finite graph decomposition](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/CycleDecomposition/Main.lean#L207-L216) | Decomposes a simple graph. Colours, orientations, admissible fibres and deletion cancellations would have to survive to obtain a cycle decomposition here. |
| [math, directed covers in an Artin complex](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/ArtinGroups/Realizations/SalvettiCoverContractible.lean#L11-L17) | Provides a worked topological application. The marked plane complexes do not come equipped with its Coxeter hypotheses. |
| [gln, bounded subdivision](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Operators/BoundedChains/BarycentricSubdivision.lean#L116-L123) | Gives controlled relative labels on lists after iteration. The eventual offset set can depend on the input. This is not a bound for unrestricted motivic fillings. |
| [gln, orbital additivity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/Shapiro/OrbitDecomposition.lean#L15-L36) | Allows sums of equivariant coefficient maps to pass to homology. It does not construct an equivariant splitting for the infinite projective action. |

## Reproduction and limits

The accompanying ZIP includes this note, `sources.csv` with exact GitHub links, `Transfer.lean`, its axiom log, and seven Python scripts with their results. It contains original calculations and pointers to the donor code. No repository was modified.

Run `sh verify.sh` inside the extracted directory with Python 3.12, SymPy 1.14.0 and Lean 4.37.1 on PATH, or set the LEAN environment variable to the compiler path. Run Python with assertions enabled. The script regenerates the data in a temporary directory and compares them with the saved outputs. Tool versions can affect output formatting.

- `inversion.py` creates `inversion.json`. Indices use the displayed zero-based point order. The symbol oo means infinity. Each coefficient is rational in the ordered exterior basis. `check_inversion.py` reconstructs the systems by a second method.
- `family.py` verifies the 17-term symbolic formula. `generic.py` produces the full basis and primitives in `family_lifts.json`. `check_family.py` independently verifies the inclusion and dimension. See `family.txt`, `generic.txt` and `family_check.txt`.
- `replay.py` regenerates `results.json`. The star rows list column count, used row count, full rank, outside rank and augmented rank. The plane entries are named. `classify.py` generates `orbits.json` for all 16 lattice types.
- `lean-log.txt`, `independent.txt` and `replay.log` record local runs. The computation used Python and Lean directly. I did not rerun RE2, import these proofs into BeilinsonSoule, or replay the external projects' full verification pipelines.

**Recommended next experiment.** Try reducing a triple cycle with two independent parameters to sums of instances of the one-parameter family plus known boundaries. Track the connecting boundary from each original difference. Any transport must preserve the affine subgroup and inversion or transport the entire presentation. Arbitrary projectivities need not preserve both. A successful reduction would still need a general generation argument.

