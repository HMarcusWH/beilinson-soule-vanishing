# What the three repositories supply for Beilinson–Soulé

30 December 2026 · Research audit and transfer proofs · Rational coefficients throughout

**Result.** I found a way to control the new cycles caused by specialization and used it on the curve \(y^2=x^3-x+1\). On 24 labels, all 268 independent targets admit simultaneous lifts on 54 labels. This includes two classes detected only after imposing the cubic equation. The proof extends to arbitrarily many independent copies and to a nonempty open set of translations on one curve. The remaining gap is generation for arbitrary incidences. The general Beilinson–Soulé statement is not proved here.

## How to read the audit

The source index contains 44 ranges in 35 distinct Lean files. I checked the revisions, file bytes, line ranges and initial declarations using Git. The attached CSV records whole-file and excerpt SHA-256 values. The repositories were searched at the following revisions.

| Repository | Revision | Indexed declaration names | Ranges examined in the index |
|---|---|---:|---:|
| [Zeta23](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81) | f2df1d93 | 56,921 | 11 |
| [math](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15) | 0364b3e0 | 5,346,115 | 18 |
| [gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) | 9924a353 | 1,552,814 | 15 |

The name counts measure text indexing, including private declarations, repetitions and support material. I also searched passages describing the arguments and read selected proofs in context. This was a targeted source audit. I did not rebuild all three repositories. The separate stable K-theory project includes sixteen unchanged modules from `math`. New applications below are distinguished from the original lemmas.

## 1. Simultaneous correction and the original cycles

[Zeta23 constructs a correction to three boundary moments](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/BoundaryFlatProjection.lean#L133-L153) and [proves that the projection fixes the joint kernel](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/BoundaryFlatProjection.lean#L226-L263). The correction works because it has an explicit right inverse for those moments. The existence of individual affine and inversion lifts does not supply such an inverse for both at once. [Its residual iteration preserves the component in the adjoint kernel](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/NativeDampedCompletionResidual.lean#L163-L186). In a rational matrix calculation, a separating functional with nonzero value on a target cannot be removed by reusing the same columns.

Two other arguments give a better quantity to monitor. [Zeta23 removes a nonzero summand and proves a strict rank drop](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean#L68-L81). [The specialization proof in gln minimizes dimension over finite families of constraints](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/HomologicalAlgebra/EigenclassSpecialization/SpecialFibre.lean#L152-L165). The latter proof works in one fixed ambient space. After restricting a functional to the old targets we have exactly such a space.

For \(T_0\) the original finite-dimensional cycle space and \(L_j\) the boundaries at stage \(j\), put
\[
 R_j=(T_0\cap L_j)^\perp\subseteq T_0^*.
\]
Here the perpendicular is an annihilator, with no choice of inner product. Then
\[
 \dim R_j=\dim(T_0+L_j)-\dim L_j.
\]
The right hand side is the rank of the original cycles in the new quotient. The \(R_j\) decrease under enlargement. Directedness ensures that one of them equals their intersection. In particular it suffices to find, from every nonzero \(R_j\), an enlargement for which one more original direction bounds. There can be at most \(\dim R_{\rm initial}\) strict drops. This does not bound the number of labels needed to obtain a drop.

The new Lean file `RelativeImages.lean` proves this minimal-subspace argument in `smallest`, `zero_stage` and `descend`. A useful check is the supplied 12-to-16-label family. The local quotient dimension grows from 2 to 10 while the image of the original quotient becomes zero.

### New rows at a special parameter

[The polynomial kernel lemma in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/PlaneCurves/RationalKernels.lean#L278-L296) evaluates an existing identity. [The converse direction](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/PlaneCurves/RationalKernels.lean#L297-L339) needs a nonzero kernel outside a finite exceptional set. For the one-by-one matrix \((t)\) the kernel at zero is new. Extending an identity at generic parameters alone cannot handle it.

On a fixed inversion-stable label set let \(C\) be the closed anti-invariant triples and \(D\) the anti-invariant four-lists. Let \(d:D\to C\) be deletion. Write \(f:C\to P\) and \(g:D\to R\) for the generic affine orbit projections. Deletion gives \(e:R\to P\) with \(fd=eg\). Suppose the specialization preserves label distinctness, the distinguished points and inversion. New affine matches give quotient maps of the row spaces with kernels \(V\subseteq P\), \(U\subseteq R\), and \(eU\subseteq V\). Use the two spaces
\[
 J_3=f(C)\cap V,\qquad J_4=g(D)\cap U.
\]
The obstruction spaces before and after the specialization fit into the right exact sequence
\[
 \frac{\ker f}{d\ker g}\longrightarrow
 \frac{f^{-1}V}{d g^{-1}U}\xrightarrow{f}
 \frac{J_3}{eJ_4}\longrightarrow0 .
\]
Indeed, if \(fx=egy\) with \(gy\in U\), then \(x-dy\) is old. Every element in \(J_3\) has a preimage by definition. Thus only the new rows modulo the new four-list boundaries require further work. Old obstructions can also disappear, so no injectivity at the first arrow is asserted.

The Lean proofs `rows`, `maps_rows`, `old_mod_boundary`, `reduce_to_generic` and `extend_fill` establish the elementwise image and kernel statements over any field. They do not assume exactness of an auxiliary complex. By comparison, [the horizontal correction in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Schemes/CechCohomology/RefinementEquivSeparated.lean#L68-L95) assumes exactness of rows, and [local patching in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Comparison/Betti/Godement/LocallyFinitePatch.lean#L19-L43) uses a locally finite partition of the identity preserving the desired supports.

## 2. A cubic example in which the incidence relations change

Let \(C_j=\bigwedge^j\mathbb Q[\mathbf P^1(F)]\), with signed deletion \(d\) beginning with a positive sign. Write \(s(t)=1/t\), \(H=\operatorname{Aff}(F)\) and \(A_j\) for the kernel of projection to affine coinvariants. For a finite inversion-stable set \(S\), write \(U_j(S)\) for the members of \(A_j\cap\ker(1+s)\) supported there. The target space, boundary space and obstruction space are
\[
 T(S)=U_3(S)\cap\ker d,\qquad L(S)=dU_4(S),\qquad Q(S)=T(S)/L(S).
\]
Affine maps can take one list to another without preserving \(S\) as a whole. A correction must have boundary \(z\) and must belong to both kernels.

Take \(k=\overline{\mathbb Q}\) and put
\[
 B=\{\infty,0,1,-1,2,1/2\},\quad
 R(r)=\{r,r+1,-r,1/r,1/(r+1),-1/r\}.
\]
Use the 24 labels \(B\cup R(x)\cup R(y)\cup R(u)\). First take \(x,y,u\) independent, then impose \(u=(y-1)/(x-1)\) with \(x,y\) independent, then impose \(y^2=x^3-x+1\). These lists stay distinct. The finite computations give the following dimensions.

| Relations | \(U_3\) | \(U_4\) | \(T\) | \(L\) | \(Q\) | Extra \(T\) | Extra modulo old targets and new boundaries |
|---|---:|---:|---:|---:|---:|---:|---:|
| Independent | 302 | 597 | 249 | 240 | 9 | — | — |
| Secant only | 304 | 597 | 250 | 240 | 10 | 1 | 1 |
| Secant and cubic | 329 | 641 | 268 | 256 | 12 | 18 | 2 |

The old images have ranks 9 and 10 respectively. In the last step 16 of the 18 additional target directions already reduce to old cycles. The other two give a useful test of joint correction.

### An explicit lift by factoring a projectivity

Write \(p_a v=[a]\wedge v\). For \(z\in T(S)\) set
\[
 V=(p_\infty+p_0)z/2,\qquad W=-p_\infty p_0 z/2 .
\]
Then \(sV=-V\), \(dV=z\), and \(p_\infty z-V=dW\). Also \(p_\infty z\) is affine-trivial since \(H\) fixes infinity. Suppose
\[
 W=\sum_i b_i(t_i-h_i t_i)+dR
\]
with five-lists \(t_i\), projectivities \(h_i\) and an arbitrary six-chain \(R\). For affine \(h_i\) put \(w_i=0\). Otherwise write \(h_i=a_i s c_i\) with \(a_i,c_i\) affine, and put \(w_i=c_i t_i\). Indeed, one may take \(c_i(r)=\lambda(r-h_i^{-1}\infty)\) for any nonzero \(\lambda\). The difference
\[
      t_i-h_i t_i-(1-s)w_i
\]
is affine-trivial, by splitting at \(w_i\) and \(s w_i\). It follows that
\[
        Y=V+(1-s)\sum_i b_i\,d w_i
\]
satisfies \(dY=z,\ sY=-Y,\ Y\in A_4\). For the last property subtract \(Y\) from \(p_\infty z\) and use the displayed identity for \(dW\).

If each \(t_i\) and its partner contain \(\infty\), the non-affine step has both 0 and \(\infty\) in \(w_i\). Choose its scale to send one other entry to 1. At most two new reciprocal pairs are required per step when the base contains \(0,1,\infty\). Two steps interchanged by \(s\) can be combined using
\[
 (1+s)(t-h t)=2(t-h t)-(1-s)(t-h t).
\]
The last summand only uses the two original lists. This bound concerns an existing decomposition. Producing such a decomposition for arbitrary \(z\) is the general problem.

### The two new pairs

Put \(t(a,b,c)=(\infty,0,a,b,c)\) and \(Z(a,b,c)=(1-s)d[\infty,a,b,c]\). The two new representatives, up to orientation, are
\[
\begin{aligned}
 &Z(x+1,y+1,u+1)-Z(-x,y+1,u+1),\\
 &Z(x,y,u)-Z(x+1,-y,-u).
\end{aligned}
\]
The required projective equivalences are visible without a matrix computation. The maps
\[
 h_1(r)=(y+1)\frac{r-u-1}{r-y-1},\qquad
 h_2(r)=-u\frac{r-y}{r-u}
\]
take the two first lists respectively to
\[
 (y+1,u+1,-x,\infty,0),\qquad (-u,-y,x+1,0,\infty).
\]
Both reorderings of the partner are even. For the middle entries the identities are
\[
 (y+1)(x-u)+x(x-y)=0,\qquad
 u(x-y)+(x+1)(x-u)=0 .
\]
They follow on using \(u(x-1)=y-1\) and \(u(y+1)=x(x+1)\). For \(Z(a,b,c)\) one has \(W=-(1+s)t(a,b,c)/2\), which accounts for the two inverse terms. The check of the cycle constraints and independence modulo the preceding stage is separate from the projectivity check.

### A common enlarged support

For each \(r=x,y,u\), add
\[
       r^2/(r-1),\qquad (r+2)/(r+1)^2,\qquad -2r-1 .
\]
Also add
\[
 1-y,\quad 1-xy,\quad
 1-\frac{x+1}{y+1},\quad 1-\frac{u+1}{y+1},\quad
 1-x/u,\quad 1-y/u .
\]
Include the reciprocal of each new label. The resulting set \(S'\) has 54 labels. The 12 corrections computed by the formula above, together with the original boundaries, span \(T(S)\) after deletion. Thus **\(Q(S)\to Q(S')\) is zero**. No value for the whole dimension of \(Q(S')\) is needed.

The calculation uses the basis \(1,y\) over \(k[x]\) and the monic relation for \(y^2\). A regular rational specialization orders the labels and rules out individual affine identifications. Every affirmative match is verified by cross multiplication in the coordinate ring. The native solver computes a rational reduction and the separate replay reconstructs all the lifts on the original exterior basis. Each new column has its own check of inversion and affine cancellation.

## 3. Why the number of copies is unrestricted

Take the function field of \(E^n\) and on the \(i\)-th copy take the three functions \(x_i,y_i,u_i\) from §2. Use one common base \(B\). The source has \(6+18n\) labels, the enlarged set \(6+48n\). **The map on \(Q\) is zero for every \(n\ge1\)**. The statement also holds on one copy of \(E\) with the coordinates pulled back under \(P\mapsto P+a_i\) for the \(a_i\) in a nonempty Zariski open of \(E^n\).

The point requiring care is equality of affine rows after the coordinate functions become dependent within each copy. Here is a lemma that separates this issue from the rank computation.

### Lemma on triples from independent fields

Let \(K_i/k\) be independent function fields, in the sense that their tensor product embeds in the ambient field, with \(k\) algebraically closed. A finite label is either in \(k\) or in just one \(K_i\setminus k\). In each \(K_i\) choose a representative of every \(\mathrm{PGL}_2(k)\)-orbit of nonconstant labels in use. Replace each representative by its own independent indeterminate, and apply the same fractional linear maps over \(k\) to produce the remaining labels. This is well defined since no nonidentity fractional linear map fixes a transcendental element.

If a triple of distinct finite labels involves at least two fields, every ordered affine identification of it with another such triple survives this replacement. The field indices used by the two triples are the same.

*Proof.* The invariant of an ordered triple is \(r=(z-x)/(y-x)\). Its field indices are intrinsic. If just one label comes from \(K_i\), the ratio, up to a change of order, is affine and nonconstant in that label over the other fields. If two come from \(K_i\) and the third \(z\) is independent, its coefficients as an affine function of \(z\) recover both entries. Thus the ratio depends on precisely the indicated fields.

Suppose that some field occurs exactly once in both triples. Make the same permutation on both so its label in the first triple is \(z\). In the second it is \(z'\), possibly in another position. As functions of this one slot the ratios are fractional linear and bijective. Equality gives \(z'=M(z)\) with coefficients in the compositum of the other fields. In fact \(M\) is defined over \(k\). Expand the four coefficients in a \(k\)-basis of their span and clear the denominator. Independence gives a relation
\[
             a z+b=z'(c z+d)
\]
over \(k\) from any nonzero coefficient vector. Its denominator cannot vanish at the transcendental \(z\), and its determinant cannot be zero since \(z'\) is nonconstant. By uniqueness this map is \(M\). It sends the other two labels and infinity to the corresponding three marked values for the second ratio, in the order dictated by \(0,1,\infty\). All these fractional linear relations survive replacement.

It remains to consider two fields with opposite multiplicities. Write the first ratio with \(x,y\in K_i\) and \(z\in K_j\), all nonconstant. Let \(w\in K_i\) and \(u,v\in K_j\) be the other triple. If \(w\) is in one of the first two positions, equality forces \(1/(w-u)\) to belong to \(K_i\otimes_k K_j\), after possibly interchanging \(u,v\). Indeed the second ratio is then a constant plus an invertible field factor times this inverse. This is impossible. The nonzero quotient obtained by tensoring over \(k(t)\), identifying \(t\) with \(w\) and \(u\) respectively, kills \(w-u\).

In the aligned case the equation is
\[
       Az+B=Cw+D,\qquad
 A=1/(y-x),\quad B=-x/(y-x),\quad C=1/(v-u),\quad D=-u/(v-u).
\]
Here \(A,B\in K_i\) and \(C,D\in K_j\). Project onto \(K_i/\langle1,w\rangle_k\) in the tensor product. Independence of \(1,z\) shows \(A,B\) lie in \(\langle1,w\rangle_k\). Similarly \(C,D\) lie in \(\langle1,z\rangle_k\). Comparing coefficients gives
\[
 A=a w+b,\quad B=cw+d,\quad C=az+c,\quad D=bz+d
\]
over \(k\). Thus \(x=-B/A,\ y=(1-B)/A\) are nonconstant fractional linear functions of \(w\), and likewise \(u,v\) of \(z\). The same coefficient identities hold after replacement. This proves the lemma.

### Eliminating mixed terms

Call one of \(x_i,y_i,u_i\) a name. The three are in distinct projective orbits since their pole orders at the origin are \(2,3,1\), respectively. A fractional linear map between two functions with a pole there would preserve its order. Inversion permutes the corresponding six labels of each name.

A triple containing infinity is zero in affine coinvariants, by exchanging its other two entries. Every nonzero affine row of a mixed triple therefore involves only finite labels. The lemma shows that it cannot meet a triple on a different set of names. Indeed, after replacement, the ratio of a mixed triple depends on every independent name used. Inversion preserves that set. Thus the component on an exact set of names meeting two or more copies belongs separately to the simultaneous kernel on triples with those names.

Compute on independent variables using the same six labels per name and the base \(B\). Retain exactly the lists containing all the prescribed names. Let \(\bar d\) be deletion followed by projection to the terms still containing them all. Write \(U_j^\circ\) for the simultaneous kernel on those lists. The replay verifies the following ranks.

| Names | \(\dim U_3^\circ\) | \(\dim U_4^\circ\) | \(\operatorname{rk}(\bar d:U_4^\circ\to U_3^\circ)\) | \(\operatorname{rk}(\bar d:U_3^\circ\to C_2^\circ)\) |
|---:|---:|---:|---:|---:|
| 3 | 16 | 136 | 16 | 0 |
| 2 | 46 | 110 | 42 | 4 |

For the first map the computation checks containment as well as dimension. Subtract the ordinary boundaries furnished by the first row to remove all terms meeting several copies and using three names. These four-list corrections still give simultaneous lifts after specialization, since the finite labels remain distinct and every affine identity on them persists. The corrections can introduce terms using fewer names. On any pair of names from different copies the remaining mixed component now has zero projected deletion. The second row therefore removes it. No mixed triples remain.

Finally, restrict a cycle with no mixed terms to the triples meeting one prescribed copy, omitting triples on the base. Retain the deletion equations on nonbase edges and the affine equations for nonconstant ratios. This is a system on 1,011 anti-invariant coordinates with rank 748. The projection of the one-copy cycles has rank 263. Since \(1011-748=263\), every restriction lifts to a cycle on that copy together with \(B\). Subtract these cycles. The remaining cycle is on \(B\), hence is included in the one-copy calculation. The 54-label fillings finish the proof.

For translations on a single curve there are only finitely many distinctness conditions and failed comparisons of affine ratios to preserve. At a fixed generic choice of all \(P+a_i\) on the product they are satisfied. More explicitly, choose the \(a_i\) so all the required nonvanishings hold at \(P=O\). This cuts out a nonempty open in \(E^n\) and ensures that the functions on \(E\) do not satisfy any extra tested identity. The valid identities persist by pullback. This argument allows the number of translations to be arbitrarily large, with the open set depending on that number.

The distinction that matters for Beilinson–Soulé is that *arbitrary supports on a curve may satisfy further identities*. The theorem gives a family of arbitrarily large supports, with a specific list of admissible relations. It does not show that all cycles reduce to that family.

## 4. A mark, a loop and its image after forgetting the mark

Let \(\mathcal A\) be the zero-displacement group of the cubic construction and \(P=\mathcal A_o\) the stabilizer of the chosen point. The kernel
\[
 L_b=\ker\big(H_b(P;\mathbb Q)\to H_b(\mathcal A;\mathbb Q)\big)
\]
is generated by differences between inclusion and conjugation on \(P\cap hPh^{-1}\). The argument uses simultaneous regularization of the entries of a finite bounding chain, as in the companion note *Forgetting the projection centre*. With \(C\) the common quotient and \(\chi\) the sign character, the relative calculation leaves subquotients of
\[
             (L_3\otimes\chi)_C,\qquad
 H_1(C;L_2\otimes\chi),\qquad H_2(C;L_1\otimes\chi).
\]
It suffices to kill the images that survive to the unmarked obstruction. Proving all three source terms zero would be stronger.

[The two-level argument in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/ClosedSurfaceLevels/Chains/Walks.lean#L54-L68) replaces a conjugator by an element of a controlled residual group when the images of two flags agree. It builds a subgroup of successful moves and then proves generation using the two-level combinatorics. In the cubic setting equality of the image of a *subgroup* would still allow automorphisms of its elements. For a finite tuple \(v_i\in\mathcal A\), the criterion with the necessary quantifiers is
\[
 \exists p\in P,\ \forall i,\quad b v_i b^{-1}=p a v_i a^{-1} p^{-1}
 \quad\Longleftrightarrow\quad
 b\in P a\,Z_{\mathcal A}(\{v_i\}_i).
\]
Indeed \(c=(pa)^{-1}b\) centralizes every entry. Conversely \(b=pac\) supplies one conjugator. The new proof `one_conjugator` checks this equivalence. If both tuples lie in \(P\), their bar cycles agree on \(H_b(P;\mathbb Q)\) under this criterion, because inner conjugation acts trivially. A different conjugator for every entry does not give a single map on the cycle.

The accompanying `controlled_word` shows that generation propagates this factorization if each permitted letter normalizes the residual subgroup in the required direction. For a product with factorizations \(a=q d\) and \(w=p c\), one uses
\[
             aw=(a p a^{-1})q\,d c .
\]
An arbitrary transporter of the centre moves its stabilizer, so this hypothesis cannot be silently assumed. A sufficient geometric replacement would be a factorization along which the successive stabilizers are transported coherently. A weaker route would identify the image of the resulting loop under the unmarked comparison.

Two source arguments locate the exact gap. [The holonomy calculation in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/CoarseAssembly/Holonomy.lean#L45-L68) obtains conjugacy from closure. [Its zero-charge theorem](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/CoarseAssembly/FiniteWords.lean#L68-L90) then separates bounded words by a trace invariant at a sufficiently deep level. [The loop extension in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/Assembly/LemmasXi/Part04.lean#L37-L58) uses vanishing on the required meridians. Neither proof supplies the invariant or the meridian computation for the blowups of this cubic. In particular a finite incidence lattice does not certify geometric realization of all moves. [The subgroup transfer lemma in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/Transfer.lean#L724-L736) also has an index hypothesis and a conjugation hypothesis absent for a general point stabilizer.

## 5. Higher weights and a factor of two

[The additivity proof in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/StableRange/Additivity.lean#L27-L44) splits the piece on which two commuting idempotents both vanish, by splitting \((1-e_L)(1-e_R)\). This is a useful way to separate old and mixed contributions. [The range shift](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/StableRange/Additivity.lean#L157-L177) sends a bound \(c\) to \(c+2N\) because both mixed inputs have been suspended. [The ensuing comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/Delooping/StableRange.lean#L27-L42) uses \(i+1<2N\) for the \(N\)-fold delooping. This gives a comparison of two chain theories in a range. It supplies no identification of \(N\) with Adams weight or of the mixed summand with the needed eigenspace.

The different [vanishing-line argument in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/EtaleCohomology/HeckeOperatorsOnStrata/LatticeOperatorsResultant.lean#L1668-L1693) starts with a geometric flag lemma and transports an annihilator through an intertwiner. A usable transfer would be an operator on a model for rational K-theory whose action vanishes in the required degrees and is invertible on weight \(q\), together with a proof that it acts on the relevant classes. Without that ingredient the range inequality cannot be used for Beilinson–Soulé.

For the rational-field reduction in the accompanying research archive, the useful exact condition is a uniform bound on the ranks of the original images in later finite stages of the appropriate homology. The principle in §1 applies after one has identified the directed limit, and the bound may depend on the field and the bidegree. The proof still needs the actual bounds, or a direct argument in every weight.

## 6. The Lean comparison and positive characteristic

[The stable primitive construction in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Stable/Stable.lean#L90-L114) identifies actions of equal polynomial characters over rational algebras and [linearizes their evaluation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Stable/Stable.lean#L169-L188). The formal stable model is useful and concrete. Identifying its eigenspaces with Quillen K-theory in Lean is an additional comparison. [The bar comparison in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/HomologicalAlgebra/ShapiroLemma/BarResolutions.lean#L64-L92) and [the comparison in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PeriodicGroups/Homology/LocallyFiniteActions.lean#L519-L535) work with specified resolutions. Those comparisons alone do not formalize the plus construction and the rational primitive comparison.

[The conjugacy theorem in Zeta23](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/GaloisRep/Pseudocharacter/SemisimpleReps.lean#L152-L166) imposes nondegeneracy and semiprime hypotheses. [Its lattice computation](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/General/NumberTheory/StableLattice.lean#L90-L107) carries a characteristic polynomial through base change. A positive-characteristic reduction may be nonsplit, and ordinary trace can lose multiplicities. This is why a homological invariance result is needed.

[The finite witness in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PeriodicGroups/Homology/FiniteExtensions.lean#L395-L412) confines a single coinvariant relation to a finite subgroup. [The next lemma](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PeriodicGroups/Homology/FiniteExtensions.lean#L413-L436) applies averaging there. In the present rational chain model the new proof gives the following statement. If \(f,g:G\to H\) are homomorphisms, \(A\le H\) is locally finite, \(f(x)^{-1}g(x)\in A\) and \(f(G)\) normalizes \(A\), then \(f_*=g_*\) on rational homology in all degrees. A finite subgroup suffices for the discrepancy of any one generator of the homogeneous chains. Average its translates and use the ordinary cone. Extend the correction equivariantly from normalized generators and proceed by degree. This gives the checked theorem `locally_finite_homology`.

Over a ring of positive characteristic, maps \(1+u\) satisfying \(eu=u,\ ue=0\) for a fixed \(e\) form a locally finite subgroup. Products of any two off-diagonal entries vanish, so multiplication is addition there. Every finite set is contained in the span of a finite set over a finite prime ring. The theorem `shear_homology` applies to this subgroup. The next theorem, `graded_homology`, replaces an upper block triangular action by its associated graded on rational homology. Cut successively at each value of the filtration. The new off-diagonal contribution at each step lies in one of these subgroups.

These proofs apply to the stated chain model. To use them for arbitrary integral polynomial representations one also needs compatible filtrations after reduction and a comparison of the two graded actions. The general Adams-weight vanishing theorem and the complete formal comparison remain separate obligations.

## Verification

The accompanying replay archive has a short README with the commands, 44 pinned references and their digests, the exact calculation on the cubic, the 49 checked certificates, explicit integral corrections with boundary twice the target, and Lean sources. The RE2 revision is [9f10857](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c). After producing the certificates I disabled the native solver for the replay and changed one sign in every request. The Python checker accepted the 49 original requests and rejected all 49 mutations.

The computational part verifies finite linear algebra over the rationals. The mixed-field argument, the geometric interpretation and the comparison with Quillen K-theory are mathematical arguments on paper. This document and the archive report progress toward the conjecture.
