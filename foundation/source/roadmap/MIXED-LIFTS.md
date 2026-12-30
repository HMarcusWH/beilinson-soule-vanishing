# Finite mixed lifts and where special coincidences enter

**Update, 29 December 2026.** [The signed alpha.11 replay](ALPHA11.md) verifies the two reduced systems and the full expansions. Six is the optimal support of a separator when the full-mask vertical move is withheld.

29 December 2026 · Research proof for review · [Manuscript](mixed-paper/main.tex) · [Witness](mixed-lifts-witness.json) · [Previous test](QUINTIC.md#5-a-criterion-for-generation-by-the-quartic-boundaries)

**Scope.** Work in the rational signed spaces of complete fibres over $E/\overline{\mathbb Q}$. Write $K=\ker\partial\cap\ker\pi$, where $\pi$ identifies switch ends. The quartic subspace $R_5$ of [CLOSURE §2](CLOSURE.md#2-what-would-close-the-elliptic-case) lies in $K$. This note gives finite lifts on particular mixed supports. The general equation and the comparisons with motivic groups remain separate. The [bar-support calculation](SHORT-EXTENSION.md) concerns a different complex.

## 1. Sixteen pentads

Number rows from zero. A pentad $(X_i;M)$ has pair sums $p_i$ with $\sum p_i=2M$ and lists $H_i=(X_j+[M-p_i-p_j])_{j\ne i}$. Put $q=\partial\sum_i(-1)^i H_i$. The sign of [the projected boundary](QUARTIC-SWITCH.md#3-signs-and-the-projected-boundary) is **minus** this $q$.

Here is a short way to obtain the fifth pair of [QUINTIC §2](QUINTIC.md#2-completing-a-marked-list-of-four-fibres). Start with an admissible marked quartet at sum $m$. Let $M=\sum_{i<4} p_i-m$ and $p_4=M-m$. Omit $i$ and switch to $P_i$ of sum $M-p_i$. The mark $r_i=m-p_i$ is fresh there by admissibility. Put $Y_i=F_{P_i}(r_i)-[r_i]$. It has sum $p_4$. For any other omission $j$, let $k,l$ be the two remaining indices below four. The pairs $X_k,X_l,Y_i$ at $M-p_i$ have complementary sum $p_k+p_l+p_4-(M-p_i)=M-p_j$. By [the determinant lemma](QUINTIC.md#1-two-completions-of-three-pairs) the first two determine $P_j$ there. Thus $Y_i+[r_j]$ is its fibre through $r_j$, giving $Y_i=Y_j$.

Now start with **five** pairs. For $t$ fresh on the five pencils, put $D=M-t$ and $Y_i=F_{H_i}(t)-[t]$. These new pairs have sums $D-p_i$. For a subset $S$ of the five indices toggle $X_i$ to $Y_i$ in the positions in $S$, writing $Z_i(S)$ for the result. Set

$$
  a_S=M+\lfloor |S|/2\rfloor D-\sum_{i\in S}p_i,\qquad Si=S\mathbin\triangle\{i\}.
$$

Every even $S$ gives a pentad with total $a_S$. Every odd $T$ supplies one pencil with all five fibres $Z_i(T)+[a_T-s(Z_i(T))]$. Indeed singletons add the fibre through $t$. From them complete the four-lists omitting a different index. The complementary pencil through the three old pairs forces the new pair there to be the prescribed $Y_j$. At a three-set the three resulting lists have the same two old rows, determining the pencil. At the full set each triple is obtained by complementary completion from its three-set, and two common rows suffice to glue. The only exclusions on $t$ are finite. See the [proof and relative version](mixed-paper/cube.tex).

At each odd mask the sum of all incident terms is double deletion. Consequently $\sum_{S\text{ even}}q_S=0$.

**Separated support.** Require the 160 triples and the 160 pairs of rows separately to be distinct and nonzero after signing, with the only switch matches between $(T;i,j)$ and $(Tij;i,j)$ for two omitted indices. If the increasing-order coefficient is $(-1)^{i+j-1} c_T(i,j)$ for $i<j$, extend $c_T$ by skew symmetry. The two equations say

$$
 c_T(i,j)+c_T(j,k)=c_T(i,k),\qquad c_{Tij}(i,j)=-c_T(i,j).
$$

Take $h_T(i)=c_T(i,o)$ at a reference index. Weight the edge $T\to Ti$ by $h_T(i)$ and the reverse by its negative. Every square has circulation zero, so path sums from the empty set give $c_T(i,j)=w_{Ti}-w_{Tj}$. Thus the fifteen other quartics are a basis. For a finite attachment to earlier support, keep only the directions $Ti\ne\varnothing$. The missing entries $h_{\{i\}}(i)$ are supplied by the jumps $h_{\{i\}}(o)-h_{\{o\}}(i)$, using any fixed $o$. The three opposite squares at each three-set give additivity of these jumps. Subtract the integrated combination. Only earlier support remains if all live triple switch classes and all pairs with three live omissions avoid the earlier equations. The dimension increases by fourteen since constant weights on the fifteen new vertices give the old quartic. A chain of attachments terminates by its length. The earlier support itself still needs a filling.

## 2. Signed control, witness and separation

Use $y^2=x^3-x+1$, $f=y$ at $2,3,4,6$, and the roots and good reduction specified in [the arithmetic calculation](mixed-paper/control.tex). Choose the unique lifts of the selected simple roots for a fixed embedding in $\overline{\mathbb Q}_p$, $p=1000009183$. The [arithmetic check](mixed_curve.py) also checks the four discriminants, distinguished primes and the point-count coprimalities in [PR 64](https://github.com/HMarcusWH/beilinson-soule-encabulator/pull/64). Characteristic-zero equalities come from completion. Only inequalities are inferred from distinct reductions.

All five pencils are inequivalent. For the switched pencils the traces of $x(3r-m)$ over the reduced ramification divisors are $925356494,337982652,621504396,655288106$ respectively, whereas the initial pencil has a triple fibre. The original component $-\partial H_4$ has four nonzero switch entries. The global 20 triples have zero total deletion and switch image. Reversing the original component leaves four nonzero entries. The 15 withheld columns have rank 15 and rank 14 on the 140 exterior rows. They cover exactly one direction on the original 20 rows.

Use $r(T,i)$ for the marked four-face at $T$ omitting $i$. Change the first retained row with residual $(a,b)$ and mark $c$ to residual $(c,b)$ and mark $a$ to obtain $\alpha(T,i)$. Recompute the total. Write $C_{Ti}=r(T,i)-\alpha(T,i)$, $L_T=\sum_i(-1)^i r(T,i)$ and $W_S=\sum_i(-1)^i r(Si,i)$. For $\mathcal D=\{(T,i): |T|=1,\ Ti\ne\varnothing\}$ the solution is

$$
 \begin{aligned}
 f&=\sum_{\mathcal D}(-1)^i\alpha(T,i),&
 u&=\sum_{\mathcal D}(-1)^i C_{Ti}+\sum_{|T|=3,5}L_T,\\
 Bf&=-q_\varnothing,\quad Bu=0,&
 f+u&=\sum_{S\ne\varnothing,\ |S|\text{ even}}W_S=d^\sharp w.
 \end{aligned}
$$

Every nonempty even mask has coefficient one in $w$. The restored solution replaces the sum of the $L_T$ by $-\sum_{|T|=1}L_T$, giving $f+u=-W_\varnothing$. The equalities hold as marked lists by collecting each $(T,i)$, before forgetting totals.

The primal and transpose computations use identical columns and rows, with all 80 nonzero target rows of $-d^\sharp f$ inside.

| Allowed changes | Columns | Outside rows | Rank | Outside rank | Covered | Result |
|---|---:|---:|---:|---:|---:|---|
| 75 changes and ten three-set deletions | 85 | 370 | 85 | 85 | 0 | Six-row separator |
| Also the full-set deletion | 86 | 370 | 86 | 85 | 1 | 31 nonzero coefficients |
| Also all singleton deletions | 91 | 380 | 90 | 89 | 1 | Original solution restored |

With the outer sign absorbed into each coefficient, use the two differences at the even sets along $0,01,012,0123,01234$. Each reads the difference of the ordinary coefficients on one common marked row plus the corresponding difference on two private alternative rows. The negative of the sum reads one on the target, kills changes of marking, and reads $v_{31}-v_1$ on $\sum_T v_T L_T$ in decimal mask notation. The [witness](mixed-lifts-witness.json) records this functional and an independent transpose solution. Neither obstructs the enlarged family. The narrow solve succeeds if only inside rows are kept. Flipping the sign of $L_{31}$ in the actual solution also passes the inside rows but leaves 20 exterior errors.

With $x(t)=131,182$ use both configurations and all twenty crossed triples on their common pencils. The full rank on 320 positions is 291 with 29 kernel directions covered. Dropping the twenty old positions and every equation touching them leaves rank 272 on 300 positions, with all 28 relative directions covered.

~~~sh
python -X utf8 -IB roadmap/mixed_curve.py
python -X utf8 -IB roadmap/pencil_invariants.py --all
python -X utf8 -IB roadmap/mixed_lifts.py --replay roadmap/mixed-lifts-witness.json
python -X utf8 -IB roadmap/mixed_overlap.py
~~~

## 3. Arbitrary size with general fibres at one root

For any fixed noncyclic root $P$ of sum zero take $n\ge4$ general distinct fibres. Switch **all** marked three-subsets $A$, using $m_A=-\sum_{i\in A} r_i$. At that pencil keep its three core rows and $Y_Q+[r_\ell]$ for every marked extension $Q=A\cup\{\ell\}$. Each extension uses the common fifth pair from §1. Take every triple on each list, including two and three auxiliary rows.

**Proved on a nonempty open in the fibre parameters.** The $81\binom n4$ marked quartics are a basis of $K$ on this support. The [separation proof](mixed-paper/star.tex) isolates each added difference by a quadratic character on the ordered-fibre curve. Its branch set on $E$ has sum $2m_A$. Cross-slot coincidences would force it to be a union of two complete root fibres. Generic independence is used for a finite set of inequalities. All triples with two or more auxiliary rows have singleton switch classes. For one auxiliary row, deletion at a core and that row identifies the three oriented coefficients and switching identifies them between the four lists of $Q$. Subtract the resulting quartics. Deletion then kills all core triples and switching kills the root. See [the coefficient proof](mixed-paper/star-proof.tex).

**Evidence on specific fibres.** Add fibres at 7 and 14 in order. Trace alone identified conjugate auxiliary points and gave spurious signs. Use trace and anti-trace on the curve and its twist, and only integral formulas on the centered rows.

| Root fibres | Positions | Equation rank | Quartic rank | Missing |
|---:|---:|---:|---:|---:|
| 4 | 2164 | 2083 | 81 | 0 |
| 5 | 22690 | 22285 | 405 | 0 |
| 6 | 118820 | 117605 | 1215 | 0 |

~~~sh
python -X utf8 -IB roadmap/pencil_star.py --size 4
python -X utf8 -IB roadmap/pencil_star.py --size 5
python -X utf8 -IB roadmap/pencil_star.py --size 6
~~~

## 4. The open equation

The [common-pair proof](mixed-paper/special.tex) places $L$ arbitrary signed triples on secondary lists of any prescribed pencil, with at most $6L$ root fibres. A general simultaneous translation gives six ordered common pairs, grouped into three unordered pairs. The new marked points are fresh by comparing unordered-difference maps of degrees six and 54. This covering uses only auxiliary triples, so a nonzero cycle necessarily forces special coincidences. Moreover quartics incident to any fixed finite list of pencils span a proper subspace even of $R_5$. These statements explain why the open in §3 does not suffice for [moving pencils](PENCIL-MOVING.md).

On finitely many formal supports retain the indicated signs and only the prescribed switches. Let $D_0$ be their formal combined equation, $p$ identify actual triples, and $J$ identify actual equation rows. Then $JD_0=(\partial,\pi)p$. The [remaining equation](mixed-paper/conclusion.tex) for $px\in K$ is

$$
                    pk=0,\qquad D_0 k=D_0x .
$$

This must hold after some **finite** enlargement. The allowed $k$ are generated by zero positions and signed differences between positions with the same actual triple. Subtracting $k$ gives the formal filling. Conversely each pentad can be included as one more formal support. This gives another formulation, with no bound or proof of general solvability.

## 5. Formal and computational scope

The [Lean project](../lean/BeilinsonSoule.lean) checks additive identities, incidence exactness, the explicit corrected arrays, the separator, the descent with attachment hypotheses and the identification criterion. It does not construct elliptic schemes or their $K$-groups. The manuscript contains the geometric proofs. The Python scripts reconstruct the signed geometric examples. All use the [focused RE2 revision](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee) at the sibling path when an engine is needed. The [cyclic audit](CYCLIC-AUDIT.md) is separate.

~~~sh
cd lean
lake build BeilinsonSoule
python -IB verify_incidence.py ../../check
~~~
