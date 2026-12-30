# Audit of the cyclic cutoff and the two moving parameters

29 December 2026 · [Cyclic proof](CYCLIC-QUARTICS.md) · [Second calculation](cyclic_audit.py) · [Moving pencils](PENCIL-MOVING.md)

**Scope.** These checks concern the single cyclic pencil for quartic generation, and moving an arbitrary mixed representative into an open. The latter is not a filling. The new cutoff argument below replaces the restoration-of-multiplicities step. No stored evidence changes.

## 1. The transfer cutoff can start at degree 19

Use $J_i,H_i,D_i,L',L$ from [CYCLIC-QUARTICS §2](CYCLIC-QUARTICS.md#2-degrees-at-least-21). The regularity step uses a free module in degree zero. Restrict the variables to the span of the ideals. Removing the factor $I_v$ from every product gives a module $M_v$ with $I_v M_v\subseteq M\subseteq M_v$, since that factor occurs at most once in the weakened products. The sum of the ideals is the homogeneous maximal ideal. The induction parameter for [Derksen and Sidman, Corollary 3.7](https://arxiv.org/pdf/math/0211279#page=7) is the number of linear ideals, at least two in the induction step. A free summand or a single linear ideal gives the base case. Thus the bound twelve applies to the submodule. For the quotient it is eleven by [Lemma 2.2(c)](https://arxiv.org/pdf/math/0211279#page=3). Its maximal-ideal torsion therefore has no component in degrees at least twelve. One must first establish the local membership in the cited proof. Regularity by itself would not imply it.

**Improvement.** In any rank $L'_d=L_d$ for all $d\ge19$. Indeed keep the six endpoint factors and write the two complementary frames as $A,B$. The problem in the other factors is

$$
 \mathfrak m^9 H_AH_B\ \subseteq\ D_AH_B+H_AD_B .
$$

Any three distinct directions in the two frames span in each embedding. For three in one frame this is the basis property. Two in one frame and one from the other suffice since each direction of the other frame has three nonzero coordinates. These facts follow by carrying one frame to the axes in [the direction table](CYCLIC-FRAMES.md#1-four-frames-of-directions). They hold on every copy and after conjugation. Thus any one linear factor can be expanded using any three distinct direction ideals among the six.

Start with counts $(1,1,0)$ in each frame, up to permutations. Expand the next nine factors one at a time in directions whose counts are below three. Stop on reaching two counts of three in one frame. This gives the desired product since the other frame still has two positive counts. Until stopping at least four directions are available. After the nine steps, any summand still untreated has total count thirteen, each count at most three and at most one three in either frame. The only possible patterns up to exchange and permutations are

$$
 (3,2,2)\mid(3,2,1),\qquad (3,2,2)\mid(2,2,2).
$$

- In the first pattern expand the **single factor** in the last position in the three directions currently having count two. Each term reaches a second three in some frame, and the frame losing that factor still has two positive counts.
- In the second pattern take one factor from the last position on the right. Expand it using the two count-two directions on the left and one of the other directions on the right. The first two choices finish, and the last gives precisely the first pattern.

This proves the inclusion and hence the improved cutoff. It does not claim optimality. The original eleven-step argument was also sufficient. The improvement allows interpolation only through degree 17, since degree 18 is even. The full degree-19 calculation remains a check of the overlap.

## 2. An independent character count and a second prime

For each pair of partitions $\lambda,\mu$ use [the two embeddings and signed row action](CYCLIC-QUARTICS.md#3-low-degrees-in-arbitrary-rank). Here is a different way to count the domain in the two rank tests. It avoids choosing a basis modulo the bilinear relations.

For a permutation with cycle lengths $c=(c_1,\ldots,c_r)$, retain a subset $B$ of its cycles. Define $h_a$ by

$$
 \sum_{a\ge0} h_a t^a=\prod_{j\in B}(1-X_jt^{c_j})^{-1}
       \quad\text{in}\quad
 \mathbb Z[X_j:j\in B]/(X_j^3-1:j\in B).
$$

Use $h_a=0$ for negative $a$. Set $s_\lambda=\det(h_{\lambda_i-i+j})_{1\le i,j\le3}$ and similarly for $\mu$. In the monomial transformation each complete cycle contributes its phase product $X_j$. A cycle cut by a zero coordinate contributes only zero eigenvalues. The determinant is the Schur character by the Jacobi–Trudi formula. Equivalently for the generators in §3 the character is the product of the symmetric powers in the first column and its two-row minors, times the determinant power, minus the same product for the shifted exponents in the relation. This is the three-variable determinantal identity. The trace is polynomial in the matrix, so singular substitutions are allowed.

Inclusion-exclusion for positive support keeps a full cycle with weight one. Its proper subsets have total signed weight minus one. Average the phases independently. The other embedding has inverse phase, so the two coefficient vectors pair by their ordinary dot product. The required dimension is

$$
 \frac16\sum_{\sigma\in S_3}\operatorname{sgn}(\sigma)
 \sum_{B\subseteq\mathrm{cycles}(\sigma)}(-1)^{r-|B|}
          \sum_{\nu\in(\mathbb Z/3)^B}[X^\nu]s_\lambda\,[X^\nu]s_\mu .
$$

**Why the two tests suffice.** Write $V$ for the signed, all-slots subspace in the polynomial realization. Both signed averages are Hermitian projections by unitarity, and the support projection is orthogonal on monomials. The compression $D=P_V P_G|_V$ has the same kernel as $P_G|_V$ since $\langle x,Dx\rangle=\|P_G x\|^2$. The column actions commute with $D$, including the support projector written as inclusion-exclusion. Thus $D$ preserves a fixed highest-weight space. Its image lies in the kernel of the four-slot transpose by the inclusion of images in [§1](CYCLIC-QUARTICS.md#1-a-four-slot-operator). The resulting *upper* bound on the sum of ranks is the computed domain dimension. Two separate *lower* bounds reaching that dimension force equality. Adding ranks of unrelated matrices without the image inclusion would not be sufficient.

Run from the root using the [pinned RE2 revision](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee).

~~~sh
python -X utf8 -IB roadmap/cyclic_quartics.py --full --engine ../Riemann-Encabulator-2
python -X utf8 -IB roadmap/cyclic_audit.py --full --engine ../Riemann-Encabulator-2
~~~

Of 918 tested pairs, 834 have nonzero dimension. Every character count agrees with the original formula. The second run reuses the operators but rebuilds sample points with a different seed, uses $p=2017$ and $z=1722$, and uses FLINT for modular rank. The ranks are lower bounds over characteristic zero by reduction of minors. No absence of a polynomial identity was inferred from unsuccessful random testing.

| Degree | Pairs with positive dimension | Dimension | Signed rank | Four-slot rank |
|---:|---:|---:|---:|---:|
| 7 | 5 | 5 | 3 | 2 |
| 9 | 19 | 32 | 13 | 19 |
| 11 | 40 | 132 | 44 | 88 |
| 13 | 75 | 449 | 135 | 314 |
| 15 | 144 | 1303 | 365 | 938 |
| 17 | 215 | 3366 | 907 | 2459 |
| 19 | 336 | 8010 | 2109 | 5901 |

## 3. From local membership back to finite chains

In [§5](CYCLIC-QUARTICS.md#5-returning-to-finite-chains) the exceptional set of characters is controlled by full frames whose three direction subgroups together have finite index. What is required here is a **finite set** of characters, with no closure under multiplication needed. Restrict the free source lattice to the common kernel of the finitely many pullbacks through the four-slot maps. Each pullback has finite image. The sublattice still spans after complexification. Thus the prescribed moment corrections can be made with every term evaluating to one at each exceptional character in every output component. Without that property, vanishing of the ordinary moments alone would not give vanishing of the Taylor coefficients there.

For a vector in this sublattice the multiples $0,\ldots,17$ give independent moment coordinates by Vandermonde, including the factorial factors in characteristic zero. Pure powers span by polarization. All needed tensors are in finite dimensions for the fixed input. Only finitely many chains are used at this step. After subtraction the odd terms below 19 vanish, the even terms vanish by inversion, and §1 above treats degree at least 19. At any order of truncation a subgroup generator becomes a linear form times a unit in the logarithmic coordinates, or a unit if the corresponding character is nontrivial. Thus membership holds in **all** truncations of the local quotient. The ring is a finite product of Laurent polynomial rings over the complex numbers. Its localization is Noetherian and the quotient module is finite. [Krull intersection, Stacks Lemma 10.51.4](https://stacks.math.columbia.edu/tag/00IP) now gives local membership in the actual module. Use [the other local eliminations](CYCLIC-FRAMES.md#3-local-calculation-away-from-finitely-many-characters) at the remaining characters. Global membership follows by taking a maximal ideal over the annihilator of a putative nonzero class. Module membership is by finite sums, and solving the final rational system on that finite support descends the coefficients to $\mathbb Q$. This is the step that avoids interpreting a formal series as a finite filling.

## 4. Two different uses of a fresh point in moving pencils

In [PENCIL-MOVING §3](PENCIL-MOVING.md#3-obtaining-the-restricted-lift), make the intermediate triples agree literally, transporting the entire remaining path with signs. One auxiliary point $t$ works along a **whole path**, because it must meet only finitely many open conditions. Its added row at an intermediate vertex is then exactly the same from the two incident edges. The edge contributions there have opposite coefficients. A negative loop can have a final signed transport and is taken with the indicated half coefficient. The argument does not require the auxiliary point to be fixed by that transport.

In [§2](PENCIL-MOVING.md#2-moving-with-a-restriction-on-switches) take a literal representative of the resulting restricted deletion cycle at one pencil using signed averaging over the finite stabilizer. Append the **same** new fibre through $s$ to every term at this pencil. On an ordered triple $z$, $\partial(z*s)=(\partial z)*s-z$, so this operation gives exactly minus the entire deletion cycle. The different restrictions on marks are finite again. Allowing an independent $s$ per term would leave uncontrolled pair contributions. This verifies the two uses of common auxiliary choices, without assuming the switch equation on the individual pencil.

~~~sh
python -X utf8 -IB roadmap/cubic_circuits.py --engine ../Riemann-Encabulator-2
python -X utf8 -IB roadmap/cyclic_frames.py --engine ../Riemann-Encabulator-2
python -X utf8 -IB roadmap/pencil_moving.py
~~~

The cyclic lifts and the finite sign calculations give no uniform termination proof for arbitrary mixed pencils. See [the finite mixed results](MIXED-LIFTS.md).
