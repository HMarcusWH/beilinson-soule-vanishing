# The diagonal relation and the total logarithm coefficient

Research proof for review · 29 December 2026 · [Transition formula](INTERCHANGE.md) · [Homogeneous lemma](HOMOGENEOUS-DIFFERENCES.md)

Now require $f$ also to kill the diagonal relation, the sum over the four choices of distinguished position with the given list order. All hypotheses on positions and projective labels below hold on a single nonempty Zariski open. Use the symbol $H$ for $\operatorname{Hom}(k^\times,\mathbb Q)$. For an ordered triangle of arms $i,j,k$ at distinguished zero and pole sum $p$ set
$$
          S_{ijk}(p)=\beta_{i|jk}(p)+\beta_{j|ki}(p)+\beta_{k|ij}(p)\in H .
$$

**Theorem.** The choices of lifts and coefficients in [the transition formula](INTERCHANGE.md) can be made so that $S_{ijk}(p)=0$ for general $i,j,k,p$. In particular the logarithmic part of (10) there is independently invariant under simultaneous scaling. We retain the possible alternating constant defect in (1).

## 1. Varying the pole of a scalar coordinate

Use four positions $0,i,j,k$ with distinct finite scalar labels $\lambda_a$. The letter $a$ here denotes the actual position. Take the coordinate $t\mapsto 1/(t+z)$ on the scalar line. With position $a$ distinguished, the reciprocal differences of the transformed labels, after common scaling by $-1/(\lambda_a+z)^2$, are
$$
          Y_{ab}+\frac1{\lambda_a+z},\qquad
               Y_{ab}=\frac1{\lambda_b-\lambda_a}\quad (b\ne a).
$$
All these operations preserve projective classes, and a pole sum $p$ for the original list becomes $p-2a$ after translating the distinguished position to the origin.

Apply (10) of [the preceding note](INTERCHANGE.md#4-forgetting-the-auxiliary-position) before and after the change of scalar coordinate. This is possible for all but finitely many $z$ on a common general open. The projective data of the quadruple can be tested using each distinguished position: the images of general positions and a general pole sum are general for each choice, since each corresponding change of variables is invertible. For the zero and nonzero restrictions at the auxiliary anchor one can first vary the original scalar coordinate and then avoid finitely many $z$. In the difference the terms $P$ disappear. Each term involving $N$ depends on only three positions and their original scalar labels. The change in the logarithm with arm $b$ and distinguished position $a$ is the evaluation of its coefficient on
$$
                     \frac{z+\lambda_b}{z+\lambda_a}.             \tag{1}
$$

Subtract the diagonal identities for the two scalar coordinates. Next vary the labels of each of the four positions between two choices independently and take the alternating sum. The two labels used at each position may be taken distinct from all the others. All the terms involving $N$ now disappear. We can also vary the three nondistinguished positions together with their labels. By the [uniqueness of logarithms](HOMOGENEOUS-DIFFERENCES.md) at distinct centres, the coefficient of $\log(z+\lambda_0)$ for the first choice at zero vanishes. This coefficient is, up to a common sign, the threefold alternating difference of
$$
 T_{ijk}(p)=\sum_{\rm cyc}\left(
             \beta_{i|jk}(p)+\beta_{-i|j-i,k-i}(p-2i)\right).
$$
Indeed the contribution from distinguishing the origin is outgoing in (1). Interchanging the origin and the arm reverses both the ordering and the direction in (1). By (8) of [the transition formula](INTERCHANGE.md#3-the-edge-coefficients),
$$
                 T_{ijk}(p)=2S_{ijk}(p)+c_{ijk}
$$
where $c_{ijk}$ is independent of the labels. No assertion about its dependence on the positions is needed.

## 2. Three directions

Fix $\lambda_0$ and use the three independent variables $U=Y_{0i},V=Y_{0j},W=Y_{0k}$. The function $S_{ijk}$ depends on them only through their projective ratio, so it is homogeneous of degree zero in $U-W,V-W$. The threefold difference just proved, with positions fixed, kills the term $c_{ijk}$. The identity holds on a general open in the labels and their three increments. Passing to the two differences and forgetting the independent common translation gives a general open in the two coordinates and the three increments. The directions are $(1,0),(0,1),(1,1)$. By the homogeneous lemma there are homomorphisms to $H$ with
$$
 S_{ijk}(p)=C_{ijk}
       +\chi_{ij;k}(U-V)+\chi_{jk;i}(V-W)+\chi_{ki;j}(W-U),
 \qquad
 \chi_{ij;k}+\chi_{jk;i}+\chi_{ki;j}=0.                          \tag{2}
$$

In fact $\chi_{ij;k}$ is independent of $k$ on a common open. In the previous alternating sum vary $i,j$ only in their labels but replace $k$ and its label by a different general pair. The mixed differences in $U,V$ eliminate all terms in (2) except the first character, and eliminate $c_{ijk}$. Hence $\chi_{ij;k}-\chi_{ij;k'}$ has zero second additive differences generally. Such a character vanishes by the uniqueness argument of the homogeneous lemma. Explicitly it kills
$$
                \frac{(X+u+v)X}{(X+u)(X+v)}
$$
for general $X,u,v$, which contains a cofinite subset of $k^\times$. The factors are unchanged if either difference orientation is reversed since $-1$ is torsion. Comparing via a common general partner removes any extra exclusions on $(k,k')$.

Write $\chi_{ij}$ for this character. Skew symmetry, the sum condition and oddness give
$$
         \chi_{ij}=t_i-t_j,\qquad t_{-i}=-t_i .
$$
For instance choose a single general base position $l$ and put $t_i=\chi_{il}$ on the open of good pairs with $l$. A general choice of $l$ leaves an open of triples in the preceding identities. Average with the negative of its inverted choice. All these statements are for the indices in the resulting open and the pairs in its pair domain.

## 3. Changing the lifts

For $\theta_i:k^\times\to H$ a homomorphism, odd in $i$, add $\theta_i(r)(y)$ to $W^i_r(y)$. This changes the lift defect by the constant $\theta_i(r)(s)$. Restore alternation of the defect by adding constants to the lifts as in the interchange proof. At centre $B$ of the transition this subtracts $\theta_i(X_{j-x}(p))$ from $b_{ij}(p)$, up to a constant in $p$. With $Y_x$ the auxiliary scalar label in reciprocal coordinates,
$$
 X_{j-x}(p)=\frac{Y_i-Y_x}{Y_i-Y_j}.
$$
Hence the change in $\beta_{i|jk}$ can be taken to be exactly
$$
      \theta_i(Y_i-Y_j)-\theta_i(Y_i-Y_k).
$$
Choose $\theta_i=-t_i$. The cyclic sum of the changes cancels the three nonconstant terms in (2). We are left with $S_{ijk}=C_{ijk}$.

For four general positions and a single general pole sum, the alternating deletion sum of $S$ vanishes by (7) of the preceding note. Indeed each $b_{ij}$ occurs with both signs. The constants $C_{ijk}$ therefore have zero deletion sum. Choose a general base position $l$ and put $D_{ij}=C_{lij}$. Then $C_{ijk}=D_{ij}+D_{jk}+D_{ki}$ for general triples. Take the odd part in positions and subtract $D_{ij}/2$ from $b_{ij}$. This is an allowed change since only differences in the pole argument enter the transitions. The change to $S$ is $-C_{ijk}$, proving the theorem.

**Open domains.** The functional equations here are identities for every tuple in an open, with no passage to equality at missing inputs by continuity. In applying the homogeneous lemma fibrewise in the position parameters, one needs an open jointly in parameters and ratios. Its proof can be used uniformly: restrict to the open of directions where the given translated difference equation has a dense fibre of increments, and use the extension argument there. The excluded directions are cut out by the coefficients in the increments of the defining open conditions. For the specific use in (2) one can also extend equality to this same open directly, as follows. In the three-direction difference at a fixed point of this open the other seven vertices can all be made general since none of the three directions is radial at a triple of distinct labels. Subtract the character answer. Only the value at the fixed point remains. This works independently of how the original exceptional directions for the character answer vary with the parameters.

**Remaining issues.** The proof controls the total logarithm coefficient. It does not by itself identify each coefficient with the [pointwise period](LOG-PERIODS.md), remove the constant multiplier of the lifts, or pass from general triples to arbitrary chains.
