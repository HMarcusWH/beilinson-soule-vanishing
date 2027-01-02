# The stable diagonal image

A loop contribution can be a product class. The primitive condition is imposed on the **sum** in the ambient general linear group. This distinction prevents a direct appeal to vanishing of the higher primitive homology of an abelian group.

The Lean files [TorusWeight](../TorusWeight.lean) and [TorusExclude](../TorusExclude.lean) handle this issue over every field. Throughout, homology has rational coefficients. Let $D_r$ be the group of invertible diagonal matrices. If a positive-degree primitive class becomes an image of $H_d(D_s)$ at any rank $s$ after padding, its stable Adams eigenvalue is $2^d$. Consequently the entire stable diagonal image can be removed from the loop test at any weight $q\ne d$.

## Why the conclusion holds for sums

Let $f:A\to H$ be a homomorphism from an abelian group. Write $\sigma(a)=a^2$. The [product comparison](../GridDetect.lean) identifies the test for being a boundary in a product with a test in a complex of pairs of chains. It uses equivariant contractions in both directions. The choice of linear sections for the rational boundary maps disappears on homology.

On $H_j(A)$ the endomorphism $\sigma_*$ is multiplication by $2^j$. The [induction](../GridPower.lean) uses the reduced diagonal. In degree $j>1$ the difference from multiplication by $2^j$ is primitive by induction in both positive factors. The abelian primitive vanishing theorem kills it. Degree one follows from additivity.

Suppose $f_*a$ is primitive. In bidegree $(i,d-i)$ with $0<i<d$, replacing the first $f$ in the reduced diagonal by $f\sigma$ multiplies that component by $2^i$. Every component was zero already. The [twisted relation](../GridTwist.lean) therefore holds even if $a$ fails to be primitive.

For the inclusion $D_r\to\mathrm{GL}_r(F)$ there is a simultaneous permutation of tensor coordinates giving

$$
g\otimes g \cong g^2\oplus \bigwedge^2g\oplus\bigwedge^2g
\qquad (g\in D_r).
$$

[The entry proof](../TorusEntries.lean) uses the ordered diagonal, upper and lower pairs. Applying the twisted relation to the two blocks $g^2$ and $\bigwedge^2g\oplus\bigwedge^2g$ gives

$$
(\mathrm{tensor})_*x=2^d x+2(\bigwedge^2)_*x
$$

in stable primitive homology. Subtracting twice the exterior-square term is exactly the repository's definition of $\psi^2$.

## Applying the test

The [submodule](../TorusImage.lean) consists of all chains whose image at some padding differs from a diagonal cycle by a boundary. The padding rank can be different for every summand. Two ranks have a common upper bound. Changing basis acts trivially on homology. The submodule contains all chains that become boundaries after padding.

[TorusCircuits](../TorusCircuits.lean) demands a component whose image survives modulo this submodule in every test. By [finite-index transfer](../TorusVirtual.lean), such a component has no finite-index subgroup whose representation becomes simultaneously diagonalizable after padding. The transfer and change-of-basis steps can be different for each component. The earlier virtually free exclusion applies to the same detecting component.

This is a necessary condition on a counterexample. There is no proof here that all loop representations can be simultaneously diagonalized. The distinction between the primitive model and Quillen K-theory is recorded in [the main guide](README.md).
