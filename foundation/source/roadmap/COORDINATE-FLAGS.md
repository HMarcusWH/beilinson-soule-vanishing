# Two filtrations on the coordinate calculation

29 December 2026 · Research check and proof · [Local symbols](LOCAL-SYMBOLS.md) · [Earlier tool version](ALPHA11.md)

The [absolute shtuka integration](https://github.com/HMarcusWH/Riemann-Encabulator-2/pull/74) adds two public solver goals for joint flags and all page ranks. We use both on the coordinate gluing problem. We keep the original ordered basis and compare the rank decisions against the older quotient calculations. The result below is a finite-dimensional theorem for **every** homogeneous degree. It concerns coefficient gluing on the normal crossing divisor. The ordinary Milnor group on the uncompleted ring requires a further argument.

## 1. Filtration by contact with a linear form

Let $r\ge2$ and let $d\ge1$ be a homogeneous degree. Work over a field. In the coordinate problem $r=m+1$ and the tangent variables are $x_1,\ldots,x_r$. The equation $f(T)=\sum x_i$ identifies the initial form of the base parameter with $\tau=x_1+\cdots+x_r$. We allow $\tau=\sum c_i x_i$ nonzero. Put
$$
   C^p(d)=\bigoplus_{|I|=p} k[x_j\mid j\notin I]_d .
$$
Thus the $p=0$ summand is the ambient ring in degree $d$ and $p=1$ gives all component restrictions. Use the alternating differential which adds one index, sets the corresponding variable to zero and multiplies by $(-1)^u$ where $u$ is the number of smaller indices already present. On each face use the decreasing filtration by divisibility by the restricted $\tau$. If its restriction is zero the only positive filtration subspace is the zero space. Give exact divisibility order $i$ grade $ei$ for a fixed positive integer $e$. In particular $e=1$ is the ordinary filtration. An arbitrary spacing is a reindexing.

Write $a$ for the number of nonzero $c_i$ and $h=r-a$ for the number of omitted coordinates. Adopt the convention that a binomial coefficient with nonnegative upper entry is zero if the lower entry exceeds it.

**Theorem.** The cohomology is concentrated in degree zero and has dimension $\binom{d-1}{r-1}$. On the spectral sequence of this finite filtration, every differential of positive page number vanishes except possibly $d_e$. If $a=1$ it also vanishes. If $a\ge2$, its rank is
$$
                    \binom{d-1}{h}.                              \tag{1}
$$
In detail, for each tuple of strictly positive integers on the $h$ omitted coordinates whose sum $t$ is less than $d$, there is one differential of rank one from cohomological degree $a-2$, filtration $e(d-t-1)$, to degree $a-1$, filtration $e(d-t)$. For $h=0$ use just the empty tuple with $t=0$.

**Proof.** In the ordinary complex a fixed monomial contributes the augmented cochains of the simplex on the indices missing from its support. When at least one index is missing, toggling that index with the usual sign contracts these cochains. Otherwise the monomial occurs in degree zero only. The remaining monomials are the degree-$d$ multiples of $x_1\cdots x_r$, giving the dimension stated.

First suppose all coefficients are nonzero and $e=1$. At grade $i$ with $0\le i\le d$ use multiplication by $\tau^i$ on faces with at least one variable. Write $q=d-i$. For $q>1$ the associated graded complex is the cokernel of an injective chain map
$$
                 C(q-1)\xrightarrow{\ \tau\ } C(q).
$$
Indeed, the restricted linear form is nonzero on each nonempty set of remaining variables, and both degree pieces at the last intersection are zero. The only possible cohomology of this cokernel is in degree zero, the quotient of the supported monomials by multiplication by $\tau$.

For $q=1$ the source must be $C(0)$ with its last term $k$ in degree $r$ discarded. Denote the truncated complex by $U$. It has just one cohomology group, $k$ in degree $r-1$, by exactness of $C(0)$. The complex $C(1)$ is acyclic since $r\ge2$. The grade $d-1$ cokernel therefore has a single class in degree $r-2$. Finally the last grade $d$ is exactly $U$. Its unique class is the target of the preceding class under $d_1$. Explicitly take a generator $u$ in degree $r-1$ of $U$ modulo boundaries. In $C(1)$ choose $v$ with $\delta v=\tau u$. The lift $\tau^{d-1}v$ has differential $\tau^d u$. This proves the claimed differential with its actual lift. The classes in degree zero at the other grades lift to closed supported polynomials. Multiplying every grade by $e$ changes the nonzero page from $1$ to $e$.

For the general linear form, fix all exponents of its omitted variables. If even one is zero the contraction toggling that index preserves the filtration, so even the associated graded complex is acyclic. Otherwise those indices can never be added and the remaining summand is the all-nonzero case with $a$ variables and degree $d-t$. In remaining degree zero the complex is $C(0)$ and is acyclic in filtration zero. For $a=1$ and positive remaining degree there is only one degree-zero term and no differential. For $a\ge2$ each positive remaining degree gives one of the differentials above. Counting the tuples by partial sums gives (1). $\square$

## 2. Joint positions

For two nonproportional forms in $n$ variables, the joint multiplicity of the two exact orders $(i,j)$ on homogeneous degree $d$ is
$$
       \dim k[y_1,\ldots,y_{n-2}]_{d-i-j}.
$$
Indeed, take the two forms as the first two variables and count monomials. Negative degrees have dimension zero. A polynomial algebra in zero variables has just the constants. Proportional forms have only diagonal pairs. A zero form gives just grade zero on its side. These statements also hold after restriction to each face with the restricted coefficients. The positions are obtained by subtracting the first grade from the second. The ordered subspaces matter. The dimensions of the two flags separately do not distinguish a proportional pair from an independent one.

This calculation follows the joint comparison in [gln, jet filtrations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/Shtukas/Defs.lean) and [the joint law](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Flag/JointLaw.lean). The finite computation uses only linear algebra over the rationals. It does not import any existence assertion about arithmetic shtukas.

## 3. Source and replay

Use [RE2 at ac628d3f](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ac628d3f2a0b1d5677eea024803db377e81c9153) for this computation. The [kit guide](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/ac628d3f2a0b1d5677eea024803db377e81c9153/research/kits/shtuka/KIT.md) gives toolchain and source checks. Use Git LF bytes, including for the source hash manifest. Build with Cargo from the new checkout. Run these four commands at its root, with the path of its new solver and Lean 4.37.1.

```sh
cargo build --locked --release --manifest-path companions/mcp/native/Cargo.toml
python3 -X utf8 -IBS research/kits/shtuka/run.py --re2 .
python3 -X utf8 -IBS companions/solver/tests/test_flag_ranks.py --solver "$SOLVER"
python3 -X utf8 -IB companions/solver/tests/test_lean.py "$LEAN"
```

From the present repository with the pinned Python dependencies, use a fresh destination.

```sh
python3 -X utf8 -IB roadmap/coordinate_flags.py --engine ../RE2-shtuka \
   --solver "$SOLVER" --out ../as-coordinates
```

[The calculation](coordinate_flags.py) constructs every original differential on the monomial basis, including alternating signs. It checks $D^2=0$. Replacing one coordinate by the restricted linear form gives an invertible chart $V$. Put $A=V^{-1}DV$. To handle the twelve-generator page limit, the code also constructs a filtered basis $P$ of pairs and closed singletons. It checks invertibility, all grade inequalities, degree and grade multiplicities, and $AP=PJ$ for the split differential $J$. These checks give equality of the filtered complexes including the inverse change of basis. Blocks of twelve never cut a pair in half. The saved frame for each input contains the full matrices and labels. The conjugation and the gluing of blocks are checked by the Python calculation.

Five small inputs go to the solver directly in their charts. Eight larger inputs use the exact split comparison. On each submitted complex the earlier quotient-and-lift code recomputes every page in range. The new native output and independent checker must agree with the resulting evidence, including zero cells. All 42 complexes, 144 page checks and 14 joint flags passed. Altering a page cell or a flag quadrant failed replay on every one of the 56 receipts. The upstream cross-comparison also passed its 418 native checks, including 378 complexes and 1,660 pages.

| Coefficients | Degree | Spacing | Ambient dimension | Rank at zero | Positive page rank | Final dimension |
|---|---:|---:|---:|---:|---:|---:|
| $(1,1,1)$ | 1 | 3 | 12 | 5 | 1 | 0 |
| $(1,1,0)$ | 1 | 3 | 12 | 6 | 0 | 0 |
| $(1,1,1)$ | 3 | 1 | 25 | 11 | 1 | 1 |
| $(1,1,0)$ | 4 | 3 | 33 | 12 | 3 | 3 |
| $(1,0,1,0)$ | 4 | 1 | 129 | 61 | 3 | 1 |
| $(1,1,1,1,1)$ | 1 | 2 | 80 | 39 | 1 | 0 |

For three variables and ordinary spacing the basic delayed differential can be read off without matrices. Take the component tuple $(0,x_3,-x_2)$ in degree one, using the face order $1,2,3$ and coefficients all one. Its restrictions differ by $x_3$ on $(1,2)$, $-x_2$ on $(1,3)$ and zero on $(2,3)$. This particular image is the coboundary of a constant tuple times $\tau$ only if the corresponding three scalar differences sum with signs to zero. They give $1-(-1)+0=2$, so over the rationals it detects the late differential. A single nonzero component $x_3$ in the second slot works over any field.

These are checks of linear gluing. Even all its homogeneous degrees together do not certify injectivity on algebraic $K_2$. The [completion comparison](LOCAL-SYMBOLS.md#completion-and-separation) explains the distinction.
