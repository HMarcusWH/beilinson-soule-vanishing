# Denominators in the simultaneous switch correction

29 December 2026 · Research proof for review · [Closed lifts](CLOSED-SWITCHES.md#4-a-simultaneous-exceptional-coordinate-correction) · [Earlier panel calculation](ALPHA11.md)

Use the signed orbit of 540 switches, the 1080 marginal equations and the sixty exceptional-coordinate equations of the closed-lift calculation. Write $Ax=b$ for the resulting $1140\times540$ integer system with right side one at the indicated oriented switch, zero elsewhere, with the column orientations fixed as there.

**Proposition.** The minimum positive $d$ for which $Ax=db$ has an integral solution is two. On the invariant subspace of the signed action described below it is eight. In particular averaging preserves rational solvability but can increase the denominator of a witness.

## 1. Full system

Double the [rational correction](closed-switch-witness.json) of the closed-lift proof. All entries are now integers. For necessity add the [54 rows on this list](switch-parity.json), numbered from zero in the full matrix. There are 35 marginal rows, all fifteen leading coordinates and four of the forty-five other coordinates. Every column sum is even. The right side is $d$. Thus $2\mid d$. The row sum of the left sides, divided by two, is
$$
\begin{aligned}
 &-x_{26}+x_{57}+x_{59}+x_{67}-x_{180}+x_{222}+x_{223}+x_{228}\\
 &+x_{249}+x_{285}-x_{302}+x_{325}+x_{344}+x_{349}+x_{355}+x_{356}\\
 &+x_{374}+x_{393}+x_{396}+x_{404}-x_{405}+x_{425}+x_{435}+x_{445}.
\end{aligned}
$$
This checks an integral obstruction even if some row has a negative incidence sign. The [Lean proof](../lean/BeilinsonSoule/FullRows.lean) gives each of the 1140 equations in order, groups them in blocks of twenty, and verifies the integer solution as well as divisibility for every assignment. The digit expression in that file stores the entries of the doubled solution with a fixed offset. The independent enumeration from geometric conventions to the 1140 formal rows is a Python calculation.

## 2. Restricting to signed symmetries

Use the original six slots in three pairs. Act on linear forms by the exchange of the first two slots, exchanges of adjacent pairs, and the reflection
$$
            l\longmapsto l-\tfrac13\big(\textstyle\sum_i l_i\big)(1,1,1,1,1,1).
$$
The reflection applies the switch at the three selected entries and centers again. A point difference in the orbit has coefficient sum divisible by three, as is also tested in every application. At a canonical chart apply the map, then normalize the ordering and translation with their signs. Multiply the resulting signed action on switch coordinates by its sign on the target column. Thus each generator fixes that column with coefficient one. This describes the restriction independently of any choice of coefficients for a solution.

The action has 22 orbits. Ten are forced to zero by a returning negative sign. The twelve remaining orbits, in order of least column number, have sizes
$$
               24,16,12,1,48,48,96,48,24,48,8,8.
$$
Write $A,B,C,D,E,F,G,H,I,J,K,L$ for the values at their first columns. The repeated use of $A$ here denotes the first coordinate. Signs at the remaining columns are propagated along the generators. After substitution, 357 equations vanish identically. Up to simultaneous negation of the two sides the other rows give the following sixteen equations, with one column on each side of the display.
$$
\begin{aligned}
 A+2B&=0 & A-2H&=0\\
 2A+C&=0 & G-I-J&=0\\
 2C+D&=0 & I+K&=0\\
 E+2F&=0 & B+H&=0\\
 C-2E&=0 & F+G&=0\\
 A+E&=0 & F-J-L&=0\\
 G+H&=0 & D&=d\\
 E-2G&=0 & L&=0 .
\end{aligned}
$$
The first three equations give $D=-8B$. The vector
$$
              (2,-1,-4,8,-2,1,-1,1,-2,1,2,0)
$$
meets every equation with $d=8$. Expanding it on the 540 columns gives 373 nonzero coefficients. Every coefficient in the first lower bound and both restrictions can thus be checked by row additions.

## 3. Replay

Use [the alpha.11 installation](ALPHA11.md#4-replay). The unrestricted proof uses the project Lean version. The two restricted decisions use the release's signed simultaneous lift over the integers and its pinned Lean 4.37.1 compiler, and are also checked in the project on Lean 4.35.0.

~~~sh
python -X utf8 -IB roadmap/closed_panels.py
python -X utf8 -IB roadmap/closed_integer.py
python -X utf8 -IB roadmap/closed_panels.py --engine ../RE2-alpha11 --out ../alpha11-closed --solver ../re2-target/release/encabulator-solver --lean "$LEAN437"
cd lean
lake build BeilinsonSoule
python -X utf8 -IB verify_incidence.py ../../check
~~~

Use a new output directory and append the solver suffix on Windows. The native run issues a separator of modulus eight for $d=4$ and a positive solution for $d=8$. Both proofs are checked again against the requests. Changing the tensor order on one signed equation is rejected. The projection table records all 1140 signed row reductions and the assignment of the 540 variables. The [restricted Lean declarations](../lean/BeilinsonSoule/Restricted.lean) check the two reduced systems. The full integer declarations check the original system independently. These bounds concern the specified auxiliary correction in the universal ordered orbit. They do not give a denominator bound for arbitrary geometric quartic generation.
