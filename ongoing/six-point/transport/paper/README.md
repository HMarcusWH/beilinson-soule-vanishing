# A bounded-rank cycle criterion for rational Beilinson–Soulé vanishing

[Read the paper](Bounded-rank-cycles.pdf) · [LaTeX source](Bounded-rank-cycles.tex) · [Lean equivalences](../../EdgeTests.lean) · [Kernel checks](../../../../checks/2027-01-01-transport/README.md)

The paper proves a reduction. [Exchange and the rank criterion](../Independent.md) are in Sections 13 and 14. [The finite-field equivalence](../Finite.md) is in Section 12. Sections 9–11 prove the [rank-two and two-term tests](../Plane.md) in degree four and [TwoCircuits](../../TwoCircuits.lean) isolates the unrestricted tests. Sections 15–17 treat [amplification, the determinant criterion and interpolation](../amplification/). Section 18 gives an [index pairing](../Index.md). Section 19 proves [the single-degree criterion](../Degrees.md). Section 20 compares [signed bases](../Comparison.md) with stable primitives. Section 21 proves the [finite-group criterion](../FiniteMoves.md). Section 22 gives a [subgroup lift and a weaker test](../Routes.md) allowing infinite groups. The last filling equation in Section 23 is open. The comparison with Quillen K-theory in Section 2 is external to Lean.

From this directory, compile with `tectonic --untrusted Bounded-rank-cycles.tex`. The vector figure is included. To rebuild it separately use Python with ReportLab installed and run `python -IB draw_corner.py`. The coefficient replay and the Lean audit are independent of typesetting.

[Rank calculation](../Rank.md) · [Exact coefficients](../Newton.md) · [Donor comparisons](../Sources.md)
