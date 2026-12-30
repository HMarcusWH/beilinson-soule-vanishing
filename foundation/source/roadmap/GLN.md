# What transfers from constantterm/gln

29 December 2026 · Source audit and mathematical crosswalk · [Signed shuffles](UNSHUFFLE.md) · [Hankel criterion](HANKEL.md)

I used the [source tree at 9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). There are three useful ideas here. They lead to a finite rank test and a restriction on a proposed weight argument. I found no statement in this snapshot that supplies a vanishing theorem for higher rational $K$-groups of fields in Adams weight $q$.

## 1. Which statements are present?

The distinction between two different comparison maps matters even at $q=2$.

- [Results.Main](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L223) collects Hasse–Weil, projector, motive and tensor statements. In the [challenge specification](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25991-L26009) an algebraic family is a family of $\ell$-adic linear maps obtained from a finite sum of correspondences. A morphism is such a family cut down by projectors. In [HomologicalMotiveRealisations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L26040-L26050) the indicated injection has domain the space realizing an object and image the range of its projector. It would be circular to use this as injectivity of a realization on classes of codimension-two cycles **modulo higher boundaries**. Equality of families of operators is already built into the first category. In particular there is no map with source $\mathrm{CH}^2(F,4)_{\mathbb Q}$ in that assertion.
- The [Tate twist statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24293) controls subquotients in a realization. The [high degree theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HighDegreeVanishing/Main.lean#L14) uses number fields, level structures of bounded cardinality, a prime $p$ and a power of $p$ on specific chain objects. Its variable measuring depth cannot be identified with $n-2q$.
- [Chow rigidity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Curves/ChowRigidity/Vanishing.lean#L20) treats the value of a derivation on a lifted constant. Nothing in that statement supplies the needed simultaneous lifting of several marked cubic pencils. The remaining geometric equation is stated in [COMPANION-DEFECT](COMPANION-DEFECT.md).

The displayed specification is a convenient side-by-side reference. For declarations actually used by the external library, follow the imports from Results.Main. The external challenge file itself contains proof placeholders and is outside both result import closures. No theorem from that library is assumed in our arguments.

## 2. Transfer the proofs' ideas

### A. Keep the filtration and the separation argument distinct

[Power maps](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/CoveringTowers/Exponent/Adams.lean#L38-L88) act by a scalar in each quotient of the augmentation filtration. The proof of `eq_augmentation_of_map_powerMap` uses both the distinct scalars and separation by powers of the ideal. [The diagonal calculation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Arakelov/FlagBundles/DiagonalWeight.lean#L110) tracks the leading power under iterated operations. [The twist calculation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Ramanujan/Cycles/DimensionFiltration.lean#L129) uses a filtration with a genuine dimension bound.

In the signed path complex the operations $Q_r$ in [UNSHUFFLE](UNSHUFFLE.md) give simultaneous scalar actions on **every bounded length window**. The largest possible power of $r$ on $N$ labels is $\lfloor N/2\rfloor$. The direct analogue of separation on homology fails. Every Moore cycle has a compatible family of formal fillings on all windows. A non-torsion scalar on two labels survives in homology anyway. Even among null cycles of the same input rank, the minimal ranks of compatible finite realizations are unbounded. See [HANKEL §§3–5](HANKEL.md). Also, the direction of that upper weight bound would by itself leave the desired weights in the window.

### B. Choose both sides of the cut

[Frame relations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EisensteinDivisor/Ladder/CyclicWords/FrameRelations.lean#L140-L152) subtract the coordinates on a frame in each variable and identify the determinant-scaled residual. [Cyclic cut independence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EisensteinDivisor/Ladder/CyclicWords/CyclicCutIndependence.lean#L126) compares derivatives with a factor moved from the end of one word to the beginning of the other, under omission and frame hypotheses. The [trace pairing](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EisensteinDivisor/Ladder/CyclicWords/SymbolTracePairing.lean#L37) connects the relation to word evaluation. Our replacement for the derivative is the value $h(uv)$ itself on independent prefixes and suffixes. Its frame can be selected at the **first** square truncation of length $j$ with rank at most $j$. At this index both the short prefixes and the short suffixes already see rank $j$. Sliding one letter across the cut constructs all transition operators. This yields an equivalence with a finite system of polynomial equations for **each** rank bound, proved in Lean through `Hankel.finite_test`. This argument uses no arithmetic or differential structure.

### C. Bound words before comparing representations

[Shirshov's trace statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EisensteinDivisor/Ladder/Shirshov.lean#L11) places all trace values in the subring generated by coefficients of characteristic polynomials on bounded words. This is a useful independent guide to finiteness. Our proof instead uses the dimension of the state space. A realization of dimension $d>0$ with zero values up to length $d-1$ vanishes everywhere. Testing two representations uses **the sum** of their dimensions. This also handles nonsemisimple coefficients and the mixed sign law without knowing their characteristic polynomials.

For these adaptations I used the source-versus-comparison distinction in [zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81) and the matrix and character examples in [math](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). The field-to-list comparison remains a paper argument here. A formal proof of a finite matrix criterion does not establish that the systems in question admit solutions.

## 3. Coverage and replay

```sh
git clone --no-checkout https://github.com/constantterm/gln.git ../gln-source
python -X utf8 -IB roadmap/gln_coverage.py --repo ../gln-source
```

[gln_coverage.py](gln_coverage.py) reads all Lean blobs at the pinned commit using Git, with no checkout required. It verifies an ordered manifest of paths and blob IDs, searches the text, checks named statements and traverses local imports.

| Source measurement | Result |
|---|---:|
| Lean files | 129,497 |
| Bytes | 1,237,758,691 |
| Line feeds | 18,202,147 |
| Files under Results.Main including itself, static import scan | 128,001 |
| Files under Results.All including itself, static import scan | 129,496 |
| Files with a literal `sorry` token | 1 |
| Literal tokens in Challenge.lean | 516 |
| Files containing `Beilinson` ignoring case | 19 |
| Files containing `Soulé`, `Soule`, `HigherChow`, `MilnorK` or `QuillenK` ignoring case | 0 |

One textual hit for “motivic cohom” is two adjacent identifiers in an open declaration. These measurements describe the search. They do not prove the absence of an equivalent, differently phrased result. The source was indexed and selected arguments read directly. No complete build or independent kernel audit of that library is claimed. Its pinned Lean is 4.34.1. The local project uses 4.35.0.
