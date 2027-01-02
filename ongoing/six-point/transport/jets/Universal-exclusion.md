# Universal exclusion for Beilinson–Soulé vanishing

**Research brief · 1 January 2027 · Conditional reduction, open proof obligation**

## The one theorem to attack

Work in rational motivic cohomology. Write Hⁱ(X,q) for CH^q(X,2q−i) with rational coefficients. Fix an algebraically closed field k of finite transcendence degree over its prime field. Assume field vanishing over k in all positive weights and all cohomological degrees ≤ 0. Put T = Gₘ.

**Proposed curve theorem.** For every pointed smooth projective connected curve C/k, every s ≥ 0 and n > s, take a class

> b ∈ CHⁿ(C × Tˢ, 2n)ℚ

which restricts to zero at the base point of C and at each coordinate section tⱼ = 1. Then its restriction to the generic point of C is zero.

This is a single diagonal, relative statement. There is no bound on input support, genus, weight or number of torus factors. The torus factors retain the negative degrees. Dropping them would leave a gap in the induction. The proposed theorem is open. The argument below proves sufficiency and explains why it is hard.

## Why this would settle the field conjecture

1. **Minimize transcendence degree across all failures.** A nonzero field class descends to a finitely generated field by continuity. Rational restriction to algebraic extensions is injective by finite transfer and passage to the limit. The transcendence-degree-zero case follows from the finite-field and number-field calculations of Quillen and Borel, with the Adams weight decomposition. Choose a transcendence basis and absorb all but one variable into an algebraically closed constant field k inside an algebraic closure. The surviving class is defined on a finite extension of k(t), hence on k(C) for a smooth projective connected curve over k. All forbidden groups over k vanish by minimality.
2. **Remove residues.** Write d = 2q+s, with q > 0 and s ≥ 0. A nonzero x ∈ H⁻ˢ(k(C),q) has residues in the sum of H⁻ˢ⁻¹(k(P),q−1) over closed points P. These vanish by minimality since k(P) = k. For q = 1 use negative-degree vanishing in weight zero. Localization lifts x to a class a on C. Its base-point value is zero. In fact the ambiguity from H⁻ˢ⁻²(k,q−1) also vanishes.
3. **Move to degree zero without losing information.** Set n = q+s. Multiply a by the s coordinate units on Tˢ. The result b lies in H⁰(C × Tˢ,n), vanishes on the specified sections, and has iterated residue a at the coordinate zeros, up to orientation. This follows successively from the split localization sequence for X × Gₘ. The same retraction works over k(C).
4. **Apply the proposed theorem.** Taking the iterated residue of the zero generic restriction gives x = 0. This contradicts the choice of x. The rational identification H⁻ˢ(F,q) = K_{2q+s}(F)ℚ^(q) completes the classical field argument. In particular s = 1 treats the first odd degree. The argument uses no conjectural motivic t-structure.

A useful check runs in reverse. Field vanishing implies the proposed conclusion by the split torus decomposition over k(C), since n−j > 0 for 0 ≤ j ≤ s. Thus this is a geometric reformulation of the hard part. The reduction alone gives no evidence that the new statement is easier.

## The geometric obstruction and an attack on it

The pointed curve decomposition is 1 ⊕ h₁(C) ⊕ ℚ(1)[2]. The first and last summands contribute zero by the constant-field hypothesis and the weight-zero calculation. The surviving map is from the degree-one motive of the Jacobian to ℚ(q)[−s]. It suffices to treat simple abelian isogeny factors, since the decomposition is rational. Genus zero disappears immediately.

**Spectral test.** On the Jacobian's degree-one summand, pullback by multiplication by two acts as 2. Hence any polynomial P in this pullback that kills the surviving maps and has P(2) ≠ 0 excludes them. This is valid for rational motives also in characteristic two. The endomorphism acts on the Jacobian, not generally on C. A polynomial obtained solely from the Chow–Künneth decomposition already has the root 2 on this summand. It cannot provide the required second relation.

**Concrete geometric target.** Choose an actual higher Chow cycle for b and shrink C so that its fibers are admissible. Every closed fiber is rationally a boundary by the split torus decomposition over k. Seek ONE algebraic family of boundary witnesses valid over infinitely many points. More precisely, require a finite-type k-scheme W mapping to this open curve with infinite image and a relative admissible chain B of cubical degree 2n+1 over W × Tˢ whose boundary equals N times the pulled-back cycle for one nonzero integer N, at least on a dense open of a dominating component. Require the identity in the normalized cycle complex, with proper face intersections. A dominating component exists because proper closed subsets of the curve are finite. A closed point of its nonempty generic fiber gives a finite extension of k(C). Transfer there and divide by N times the extension degree. This proves the proposed theorem.

**Where to push.** Use the group law on the Jacobian to organize witnesses for the degree-one component. For an abelian variety A and a degree-one class u, addition pulls u back to pr₁*u + pr₂*u. For a fixed cycle representative this equality has a chain witness on A × A. Pull back along addition and subtraction on admissible opens. Try to express the resulting corrections modulo boundaries with a fixed list of algebraic families, independent of the number of additions. The decisive requirement is that one family reaches a dense subset of the curve, or of A with a valid descent back to the curve. A dense subset of A need not intersect the chosen curve. For the latter route one needs a global equality on A or a moving argument. Track the corrections on intersections before taking any quotient.

**Why this can fail.** The relevant k may be countable. Countably many finite witness loci can exhaust all its points. Noetherianity does not force an increasing sequence of finite closed subsets to stabilize. Enlarging k to an uncountable field loses the minimality hypothesis. Even the primitive family of degree-zero divisors [P]−[0] on an elliptic curve over an algebraic closure of a finite field is rationally zero at every closed point but nonzero at the generic point, which is nontorsion. This example lies in CH¹(E,0), outside the target range. It rules out any proof using just pointwise vanishing, primitivity and finite type. A successful construction must use the cubical degree 2n specifically.

## Assessment of the five approaches

| Approach | What survives scrutiny | Missing step |
|---|---|---|
| Universal contraction | Contract only the pointed, torus-reduced cycles after generic restriction. A finite cover suffices by transfer. | Construct admissible relative fillers compatible on intersections. A vertexwise contraction does not descend. |
| Minimal counterexample | Minimizing transcendence degree across weights and degrees removes all residues and both Tate pieces. | Exclude the Jacobian summand. Minimal support alone does not remove it. |
| Noetherianity | One finite-type family reaching infinitely many curve points suffices. | Prevent escape through infinitely many distinct witness families. |
| Spectral annihilation | The only remaining curve eigenvalue is 2. | Derive a second annihilator from the target complex. Kimura vanishing of a symmetric power does not kill a single map. |
| Functorial compression | Split torus localization packages every degree in H⁰. Transfer removes finite extension costs. | Preserve the relative boundary equation while compressing the addition corrections. |

## Repository audit and proof boundaries

The following are source-level readings. No Lean compilation or independent verification of the manuscripts was performed. The main branch inspected was [dc235c8](https://github.com/HMarcusWH/beilinson-soule-vanishing/commit/dc235c8cbb22c42e3461cd88c4626012b677ba47). The earlier compression brief also cites a separate [a506bfa snapshot](https://github.com/HMarcusWH/beilinson-soule-vanishing/blob/a506bfaf1a480bf3737cd5ff5334a3d5b97b91d3/ongoing/six-point/PolarCircuits.lean). These are distinct proof contexts.

* **zeta-23-lean** — [QuotientImageFiltration.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/QuotientImageFiltration.lean) and [ValuationQuotientPivots.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/ValuationQuotientPivots.lean) retain the true kernel when choosing generators. Apply this to corrections modulo genuine boundaries. Linear independence of finitely many corrections does not bound the complexity of their fillers.
* **math** — [BarFiltration.lean](https://github.com/HMarcusWH/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/CategoryTheory/BigradedDG/BarFiltration.lean) lowers filtration given a boundary for the leading class. Use torus sections to split off lower pieces first. [StableWeight.lean](https://github.com/HMarcusWH/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableWeight.lean) uses a different grading. Its doubling result cannot be applied as a second Adams relation here.
* **gln** — [AcyclicCarriers.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/Chains/AcyclicCarriers.lean) requires local bounding hypotheses. [TotalCohomologyOfExactRows.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/HomologicalAlgebra/DoubleComplex/TotalCohomologyOfExactRows.lean) needs exact rows. Both give templates for gluing after proving local exactness. [AdamsPowerSeries.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Algebra/LambdaOperations/AdamsPowerSeries.lean) controls Newton identities, which alone cannot supply an independent spectral relation.
* **Target** — [PolarObstruction.lean](https://github.com/HMarcusWH/beilinson-soule-vanishing/blob/a506bfaf1a480bf3737cd5ff5334a3d5b97b91d3/ongoing/six-point/PolarObstruction.lean) eliminates mixed products at first failure and [PolarMinimal.lean](https://github.com/HMarcusWH/beilinson-soule-vanishing/blob/a506bfaf1a480bf3737cd5ff5334a3d5b97b91d3/ongoing/six-point/PolarMinimal.lean) constrains minimal detecting representations. Neither controls Jacobian families. The [stable circuit equivalence](https://github.com/HMarcusWH/beilinson-soule-vanishing/blob/dc235c8cbb22c42e3461cd88c4626012b677ba47/ongoing/six-point/FullCircuits.lean) is a separate formal route. A Lean conclusion via this brief requires comparison of the repository’s primitive projection and Adams operation with rational Quillen K-theory, plus the motivic inputs above.

## References and decision

[Déglise, Generic motives and motivic cohomology of fields](https://arxiv.org/abs/2408.06233), Proposition A and §§4.3, 5.3, gives the curve and residue framework. [The Goncharov Lie coalgebra of a field](https://arxiv.org/abs/2606.23863), §1.1.3 and §10, discusses the K-theory identifications and an adjacent-weight test in weight two. [On the motive of a commutative algebraic group](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/DMJDMV/vol-20/23.pdf), §5, treats the degree-one motive and its symmetric powers.

**Decision.** Pursue a family of boundary witnesses for the reduced diagonal cycle. Count a result as progress only if it uses the degree condition to prevent escape of witnesses or gives an independent annihilator on the Jacobian component. The missing result is precisely the uniformity of that family. No universal exclusion proof is claimed.

