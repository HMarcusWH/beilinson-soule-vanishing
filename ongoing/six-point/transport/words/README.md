# Filling word functions on parallel arrows

[Read the paper](Filling-word-functions.pdf) · [LaTeX source](Filling-word-functions.tex) · [Lean declarations](../../WordSwitch.lean) · [Examples](words.py) · [Eight certificates](words.json) · [Audit](../../../../checks/2027-01-01-transport/) · [Methods](../Sources.md)

A list of $m$ invertible arrows between two vector spaces determines a representation of a free group of rank $m-1$. A letter $(a,b)$ acts by $A_b^{-1}A_a$. Each face omits one arrow. A normalized cycle restricts to zero on **every** deletion. Put the new arrow first so that deleting it has positive sign.

## What extends?

| Input | Result | Lean entry |
| --- | --- | --- |
| A matrix coefficient $\ell(\rho_A(w)v)$ of rank $r$ vanishing on each deletion | A coefficient of rank $2^m r$ with the prescribed old face and every other face zero | [cone_coefficients](../../WordCone.lean) |
| Two diagrams $A,B$ with common two-step filtrations on each deletion and the same graded maps | One pair of rank $2^m r$, with fixed coordinate subspaces on the sides and a common quotient on the old face | [diagram_boundary](../../WordBoundary.lean) and [trace_boundary](../../WordTrace.lean) |
| Common flags of any length on each deletion, with equal maps on the grades | At most $m$ pairs of the original rank. Change one entry at a time and add a fresh copy of the old entry to both lists. | [flag_boundary](../../WordFlag.lean) |
| For every $i$, some $S_i$ satisfies $B_jS_i=S_iA_j$ for all $j\ne i$ | One pair of the original rank with a new identity arrow | [conjugate_boundary](../../WordConjugacy.lean) |

For a flag, each retained arrow identifies the source flag with the target flag. The choice of flags may vary with the omitted arrow. The [smaller construction](../../WordSwitch.lean) actually needs only equality for the [mixed lists](../../WordMixed.lean) that occur after deletion. If only one arrow is changed, only one difference contributes.

## How to test a pair

Fix $i$ and use only letters avoiding $i$. Set $D_j=B_j-A_j$ on the retained indices. Start at $R^0=V$. Form $R^{b+1}$ from the span of $A_j^{-1}D_j R^b$ for all retained $j$, closed under all retained returns. At each update it suffices to add paths of length less than $r$.

* The [two-step test](../../WordFinite.lean) asks whether $R^2=0$ on every deletion. The proof constructs the least intermediate subspace. Equivalently, test $D_a\rho_A(w)A_j^{-1}D_j=0$ for the short words.
* For arbitrary flags, continue to zero or to a nonzero stationary space. The first outcome gives common flags. The second excludes such flags in the current bases. The general iteration and the equivalent condition on the **doubled** list $(A_j,B_j)_{j\ne i}$ are proved in §4.1. Over algebraically closed fields of characteristic zero, §5 gives a second test by traces on words of length at most $2r^2-1$ for positive rank. Lean accepts the flags as inputs for the boundary identity.
* On an irreducible face there is no proper nonzero flag step. Try conjugacies that also identify the added arrow. If different source and target matrices $s_i,t_i$ are used, the new arrows must satisfy $Y s_i=t_i X$ on every deletion. One can first change the frames so both new arrows become identities.

## Where the argument stops

The [free-group test](../../../../foundation/source/roadmap/FREE-GROUPS.md) concerns rational classes modulo **all** short exact sequences. The [Lean quotient](../../WordClass.lean) imposes just the relations on differences coming from two common quotient diagrams. They hold in the exact group. This proves that the displayed boundaries descend to that group. The [signed-basis comparison](../Comparison.md) uses a different complex. A relation in the exact group alone does not supply a signed-basis boundary.

On paper, the matrix coefficient complex $\mathcal R$ is acyclic in positive degrees. For the subcomplex $\mathcal T$ of characters this gives $H_d(\mathcal T)\simeq H_{d+1}(\mathcal R/\mathcal T)$ for $d>0$. A coefficient filling represents the obstruction in the quotient. A character filling would kill its class there. Over algebraically closed fields of characteristic zero, the character complex is the scalar extension of the rational exact group complex. Ordinary traces in positive characteristic lose multiplicities.

The function $u\mapsto2^u-1$ over $\mathbb Q$ illustrates the distinction in degree one. Its coefficient extension gives $-1$ and $2$ on cyclically permuted words. The valuation of the determinant excludes every character filling in this case. This control is outside the degrees in the conjecture.

## Reproduce the examples

From the repository root run

```sh
python -IB ongoing/six-point/transport/words/words.py
```

The standard-library check uses exact rational arithmetic.

* Cyclic elementary matrices require flags of length $m$ in the given coordinates. The replay covers $3\le m\le10$ and checks 328 side comparisons in addition to the identical sides.
* A five-arrow pair of rank five has traces $38$ and $36$ on the same loop. On every deletion the word span has dimension 25. These irreducible faces admit simultaneous extension by the identity. No one pair of frames on the old diagrams can make all five deletions satisfy the flag criterion.
* In rank eight, four of five prescribed lines can be matched at once. There is no common identification of the five prescribed subspaces. The two word algebras each have dimension 64. One loop has traces $155/12$ and $143/12$. The checker verifies the rank-256 construction, the switch construction, an altered side and a perturbation violating the two-step condition. Only the first arrow differs, so four of the five switch differences are zero.

The [native replay instructions](../../../../checks/2027-01-01-transport/README.md) regenerate five frame solutions, one dual obstruction and two matrix-unit solutions with RE2 Alpha 15. The checker rejects a sign change in each. The two algebra dimension checks use separate rational elimination.

## Typesetting and links

Run `tectonic --untrusted Filling-word-functions.tex` in a scratch copy of this directory. The paper links to the [verified Lean files and exact program](https://github.com/HMarcusWH/beilinson-soule-vanishing/tree/aa74d905260865a909d8f6c82c936a30fafb7779/ongoing/six-point) at revision `aa74d90`. The two simplicial spaces and three main results are in §1. Sections 2–4 prove the constructions. Section 5 describes the obstruction to restoring characters. Sections 6–7 give the examples and the scope of the formal proofs.
