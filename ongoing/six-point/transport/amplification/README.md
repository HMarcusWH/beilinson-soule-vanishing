# Amplification and independent equations

The two original notes and the two associated source packages are preserved here. These are research inputs. The symmetric-power identity determines the multiplier on a projected class. The desired short filling is still missing.

| Supplied file | SHA-256 |
| --- | --- |
| [Frobenius and filling support](Frobenius-and-filling-support.pdf) | `8e479efe4da832a0280cb8753810848b35ddb7091a0e661219297b29beac74fd` |
| [Frobenius replay](Frobenius-verification.zip) | `462d507bfddb4f0e38fba04c3b149c1c102a33fd08686f95debfd86e00da9fc4` |
| [Compression mechanisms](Compression-mechanisms.pdf) | `3714cbb8148399e6ec98ca2a0c3560e040cd37c4bbf50a5363444a09458e0c61` |
| [Compression source](Compression-mechanisms.tex) | `bac1fcede99e7904f6c14466c4016ab3fa08c12bf191629cc5aa0262e59ebbce` |

### Replaying the original calculation

Extract the ZIP to an empty directory. From the directory containing `check_support.py`, use the following command with `RE2` pointing to [the Alpha 14 tree](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/0d59ed87895fb329713e264f4d50cfa929e2a611).

```sh
python -IB check_support.py --out replay --checker "$RE2/verification/check_linear.py"
```

All twelve generated certificate inputs and outputs matched their archived copies byte for byte. The results agreed after normalizing line endings. This run checked 3,276 boundary columns, four rational solves and four deliberate errors. **Provenance correction**. The ZIP's README gives a different checksum for the [checker](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/0d59ed87895fb329713e264f4d50cfa929e2a611/verification/check_linear.py). The unmodified checker used here has SHA-256 `1895cc50fbf00ed930fa0fc1359d93c288cc987b008d6a019422c7f329044c2d`. The archive itself is unchanged.

The [newer checker](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/d5890aa1bcd28cf8e4d7c5c6b8274008790c60a4/verification/check_linear.py) at `d5890aa` has SHA-256 `6b8d2689fc5192c45e5a95a9090c75559ca8d46dd1aa5daba32d9413e27f0a67`. Repeating the replay with that version also reproduced the twelve files and the results.

### Results developed here

See [the manuscript and source](../paper/) for proofs and hypotheses. These are paper arguments. The Lean results on projections, products, independence and the [index pairing](../Index.md) have a separate [audit](../../../../checks/2027-01-01-transport/README.md).

* One may discard abelian rows with an explicitly bounded nontrivial power relation when solving a projected boundary equation. A cycle supported on the discarded rows is a boundary by a finite cover argument. This also removes the exceptional endpoint collision in odd degrees.
* Put $b=d+2$ and $\lambda=(b+\sqrt{b^2-4})/2$. For connected integral Gram matrices with diagonal at most $b$, a path gives the sharp continuant bound. The strict sufficient asymptotic cost per doubling becomes $2\log 2/\log\lambda$. In degree four this is $\log 2/\log(1+\sqrt2)$, about $0.78644$. A logarithmic support bound at fixed characteristic does not imply this strict bound.
* Local corrections may be glued if each surviving boundary row of each local chain generates an abelian group of rank at most $d-2$. Commuting actions on associated graded pieces alone do not ensure this condition.
* For $\mathrm{SL}_2$, determinant-normalized interpolation removes the stationary rows of a shuffled diagram exactly, modulo rank-one diagrams. In degree four the mixed difference leaves a three-row sum of type $(2,1,1)$, with at most 36 diagrams per simplex per triple. Each triple still has the full projected class. The calculation specifies which relations a further cancellation argument must supply.

### Additional checks

From the repository root run

```sh
python -IB ongoing/six-point/transport/face_price.py
python -IB ongoing/six-point/transport/interpolation.py
```

[Independent rows](../face_price.py) prices a basis after primitive integral normalization and a choice of column signs. It recovers both targets of the 24-row example with product 16 and multiplier 4,096. A redundant constraint and an inconsistent constraint play different roles. The test checks feasibility on all the rows before discarding dependencies. Thirty-two binary telescopes attain equality, where recovery must fail.

[Interpolation](../interpolation.py) checks Gram bounds, stationary-row restrictions, right actions and symmetric-power coefficients. It reconstructs the six [RE2 certificates](../interpolation.json) for formal staircases on boundaries of simplices. See the [run log](../../../../checks/2027-01-01-transport/interpolation.log) and [native replay commands](../../../../checks/2027-01-01-transport/README.md). These test the chain identities on known boundaries. They provide no bound for an arbitrary cycle.
