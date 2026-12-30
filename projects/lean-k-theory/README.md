# Adams weights on stable primitive homology

30 December 2026 · Research companion · Lean 4.35.0

This is a partial formalization of the strong rational Beilinson–Soulé problem for fields. The universal proposition is `WeightProof.BeilinsonSoule`. There is no proof of that proposition in this archive. In particular the degree-four weight-two case for general fields remains open here.

## Results

The model uses homogeneous rational group chains, their primitive kernel and a direct limit of general linear groups under padding. The Adams operator is tensor square minus twice exterior square on primitive homology. The model's identification with rational Quillen K-theory is the standard external comparison described on pp. 1–2 of the accompanying paper. The comparison with a plus construction or a separate construction of motivic cohomology has not been formalized in this project.

- `WeightProof.Integral.sq_compat` and `Integral.object` construct the operation on the stable primitive space over arbitrary commutative rings. `Integral.psi_agrees` recovers the upstream operation over rational algebras.
- `WeightProof.weight_one_field` proves weight-one vanishing over every field in degree at least two. `WeightProof.Modular.eigen_range` bounds the weights at a fixed representing rank in every characteristic. `WeightProof.weights_ge_two_iff` removes weight one from the full statement.
- `WeightProof.Modular.fwd_char` identifies the maps on rational group homology for integral polynomial representations with equal rational characters. Its proof passes through locally finite group actions, filtrations, an integral intertwiner and Smith normal form.
- `WeightProof.Bounded.characteristic_zero` proves weight-one vanishing over any characteristic-zero field in degrees at least two. The more general `WeightProof.weight_one` treats every commutative rational algebra. `WeightProof.eigen_range` restricts the weights of a nonzero eigenclass represented at a specified rank.
- `WeightProof.integral_zero` gives zero of the full stable primitive space in all positive degrees over any integral extension of a finite ring. `WeightProof.Bounded.algebraic` specializes the result to all weights over algebraic extensions of finite fields.
- `WeightProof.all_fields_iff` gives an equivalent implication between finite chain fillings over all fields. `WeightProof.Bounded.simultaneous` descends a cycle and both of its witnesses to a finite set of entries.
- `WeightProof.Change.on_psi` proves naturality. `WeightProof.Specialization.injective` proves rational injectivity from a field into every nonzero commutative algebra over it. The argument works for inseparable extensions too.
- `WeightProof.Bounded.all_generated` and `WeightProof.Specialization.closure_all` reduce the question to finitely generated fields and to their algebraic closures, respectively.

The upper bound on eigenweights depends on the representing rank. It gives no lower bound growing with homological degree. For q at least two, a rank-independent proof in degree d at least 2q is still needed.

## Verification

Run the following commands at the root of the extracted archive in a normal Lean installation with Python 3.11 or later.

```sh
lake exe cache get
lake build
python -X utf8 -IB verify_weights.py ../weights-verification
```

The cache command is optional. The independent verification uses `leanexport`, `nanoda_bin` and `leanchecker-paranoid` from the Lean toolchain. The verifier checks the hashes of all upstream sources, enumerates the named theorems against the compiler's declaration sites, checks the import closure, exports each statement together with its proof dependencies, and requires exact coverage in the independent checker's printed theorems. Its permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The output directory is for temporary data and includes a large export. The archive includes the logs, source index and printed statements in `checks/`.

The local build reused a Mathlib package directory with the same pinned revisions. The distributed Lake configuration uses the standard relative package directory. The paper sources are in `paper/`, with a PDF of the checked manuscript. Run `tectonic --untrusted main.tex` in that directory to typeset it.

## Source and licenses

The 16 Lean files under `OAI/` are verbatim from the [RegImage source](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage) in HMarcusWH/math at commit `0364b3e06d1c3b91010358658966a9ae79491f15`. They form the complete local dependency closure of `RegImage.Stable.Model`. Upstream's Lean version is 4.34.1. Here they build unmodified on 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. See `source-hashes.json`, `vendor-order.txt` and `LICENSE-OAI`.

The new files under `WeightProof/` include an adaptation of the upstream spectral-polynomial argument in `Reduced.lean`, the rational semisimplicity argument in `IntegralMatrix.lean` and graph extension in `Fields.lean` adapted from `PolyRep` and `Stable.Stable`, the arbitrary-ring construction in `Tensor.lean` following the interface from `Stable.Model`, and the finite support, transfer, specialization and vanishing proofs described above. The upstream Apache 2.0 license is included. The verifier follows the repository's `verify_incidence.py` method. The remaining files of the three source repositories and the full incidence project are separate.
