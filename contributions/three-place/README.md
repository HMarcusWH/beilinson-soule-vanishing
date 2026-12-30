# Three-place descent

Start with BS-Three-Place-Descent.md. This bundle contains new calculations and the audit driver. The supplied manuscript, its original archive and third-party repositories are separate inputs to the optional original-packet check.

## Run the new tests

Use an unoptimized Python 3.12 interpreter with assertions enabled. The grid and graph tests use only the standard library.

```sh
python3 test_flux.py
python3 test_cube.py
```

The expected transcript is tests.txt. The solver works on actual finite chains once the pair orbit and the translation basis in mesh units have been specified. It does not construct local buildings or decide arithmetic group equivalence. The cube test uses a formal diagram of planes and slabs.

## Recheck the supplied packet

Extract the original Loop-gluing.zip in another directory. Point PACKET at the directory containing its main.pdf. For the complete run, DONORS must contain Git checkouts called zeta-23-lean, math and gln at or containing the revisions in references.csv. ENGINE must be the RE2 checkout whose HEAD is 9f10857a158088fe0bf6ec92f1fdf58dbdb9749c with its companion Python dependencies installed. The nested rational-function samples use SymPy. Run

```sh
python3 check_packet.py PACKET
python3 check_packet.py PACKET --donors DONORS --engine ENGINE --boundary
```

The first command verifies the manifest, paper digest and static correspondence of all Lean names and logged axiom lists. The second runs the selected source checks, linear certificate replay with negative controls and the nested companion verification. See packet-check.txt. The deliberately altered family produces a temporary residual during the negative test.

The original uploads had SHA-256 digests

- Loop-gluing.pdf — f87a92e7dfd94931b08337cc714e774c4c993bfcc3d64a269f58a5c1dd9d71f4
- Loop-gluing.zip — fb5f96e83b8ffcaea0db40abcc4922dbe4db9b019714961a8c838a02cb920429

The supplied Lean checker results are recorded evidence only. No formal certification of the new geometric deductions is claimed.

The PDF, its standalone XeLaTeX body source and the longer Markdown source are included. The running headers and pagination were overlaid separately in the PDF. The Markdown contains the full RE2 commit. The PDF uses its short form in the audit table.
