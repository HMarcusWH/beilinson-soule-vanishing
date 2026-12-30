# Finite enlargement for projective cycles

Read BS-Finite-Enlargement.pdf for the proof, definitions, hypotheses and limitations. All homology here has rational coefficients. The coefficient module Z₂ consists of alternating two-entry cycles. It does not denote integers modulo two. The examples below are new tests, distinct from the 192-pentad test in Fifty-six relations suffice.

## Replay

From this directory run

    python3 -B run.py

This checks the file manifest, recomputes all cubical boundaries, verifies the full-space certificates, checks all four projective certificates by direct matrix arithmetic, and solves two cycle problems from their old inputs alone. No third-party Python packages or internet access are needed. Do not use Python optimization flags. The run uses a temporary working directory.

To build the bases and all certificates from scratch, run

    python3 -B run.py --rebuild

This also requires SymPy. The tested versions are Python 3.12.16 and SymPy 1.14.0. Other versions may choose different kernel bases. The script compares generated JSON bytes with the supplied files. The rebuild log records the basis construction, the four projective certificates and controls. The additional exact cycle solves are reproduced by both modes.

## Two inputs and two independent questions

The root is the function field case. The rational directory is the Gaussian case. Each has the following files.

- cubes.py implements the directions, signed changes of corner, transport, cubical boundary, new prism and end operator.
- basis_make.py computes a rational kernel by exact elimination and clears denominators. basis.json gives integer kernel vectors as lists of zero-based cell indices and coefficients.
- whole.py verifies every top-dimensional column of the prism identity, the ranks and independent image vectors. It checks that both spellings use the same old projective input and the actual image of the specified nonzero cubical cycle.
- raw.py constructs the old input on the universal cover and decomposes finite circulations into words. actual.py sends this to alternating projective chains. fox.json contains the original input and a circuit solution. compress.py replaces the added words with a fixed set of square words in square.json.
- direct.py in the root checks all four projective files without importing the cube or rewriting routines. Each word must fix three points. Every term is pushed by the projective matrices. All old and new equations are checked. The controls flip one coefficient and omit one closed correction that contributes on the new generator row.

The whole-space proof checks the ranks on every old basis vector. The projective examples use a small x and z = Lx to limit file size. The separate solver uses z directly and never asks for a candidate filling.

## Solve any given old cubical cycle

    python3 -B solve.py functions > output1.json
    python3 -B solve.py gaussian > output2.json
    python3 -B solve.py gaussian my-cycle.json > answer.json

Each default input is the first vector of its basis.json. The two default results are solved-function.json and solved-gaussian.json. For custom input use a sparse list of pairs [index, coefficient] with distinct indices and nonzero integer coefficients. Indices start at zero and follow cells((1,2,3,4)) in the corresponding cubes.py. Clear rational denominators before supplying input and divide the final chain by the same factor. Noncycles are rejected. The output encodes the preimage x and the signed prism -Px with a common denominator d. The integer check is boundary(prism numerator) = d times the input, including every new face. The cells of the output are canonical colour-ordered direction tuples.

## Projective data format

The keys old and slots give the old slot count and all direction codes in slot order, with the added generator last. In the function field a + bi is encoded by a + 7b with residues from 0 to 6. In the number field the direction IDs start at one and enumerate the norm shells in order, then the admissible quaternions lexicographically. The generators and fields are specified on page 3 of the note.

The points array uses matrix product order acting on infinity. Each chain entry is a coefficient followed by strictly increasing zero-based point indices. R and A are the old and added words. Their signed one-based slot numbers are in chronological order, so the first entry acts first. The arrays C, F and T form the original input. Q is the actual unknown on the concatenated word list. The equations use the padded T. Whole-chain cancellation is coefficientwise after equal projective points are identified.

## Source and proof boundaries

donors.csv records the two HMarcusWH repositories and constantterm/gln with immutable revisions, paths, source ranges, links, SHA-256 hashes and the exact role of each range. With local Git clones called zeta-23-lean, math and gln at a common parent, run

    python3 -B source_check.py /path/to/parent

The commits must exist locally. No network is used. source.log records the comparison. The proof uses the lattice results and adelic compactness theorem cited on page 11. The code checks the stated finite computations. It does not formalize the broader theorem or the comparison to K-theory in Lean. No universal finite enlargement for arbitrary projective subgroups is asserted.

To typeset the note optionally run XeLaTeX on paper.tex with Latin Modern, then run finish.py with PyMuPDF and ReportLab to add headers to paper-with-headers.pdf. The PDF distributed here already includes these headers.
