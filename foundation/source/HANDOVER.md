# Research handover

26 December 2026 · For the next person or coding agent who picks up this repository · Conventions for agents: [AGENTS.md](AGENTS.md)

**Status in one paragraph.** The Beilinson–Soulé conjecture is **not** proved, and nothing here claims it. The work targets its first open case: weight 2, degree 0, rational coefficients, characteristic 0, that is $K_4^{(2)}(F)_{\mathbb Q}=0$.
- **Reformulation.** By Kupers–Rudenko–Sierra ([KRS, arXiv 2606.23863](https://arxiv.org/abs/2606.23863), Thm 10.9 and Cor. 10.13), the target is equivalent to a formal weight-3 homotopy-invariance statement (G3).
- **The approach.** The December 2026 plan ([roadmap/PLAN.md](roadmap/PLAN.md)) attacks (G3) degree by degree in $t$ with explicit relations, checked by exact computation.
- **Done so far:**
  - one side result, KRS Remark 10.10 in residue characteristic 0;
  - a formal proof of weight 2 at t-degree ≤ 2;
  - a reduction of weight 3 at t-degree ≤ 2 to the local problem (L) and the split problem (S) over the field.
- **Where it stands.** The [new degree-two proof](roadmap/DEGREE-TWO.md) gives unrestricted (G3) through t-degree two over every field. It combines [Step A](roadmap/W3.md#3-reduction-to-a-local-problem-at-each-irreducible-quadratic), (L) for all abelian groups except $C_3$ and [unrestricted (S)](roadmap/SPLIT.md), with a direct calculation for $\mathbb F_2$. [Split cubic descent](roadmap/CUBIC.md) also works over every field.
- **Full conjecture.** [VANISHING.md](roadmap/VANISHING.md) explains how negative degrees lead to degree zero in higher weights. [HORNER.md](roadmap/HORNER.md) gives an equivalent dimension bound over prime fields. Proving it remains open.
- **Review status.** These are unrefereed research proofs. The reformulation of the weight-two problem uses [KRS](https://arxiv.org/abs/2606.23863), an unrefereed preprint. The higher Chow criterion has separate inputs.

## 1. Read these first, in order

1. [README.md](README.md): the question, local verification and the proof status table.
2. [roadmap/PLAN.md](roadmap/PLAN.md): the plan. Read the progress note, the table "Where the plan's work is", §3 (the three routes) and §5 (the ladder).
3. [roadmap/W3.md](roadmap/W3.md) gives the reduction (§3), the torus model (§6.1) and the edge model (§7). Follow the [rank-one induction](roadmap/L-Z-C2.md) with the [arbitrary-rank](roadmap/LOCAL.md), [finite group](roadmap/FINITE.md) and [field](roadmap/DEGREE-TWO.md) arguments. Then read the unrestricted [quadratic](roadmap/SPLIT.md) and [cubic](roadmap/CUBIC.md) reductions.
4. [roadmap/W2.md](roadmap/W2.md#degree-two-a-proof-by-five-term-relations): the weight-2 proof. It is the template for the weight-3 method.
5. [final-report.md §25](final-report.md#25-the-december-2026-plan-tracks-s-c-and-rungs-w2-and-w3): the same results in the main research document. Earlier sections hold the history (Campaigns 1–22).
6. [research-log.md](research-log.md): a dated log. Read it when you need to know why something was done.

## 2. What is established

"Proved" means a written proof checked by computation, not refereed. "Evidence" means finite computations only.

| Result | Status | Write-up | Check |
|---|---|---|---|
| KRS Remark 10.10 (specialization at $t=0$ kills the relations), residue characteristic 0 | Proved, computer-aided: 217 strata, 98 Encabulator certificates | [specialization/README.md](roadmap/specialization/README.md) | `rigour.py` there; `tests/audit_evidence.py` |
| (G2), formal weight-2 homotopy invariance, at t-degree ≤ 2, characteristic ≠ 2 | Proved by four parametric families of five-term relations | [W2.md](roadmap/W2.md#degree-two-a-proof-by-five-term-relations) | `w2deg2_identities.py`, `w2deg2.py field 7`, in `tests/test_plan.py` |
| Track C: a nonzero class in $K_4^{(2)}(k(E))_{\mathbb Q}$ has rank ≥ 3 over $k[E\setminus O]$ | Deduction checked. Lemmas 1–2 are sketches. Rank alone does not force vanishing, as $K_2$ shows | [trackC.md](roadmap/trackC.md) | none (pure mathematics) |
| Weight 3 at t-degree ≤ 2 over $\mathbb F_3$, $\mathbb F_5$ | Exhaustive, with certificates. One family $E(a,u,w)$ of 22-term relations suffices | [W3.md §1–2](roadmap/W3.md#1-finite-fields-exhaustive-closure) | registry `w3-deg2-F3`, `w3-deg2-F5` |
| Step A: triangles with two irreducible vertices vanish in any kernel element | Proved, any field | [W3.md §3](roadmap/W3.md#3-reduction-to-a-local-problem-at-each-irreducible-quadratic) | `w3deg2.py stepA` |
| Reduction of weight 3 at t-degree ≤ 2 to (L) and the field-level split problem (S) | Proved | [W3.md §3](roadmap/W3.md#3-reduction-to-a-local-problem-at-each-irreducible-quadratic) | — |
| (L) for $A=\mathbb Z$ | **Proved** (Theorem 7.3) | [W3.md §7.3](roadmap/W3.md#73-theorem-l-holds-for-amathbb-z) | `w3z.py check 60`, `w3z.py window 11` |
| (L) for $A=\mathbb Z\times\mathbb Z/2$ | **Proved** by a terminating reduction on finite rational edge cycles | [L-Z-C2.md](roadmap/L-Z-C2.md) | [w3_z_c2.py](roadmap/w3_z_c2.py) with the commands in §5 below |
| Edge model and invariant form of the local kernel $K(A)$ | Proved (Lemma 7.1, Prop. 7.2). The models are checked to agree on 11 finite groups | [W3.md §7.1–7.2](roadmap/W3.md#71-the-edge-model) | `w3ring.py` |
| Earlier tests on finite groups and windows of $\mathbb Z^2$ | Evidence. (L) fails for $\mathbb Z/3$, which lacks the required involution. The argument below supersedes the rank-two tests. | [W3.md §4](roadmap/W3.md#4-the-local-obstruction-vanishes-on-every-group-tested) | `w3tables.py`, `w3ring.py` |
| (L) for all abelian groups except $C_3$ | Research proof by finite groups, induction on free rank, a separate $C_3$ slice lift and finite support | [FINITE.md](roadmap/FINITE.md) · [LOCAL.md](roadmap/LOCAL.md) · [DEGREE-TWO.md](roadmap/DEGREE-TWO.md) | Finite checks in §5 |
| Unrestricted (G3) for inputs of t-degree at most two over every field | Research proof using Step A and the local lift, with a direct check over $\mathbb F_2$. Gen₂ remains open. | [DEGREE-TWO.md](roadmap/DEGREE-TWO.md) · [Step A](roadmap/W3.md#3-reduction-to-a-local-problem-at-each-irreducible-quadratic) | [Certificate](roadmap/evidence/w3-deg2-F2/gap.json), command in §5 |
| Field-level split reduction (S) at t-degree ≤ 2 | **Proved** over every field with unrestricted KRS relation (41) and even inversion | [SPLIT.md](roadmap/SPLIT.md) | [w3_split.py](roadmap/w3_split.py), command in §5 |
| Single-centre (S$_T$) for $\mathbb Z$ and $\mathbb Z^r\times\mathbb Z/2$, $r\ge1$ | **Proved false** by an integer functional on $\mathbb Z/4$ | [SPLIT-OBSTRUCTION.md](roadmap/SPLIT-OBSTRUCTION.md) | [w3_obstruction.py](roadmap/w3_obstruction.py), command in §5 |
| Split cubics over any field | Research proof by at most three unrestricted 22-term relations and even inversion, followed by (S) | [CUBIC.md](roadmap/CUBIC.md) | [w3_cubic.py](roadmap/w3_cubic.py) |
| Mixed cubics with only linear and quadratic factors | Research proof of reduction to at most one pair per cubic for closed inputs. The general last step is open. | [Two pairs](roadmap/TWO-PAIRS.md) · [One pair](roadmap/ONE-PAIR.md) | [Cocycle](roadmap/w3_pairs.py) · [Odd moments](roadmap/w3_one.py) |
| Fixed correction and source | Research proof. A fixed formula on each face, matched quartic descent and a moment presentation. The elliptic check starts from known boundaries. | [Correction](roadmap/CUBE.md) · [Moments](roadmap/CIRCLE.md) · [Quartics](roadmap/EXTENDED.md) | [Certificate](roadmap/evidence/w3-cube/solve.json) · [Elliptic](roadmap/w3_elliptic.py) · [Quartic](roadmap/w3_extended.py) |
| Rank-two trees | Research proof using the rank-two KRS comparison. Simple cubical presentation over a curve. Rank-two classes with at most three punctures give zero. In genus one the finite-field estimate is $O_z(q_v^4)$ five-cubes. | [Trees](roadmap/TREES.md) · [Pairs](roadmap/PAIRS.md) · [Fixed marks](roadmap/TREE-BOUNDS.md) | Argument for review |
| Defect-two fillings | Proved in the draft for at most eight sums with pairwise nontorsion differences. The integer nine-sum check has gap one modulo these fillings. | [Defect](roadmap/DEFECT.md) · [Sums](roadmap/SUMS.md) | [Script](roadmap/elliptic_sums.py) · [Certificate](roadmap/evidence/odd-sums/gap.json) |
| Nine-sum replay | Verified. The corrected cycle has 140 leading terms and 184 correction terms. The 20 odd slots count coordinates only. | [Full cycle](roadmap/SUMS.md#5-from-the-certificate-to-the-full-cycle) | [Tests](tests/test_plan.py) |
| Elliptic pencils | Research proof. Remove all cyclic terms conditional on comparisons. Remove repeated entries for the first marked test. | [Transfer](roadmap/CYCLIC-EXTENSION.md) | [Derivative](roadmap/DERIVATIVE-LIFTS.md) |
| Exterior powers | Research proof. All group cycles tested via geometric projectors. Bounded-width replacement in every dimension. | [Weights](roadmap/EXTERIOR-MAPS.md) · [Lattices](roadmap/LATTICE-INTERVALS.md) | [Replay](roadmap/exterior_maps.py) |
| Rational cover | [Equations (4) and (5)](roadmap/RATIONAL-COVER.md) turn the characteristic-zero degree-four problem into filling skew arrays on rational fields of at most three variables. Additional patches are allowed. [The bounds](roadmap/VARIABLES.md) give an alternative image from four to five variables with all entries deep at prescribed places. |
| Five directions | [Graph representatives](roadmap/FIVE-REGULAR.md) have a one-dimensional space of balanced arrays on each component and no initial triangle relations. The [row classification](roadmap/EXTERIOR-JETS.md) recovers the five arguments. Enlarge the family when looking for a filling. |
| Projective enlargement | [The split summand](roadmap/PROJECTIVE-PATCHES.md) persists even with arbitrary rational functions on each intersection. Target the image modulo the diagonal torus. One must leave this projective family to fill a nonzero torus class. |
| Five-pencil control | [Sharp thresholds](roadmap/PENCIL-NETWORK.md) apply before any of the 450 rows are combined. Use [the integrated checks](roadmap/INTEGRATED.md) to replay the smaller panels with the signs tied to the original system. |
| Unpaired fixed faces | Use [the two-letter system](roadmap/UNPAIRED.md#2-a-finite-linear-formulation) on the four-boundary in one frame. [The elliptic torus](roadmap/UNPAIRED-EXAMPLES.md) gives a nonzero example in that frame. Do not apply [the regular-patch theorem](roadmap/REGULAR-PATCHES.md) to a mixed patch containing a nonconstant elliptic function. |
| Marked elliptic rows | Check [the plane hypothesis](roadmap/PLANE-SWITCHES.md#1-statement) on the paired ends. For general loops, the target is [equation (8)](roadmap/RULING-RESOLUTION.md#8-reduction-to-third-homology). The proof in §7 removes the signed second homology of good ruling stabilizers. |
| Forgetting the projection centre | Study [the relative map](roadmap/RELATIVE-CENTRES.md) via the three stabilizer terms (17). Finite families with zero normal displacement act by automorphisms of a common blowup. This does not imply bounded degree. |
| Unpointed inertia | Use [the two deletions](roadmap/INERTIA.md) to compare with the pointed map. The added relations (22) are only valid for an enlarged problem. The original signed quotient and the marked test both require more. |
| Simultaneous lifts | Use [the affine criterion](roadmap/AFFINE-FAMILIES.md) to attack the fixed faces directly. Control the additional affine identifications on special configurations. Measure the image of old cycles at a later stage. |
| Weight-two completion | [Local symbols](roadmap/LOCAL-SYMBOLS.md) identifies the kernel supported at the closed point with the field obstruction on paper. The case $m=2$ uses three coordinates. |
| Rational overlaps | [Four patches](roadmap/FOUR-PATCHES.md) proves the stated support cases. A fifth arbitrary subspace can introduce a flow outside the triangle span. [Involutions](roadmap/FAREY.md) treats the corresponding one-parameter family without a field bound. |
| Weight-two functions | [Six labels](roadmap/SIX-LABELS.md) gives a four-argument matching problem equivalent to the degree-zero test in characteristic zero under the stated comparisons. |
| Word functions | [Signed unshuffles](roadmap/UNSHUFFLE.md) compare powers with length-preserving operators. [Hankel completion](roadmap/HANKEL.md) tests each proposed filling rank and gives exact costs for a family of controls. |
| Two-face circuits | [Integral calculation](roadmap/CIRCUIT-TORSION.md) and [Lean proof](lean/BeilinsonSoule/CircuitPeriods.lean) for the 40-vertex graph from the earlier work. The original signed chart is compared by a separate exact replay. |
| Reflection normal form | [The four-entry construction](roadmap/ANGLE-NORMAL.md) is insensitive to the choice of halves. In the proposed geometric application the corrected functional vanishes on every low row and every cubic row through its sum. |
| Rational functions | The [one-variable comparison](roadmap/RATIONAL-FIELDS.md#6-removing-the-denominator-and-the-elliptic-test) sends the elliptic problem to the cubic test in seven arrows over the rational function field. The independent-tensor argument is in [Lean](lean/BeilinsonSoule/OrbitTensor.lean). |
| Derived groups | Read [the two-string proof](roadmap/TWO-STRINGS.md), [the polynomial test](roadmap/POLYNOMIAL-TEST.md) and [the removal of the centre](roadmap/VIRTUAL-CHARACTERS.md) in order. The proof in these notes needs independent review. The [eight-word bound](roadmap/EIGHT-WORDS.md) is a separate calculation for arbitrary groups. |
| One simplex | The [transfer theorem](roadmap/ONE-SIMPLEX.md) and [Lean proof](lean/BeilinsonSoule/BarTransfer.lean) concern all positive degrees and all groups. The [finite-face equation](roadmap/FINITE-FACES.md) is a further paper reduction of the all-weight problem. |
| Detection | Under lower-weight vanishing, the [word test](roadmap/FREE-GROUPS.md) detects a selected class by taking the composition factors of tuples. The [four-vertex test](roadmap/TWO-DIRECTIONS.md) uses all ranks. Virtual triangularity on one direction is covered by [matching](roadmap/MATCHING.md). |
| Alternative weight-two questions | In [reflection](roadmap/REFLECTION.md) the numerical terms drop out on the remaining elliptic kernel. For characteristic zero the [three-variable test](roadmap/TRAPEZOIDS.md) still requires a single odd interpolant. |
| Uniform bar support | [Formalized](roadmap/BAR-GROWTH.md) when $n+1\ge96L^4$, $m<2^L$, $L>0$. The proof constructs a primitive and gives a common bound for all groups. The [tensor estimate](roadmap/BAR-TENSORS.md) for $2m<3n-1$, $n\ge3$, is on paper. |
| Point sums | [Written proof for review](roadmap/COMPANION-DEFECT.md). A closed lift can be made zero as a chain after retaining its three pair sums and two totals. The [ruling calculation](roadmap/DEL-PEZZO.md) retains actual pairs. |
| Closed lift on an open | [Written proof for review](roadmap/CLOSED-SWITCHES.md). After a change of lift in $N$ and quartic moves, every term is general with six independent entries. [Denominators](roadmap/SWITCH-PANELS.md) of the auxiliary correction are two for unrestricted coefficients and eight under the signed orbit restriction. |
| First marked test | Proposed research proof, pending review. General simple lists admit a functional decomposition after subtracting the pointwise period. Simultaneous generic choices are used only after fixing the functional. | [Proof](roadmap/FIRST-TEST.md) · [Second diagonal argument](roadmap/SECOND-DIAGONAL.md) | [Trace test](roadmap/pair_terms.py) · [Signs](roadmap/diagonal_checks.py) · [Interchange](lean/BeilinsonSoule/Interchange.lean) |
| Affine periods and sharp support | Research proofs. Symmetric rectangles cover the pointwise logarithmic periods. General translated scalar boxes have only constant and logarithmic terms. The restricted five-pencil test needs six rows. | [Periods](roadmap/LOG-PERIODS.md) · [Boxes](roadmap/AFFINE-BOXES.md) · [Support](roadmap/ALPHA11.md) | [Periods](roadmap/log_periods.py) · [Boxes](roadmap/affine_boxes.py) · [Lean](lean/BeilinsonSoule/Cuts.lean) |
| First marked test | Research proof. Ordinary deletion and axis periods suffice for projective labels. The affine remainder admits generators with at most six positions and sixteen terms per cycle. | [Projective labels](roadmap/PROJECTIVE-PERIODS.md) · [Affine labels](roadmap/AFFINE-WINDOWS.md) | [Periods](roadmap/projective_periods.py) · [Affine checks](roadmap/affine_windows.py) |
| Moving complete triples | Research proof. Prescribe a nonempty open of complete triples and a finite span of old points. All switch images can meet the open with rank six modulo the span. | [Proof](roadmap/GENERIC-TRIPLES.md) | [835 cases](roadmap/full_rank.py) |
| Mixed lifts | Research proofs for review. The control has a 31-term correction without the given filler. A whole family with one noncyclic root and general fibre parameters has a quartic basis. | [Proof](roadmap/MIXED-LIFTS.md) · [Cyclic audit](roadmap/CYCLIC-AUDIT.md) | [Witness](roadmap/mixed-lifts-witness.json) · [Lean](lean/BeilinsonSoule.lean) |
| Short bar chains | Research proofs for review. For all groups, $m<n$ in degree $n\ge4$, and $m\le7$ in degree four. Selected bounds follow by functoriality. | [Counting](roadmap/BAR-INTERSECTIONS.md) · [Enumeration](roadmap/SHORT-EXTENSION.md) | [Checker](roadmap/support_verify.py) |
| Cubic pencil quartics | Research proofs. Arbitrary points on the cyclic pencil belong to the quartic image for inputs in $K$. The cyclic bound depends only on input length. Every mixed class can avoid a prescribed proper closed set of normalized pencil centres at linear cost. | [Cyclic](roadmap/CYCLIC-QUARTICS.md) · [Moving](roadmap/PENCIL-MOVING.md) | [Ranks](roadmap/cyclic_quartics.py) · [Signs](roadmap/pencil_moving.py) |
| Cubic circuits | [Every two-face cycle](roadmap/CUBIC-CIRCUITS.md) reduces to lower lists. [Arbitrary cyclic points](roadmap/CYCLIC-FRAMES.md) have zero image under the comparison assumptions. Research proofs for review. |
| BS107–114 | [Degree descent](roadmap/DEGREE-DESCENT.md) includes dense full-trace-field inputs. [The lower image](roadmap/CUBIC-ROWS.md) depends on the family comparison. The cubic example combines 21 auxiliary six-lists with a rational family. [Short support](roadmap/SHORT-SUPPORT.md) gives at most $23m$ filling words for $m\le5$ in bar degree four. Research proofs for review. |
| BS99–106 | [Twisted lists](roadmap/TWISTED-LISTS.md) compute the elliptic target using KRS. [Proper joint transport closures](roadmap/SPLIT-FILLINGS.md#5-removing-the-null-line-case) on twisted lifts bound uniformly. [Linear changes](roadmap/LINEAR-LAYERS.md) and [two-field gluing](roadmap/TWO-FIELDS.md) work at every rank. Research proofs for review. |
| BS68–BS75 | [Frame residues](roadmap/FRAME-RESIDUES.md) identify the transgression. [One mixed column](roadmap/FIBRE-RESIDUES.md) suffices. [Signed cancellation](roadmap/RESIDUE-RETURNS.md) works on a family and rules out the two-high evaluation strategy at order five. Universal membership is open. |
| Auxiliary flags on overlaps | Research proofs for simultaneous interior cancellation, proper supports and a sufficient condition using covectors. The full support retains the original class. | [Proof](roadmap/FLAG-OVERLAPS.md) · [Control](roadmap/overlap_covectors.py) · [Integral check](roadmap/overlap_schur.py) |
| Exterior corrections and trees | Research proofs for lift differences, the stable determinant map and a local tree exchange. The [short apex](roadmap/EXTERIOR-EXCHANGE.md#6-prescribing-one-output-and-keeping-every-side-face) gives the exact face contributions. Finite tests on a boundary and on isolated frames. | [Proof](roadmap/EXTERIOR-EXCHANGE.md) · [Copies](roadmap/source_copies.py) · [Trees](roadmap/exterior_exchange.py) |
| One new determinant | Research proofs. Transport the entire finite source, then recover the distinguished chain from the exterior equations. | [Proof](roadmap/COMMON-SOURCE.md) · [Replay](roadmap/common_source.py) |
| Source factorization | Research proofs for the local exterior quotient and for $R=CA+HB$ under cofactor matching. The two boundary witnesses impose primitive and weight. | [Proof](roadmap/SOURCE-FACTORIZATION.md) · [Flags](roadmap/source_factorization.py) · [Group cycle](roadmap/source_torus.py) |
| Representative transfers | Research proof. All changes of lift with intermediate panels balanced are paired apartments. Separate tests on a fixed list can fail. The [moving lemma](roadmap/FLAG-TRANSFERS.md#8-moving-the-error-past-every-finite-set-of-pencils) lets either residual escape finite pencil tests. | [Two equations](roadmap/FLAG-TRANSFERS.md) · [Replay](roadmap/flag_transfers.py) |
| Translated gluing | Research proof on private exterior supports with central separation, including generic monomial data. | [Theorem](roadmap/TRANSLATED-GLUING.md) · [Replay](roadmap/translated_gluing.py) |
| Terminal flags | Research proof. Exact finite test in the five-column quotient on good bases. A sufficient candidate family for arbitrary inputs remains open. | [Flag equations](roadmap/TERMINAL-FLAGS.md) · [Replay](roadmap/terminal_flags.py) |
| Grid and array comparison | Research proof. Only the twenty-grid family contributes to the five-column quotient on general inputs. The simultaneous image question is open. | [Comparison](roadmap/TERMINAL-GRIDS.md) · [Replay](roadmap/terminal_grids.py) |
| Elliptic grid equations | Research proof. General order-six kernel, reduction to two highest minors and a test by signed bases. Simultaneous generation remains open. | [Kernel](roadmap/GRID-BLOCKS.md) · [Order five](roadmap/TWO-TOPS.md) · [Test](roadmap/FIVE-SYMBOLS.md) · [Replay](roadmap/grid_blocks.py) |
| Strict elliptic descent | Research proof. Reduces prescribed elliptic targets in characteristic zero to height at most $n+1$. | [Iteration](roadmap/ITERATED-GRIDS.md) · [Signed test](roadmap/FIVE-SIX-GRIDS.md) |
| Determinant generation | Research proofs. Every fixed finite set clears. Globally retain full-field height at least five and test both planes. | [Local theorem](roadmap/DETERMINANT-LINKS.md) · [Height](roadmap/ELLIPTIC-HEIGHT.md) · [Global test](roadmap/DUAL-CONES.md) |
| Paired stars | Research proof. Joint repair in characteristic zero. Only full-field elliptic rows lacking a constant vector remain. | [Proof and replay](roadmap/PAIRED-STARS.md) |
| Stable duality | Research proof. One repair test across weights. Elliptic Gale-even filling and opposite-pair criterion. Unmatched odd rows remain open. | [Proof and replay](roadmap/STAR-DUALITY.md) |
| Star kernel | Research proof. Odd elliptic vector cycles fill. Labelled repairs terminate in all degrees. The general quadruple equation is open. | [Proof and replay](roadmap/STAR-KERNEL.md) |
| Two markings | Research proof. Universal test using two-by-two minors. Sharp six-move minimum on a 150-row elliptic target outside the shared family. | [Proof and replay](roadmap/RANK-TWO.md) |
| Shared elliptic faces | Research proof. All deletion cycles are harmless for primitive detection under the lower-weight hypothesis. Joint generation on shared faces of a general list. | [Torus comparison](roadmap/TORUS-CYCLES.md) · [Seven determinants](roadmap/SHARED-FACES.md) |
| A common elliptic determinant | Research proof. Arbitrarily many general columns with full overlap. The seven-column kernel has dimension six. | [Proof and replay](roadmap/COLUMN-POOL.md) |
| Elliptic terminal complex | Research proof. Pair tests force the coefficients on one general support. Two incoming vectors cover a 55-term example. | [Proof and replay](roadmap/TERMINAL-DIFFERENTIAL.md) |
| A small pole window | Research proof. Degree $mg$ targets with residual pole cap $(m+1)g$. Higher preparatory poles allowed. | [Proof and replay](roadmap/POLE-WINDOW.md) |
| Comparing pole reductions | Research proof. General balanced fillings of low targets need no larger poles than $(m+1)g$. | [Proof and replay](roadmap/COMPARING-LIFTS.md) |
| Single-degree targets | Research proof. Terminal degree $mg$ for positive genus. A family of exact pole-$m+1$ fillings in genus one. | [Proof and replay](roadmap/SIMULTANEOUS-DESCENT.md) |
| Projective determinant descent | Research proof. Only full-rank arrays are needed in the projected two-move test. | [Proof and replay](roadmap/PROJECTIVE-SYMBOLS.md) |
| Determinant symbols | Research proof. All-weight test by deletion and evaluation of functions with bounded poles. | [Comparison](roadmap/DETERMINANT-SYMBOLS.md) · [Slope control](roadmap/BOUNDED-BAR.md) |
| Trace-fibre fillings | Research proof. Arbitrary multiplicities and pole orders on the specified one- and two-value supports. | [Proof and replay](roadmap/TRACE-FIBRES.md) |
| Bounded rank-two relations | Research proof. Vanishing inputs have certificates with commutator order at most 50 at genus one. | [Proof](roadmap/BOUNDED-RELATIONS.md) | [Replay](roadmap/bounded_relations.py) |
| Independent line twists | Research proof. The all-weight test allows arbitrary auxiliary lines. A 26-term dual separates a finite list. | [Proof](roadmap/PICARD-FLAGS.md) | [Replay](roadmap/picard_flags.py) |
| Uniform elliptic generation | Research proof. Every edge homology class admits a representative through order 42. Filling above four is open in general. | [Proof](roadmap/UNIFORM-GENERATION.md) | [Replay](roadmap/uniform_generation.py) |
| Large single traces | Research proof. Compatible reflections give a filling. The residual uses only lower single trace orders. | [Proof](roadmap/HIGH-TRACES.md) | [Replay](roadmap/high_traces.py) |
| Mixed quartics | Research proof. All elliptic inputs through commutator pole order four have zero primitive image under the rank-two comparison. | [Proof](roadmap/MIXED-QUARTICS.md) | [Replay](roadmap/mixed_quartics.py) |
| Flag incidences | Research proof. Exactly five at each elliptic rank-five row. An explicit link suspension forces other vertices. | [Proof](roadmap/FLAG-INCIDENCE.md) | [Replay](roadmap/flag_incidence.py) |
| Quartic lattices | Research proof. Signed short-step coverage and simultaneous matrix lifts for the quartic parameter. | [Proof](roadmap/QUARTIC-LATTICES.md) | [Replay](roadmap/short_nerve.py) |
| Two elliptic fibres | Research proof. The two nonconstant diagonal entries at commutator order four can be treated together. | [Proof](roadmap/QUARTIC-FIBRES.md) | [Replay](roadmap/quartic_fibres.py) |
| Low commutators | Research proof. All pairs through commutator pole order three, including shared single labels. | [Proof](roadmap/LOW-COMMUTATORS.md) | [Replay](roadmap/low_commutators.py) |
| One flag at two places | Research proof. All-weight double-boundary criterion. The graph version needs one auxiliary line. | [Proof](roadmap/FLAG-CUT.md) | [Replay](roadmap/flag_cut.py) |
| Four directions | Research proof. Vanishing in the primitive quotient for the elliptic unipotent family through pole order four. | [Proof](roadmap/FOUR-PATTERNS.md) | [Nerves](roadmap/four_patterns.py) · [Elimination](roadmap/flex_jets.py) |
| Translated boxes | Research proof. Generic elliptic data in the unipotent family allow arbitrarily many directions. Unrestricted abstract coverage fails. | [Proof](roadmap/TRANSLATED-BOXES.md) | [Replay](roadmap/translated_boxes.py) |
| Matrix loops | Research proofs. The edge equation is exact for curve fields over $\overline{\mathbb Q}$. All cycles on a specified elliptic family bound by squares. | [Criterion](roadmap/MATRIX-LOOPS.md) · [Family](roadmap/MATRIX-BOX.md) | [Replay](roadmap/matrix_loops.py) |
| Additive flags and graph cycles | Research proofs. Two sets of rows test all weights. A fixed elliptic representative has additive rank-six cost $O_z(q_v^4)$ on good reductions. | [Criterion](roadmap/ADDITIVE-FLAGS.md) · [Transfer](roadmap/ACTIVE-CUBES.md) | [Replay](roadmap/active_cubes.py) |
| Sending several punctures to one | Research proof. With the rank-two comparison, the projected elliptic input bounds at cost $O_z(q_v^4)$ after stabilization to a fixed rank $4m+1$. | [Proof](roadmap/PUNCTURE-TRANSFER.md) | [Replay](roadmap/puncture_transfer.py) |
| Two fixed types | Research proof. Restrict to 100 pattern pairs. An initial match in size six leaves a rectangle criterion in size 576. | [Proof](roadmap/ANCHOR-PAIRS.md) | [Replay](roadmap/anchor_pairs.py) |
| Double boundaries | Research proof. After eightfold repetition the elliptic equation uses unrestricted pairs of tetrahedra in rank 48. | [Proof](roadmap/DOUBLE-BOUNDARIES.md) | [Replay](roadmap/double_boundaries.py) |
| Two punctures | Research proof. The elliptic test uses one equation on products of triangles. The all-weight test uses both partial boundaries. | [Proof](roadmap/TWO-PUNCTURES.md) | [Replay](roadmap/two_punctures.py) |
| Moving the stabilizing line | Research proof. Every flag through the stable source vertex moves at once. The general lift leaves five simple panels per flag in size six. | [Proof](roadmap/GENERIC-LINE.md) | [Replay](roadmap/panel_orbits.py) |
| Elliptic panels | Research proof. One omitted type and a minimum local lift at the stable centre. | [Proof](roadmap/OPPOSITE-PANELS.md) | [Replay](roadmap/stable_flags.py) |
| Restricting fillings | Research proof. At most two marks in any prescribed finite set per cube gives the same fourth homology. | [Proof](roadmap/FOUR-MARKS.md) | [Replay](roadmap/four_marks.py) |
| Moving and filling | Research proofs. At most one prescribed mark per cube by a semilocal calculation. Uniform avoidance with rank-two comparison. Forests contribute zero to the odd primitive image. | [Move](roadmap/MOVE-MARKS.md) | [Graph](roadmap/DISCRIMINANT.md) |
| Generators | Research proof. Weight two by transfers from curves and simply connected varieties. Conditional extension in other weights. | [Generation](roadmap/GENERATION.md) | [Interpolation](roadmap/GENERATION.md#5-the-interpolation-identity-with-the-curve-term-retained) |
| First failure | Research proofs. Exact size $n+1$ in degree $n$ and a cofinal filling criterion in size $n+2$. | [Orbit](roadmap/FIRST-ORBIT.md) | [Support](roadmap/COFINAL-FILLINGS.md) |
| Projective models | Research proofs. Simply connected reduction beyond curves. Weight two on powers of a genus-two curve in finite characteristic. Broader motive result conditional. | [Diagonal](roadmap/DIAGONAL.md) | [Abelian type](roadmap/ABELIAN-TYPE.md) |
| Marked test | Research proof. Private-point deletion, two lists and common projective faces under stated hypotheses. | [Criteria](roadmap/PRIVATE-POINTS.md) | Written arguments |
| Symplectic approach | Research proof. A map out of degree-three relations at matrix size six surjects onto the target. | [Two completions](roadmap/ONE-POINT.md) | [Scope](roadmap/ONE-POINT.md#6-scope-and-an-obstruction-to-stronger-claims) |
| Field calculations | Research proofs. Product cases in positive characteristic and an equivalent dilation test in every characteristic. | [Products](roadmap/FROBENIUS-PRODUCTS.md) | [Dilation](roadmap/PRIMITIVE-LAWS.md) |
| Mixed tensor | Research proof. Every pure tensor costs at most 36 rectangles. A common cubic system suffices after correction. | [Finite lift](roadmap/FINITE-LIFT.md) | [Formal replay](roadmap/elliptic_lift.py) |
| Cyclic pencil | Research proof. Every torsion order on the cubic quotient by an automorphism of order three. | [Fourier lift](roadmap/HESSIAN.md) | [Two finite groups](roadmap/elliptic_hessian.py) |
| Five-torsion | Research proof for all geometric elliptic curves. At most 48 quartics for triples on translates of $E[5]$. | [Classification](roadmap/TORSION-REDUCTION.md) | [Determinants and lifts](roadmap/elliptic_torsion.py) |
| All weights | Research proofs. Single-prime test for additive laws. Cubical reduction to unsplit supports at first failure. | [Bound](roadmap/TRANSLATE-BOUND.md) · [Cuts](roadmap/TRANSLATE-CHAINS.md) | [Geometric replay](roadmap/translate_chains.py) |
| Complete triples | Research proof. Finite descent for arbitrary $b\in K$ down to $W<2\cdot10^{11}$ in one integral grading. No marked lift assumed. | [Descent](roadmap/FIBRE-ENERGY.md) · [Prescription](roadmap/RESIDUAL-GRADES.md) | [Exact arithmetic](roadmap/elliptic_energy.py) |
| Other reductions | Research proofs. Closed lifts move to rank three over a fixed finite span. Cap diagrams have at most seven generators. The first marked test requires degree-two interpolation. | [Rank](roadmap/LOW-SWITCHES.md) · [Caps](roadmap/CAP-RELATIONS.md) | [Finite labels](roadmap/FINITE-COMPANIONS.md) |
| Companion triangles | Research proof. Simultaneous cancellation on each prescribed finite list, and on all pairs with locally finite sums. Finite global support remains open. | [Moving theorem](roadmap/COMPANIONS.md) | [Exact support condition](roadmap/COMPANIONS.md#5-the-remaining-support-condition) |
| Exceptional switches | Research proof. For a finite closed lift all four patterns reduce above height $6\cdot10^{15}r$, allowing zero-output corrections. | [Height](roadmap/HIGH-SWITCHES.md) · [Large axis](roadmap/PRISM-DESCENT.md) | [Solve](roadmap/evidence/peak-switch/solve.json) · [Replay](roadmap/elliptic_peak.py) |
| Nonuniform marking | Research proof. All changes of lift come from one-row triangles. The fixed-lift volume can be nonzero and can be cancelled. The height reduction leaves (7). | [Companions](roadmap/MARKED-PAIRS.md) · [Two tests](roadmap/PAIR-COMPLEX.md) · [Descent](roadmap/BALANCED.md) | [Certificate](roadmap/evidence/marked-pairs/gap.json) · [Replay](roadmap/elliptic_balance.py) |
| Uniform marking test | Uniform two-row weights at each complete triple force zero switch output. | [Reconstruction](roadmap/QUARTIC-SWITCH.md#7-why-uniform-markings-cannot-work) | [Generator](roadmap/elliptic_moments.py) |
| Quartic generation | Research proof for complete triples in translates of $E[3]$ or $E[4]$. The exceptional four-torsion models have combined ranks 162 and 4 in dimension 166. | [Proof and reproduction](roadmap/QUARTIC-FOUR.md) · [Lifts](roadmap/evidence/quartic-four/lifts.json) | [Generator](roadmap/elliptic_quartic.py) · [Three-torsion](roadmap/elliptic_three.py) · [Certificate](roadmap/evidence/quartic-four/gap.json) |
| Cross-pencil calculation | The odd incidence ranks are 174 and 906 in dimension 1,080. Zero gap with both vertex conditions. Every relative cycle lifts modulo translation in the odd part. The four-fibre kernel modulo higher boundaries is open. | [Switches](roadmap/SWITCHES.md) · [Quartic](roadmap/QUARTIC-SWITCH.md) · [Lifting test](roadmap/LOWER-LIFT.md) | [Generator](roadmap/elliptic_switch.py) · [Certificate](roadmap/evidence/pencil-switch/gap.json) |
| Translation quotient | Conditional identification of the absolute group with $K/R$ using the [lower image calculation](roadmap/LOW-IMAGE.md). | [Detection](roadmap/COINVARIANTS.md) · [Volume](roadmap/VOLUME.md) | Review the [family comparison](roadmap/FAMILY-QUOTIENT.md) |
| Pencil fillings | Verified. Five pencils and lower corrections give the complete 557-term filling. All sums on a 17-point infinite-order progression close for defect-two normal inputs. | [Proof](roadmap/PENCILS.md) · [Chain](roadmap/evidence/pencil-solve/full/chain.json) | [Generator](roadmap/elliptic_fill.py) · [Separate replay](roadmap/replay_pencils.py) |
| Beyond the window | Conditional arguments for cyclic support and for the image of all defect-at-most-two inputs. Defect four reduces to three. A [common reflection](roadmap/SINGLETON.md) treats lifts of three-plus-one sums subject to the comparisons. | [Cyclic](roadmap/CYCLIC.md) · [Variation](roadmap/VARIATION.md) · [Descent](roadmap/DESCENT.md) | [Triangle check](roadmap/elliptic_triangle.py) · Review the comparisons |
| All-weight rank test | Draft reduction. Disjoint translates multiply the dimension modulo base by the number of copies. The required upper bound is open. | [Proof plan](roadmap/CLOSURE.md#3-a-rank-test-that-reaches-every-weight) | Argument for review |
| Odd periods | Research proof. All unipotent periods vanish. Infinite-dimensional kernel even on the faithful part for the specified levels on the test curve. | [Joins](roadmap/JOINS.md) · [Graph](roadmap/PERIODS.md) · [Parity](roadmap/PARITY.md) | Matrix check in the same script |
| Rank-six support | Draft proofs. All fillings have bounded slopes. It suffices to bound the number of simple chambers. The arithmetic bound depends on the field. | [Slopes](roadmap/HN.md) · [Reduction](roadmap/SPLIT-LOCUS.md) · [Bounds](roadmap/FILLINGS.md) | [Local checker](roadmap/rank_six.py) · [Certificate](roadmap/evidence/rank-six/gap.json) |
| Product obstruction | A stabilized square on the example curve over algebraic constants has unbounded filling size. Its transgression is even. The odd primitive problem remains open. | [Square](roadmap/SQUARE.md) · [Frames](roadmap/FRAMES.md) · [Transgression](roadmap/SYMPLECTIC.md) | Research proofs for review |
| Arithmetic reductions | Draft proofs. Rank five is the only possible first rank on the affine elliptic curve. One quadratic extension suffices per characteristic for all weights. | [Orbit](roadmap/ORBIT.md) · [Good reduction](roadmap/FINITE-ORBIT.md) · [Independent copies](roadmap/SWAP.md) | [Cut matrices](roadmap/orbit_cuts.py) check only §3 of the orbit argument |
| One pair at a fixed separable quadratic $B$ | Research proof that $D(k_B)^-$ surjects onto the corrected cubic classes. Finite fields close by averaging. | [Six terms](roadmap/SIX.md) · [Correction](roadmap/CORRECTION.md) | [Sign checks](roadmap/w3_six.py) |
| Relative comparison and residue support | Conditional on the cited comparisons. Through degree three in characteristic zero, only input primes can contribute when there is no cyclic cubic factor. | [Comparison](roadmap/RELATIVE.md) · [Quadratic points](roadmap/PURITY3.md) · [Cubic points](roadmap/CUBICPRIME.md) | Written arguments |
| All weights and all fields | Research proof of equivalence to a dimension bound. The bound is open. | [HORNER.md](roadmap/HORNER.md) | [horner.py](roadmap/horner.py) checks substitutions and arithmetic only |
| t-degree 3 over $\mathbb F_3$ | Evidence. The modular test reaches gap zero with t-degree 4 relations when irreducible cubics occur | [W3.md §6.3](roadmap/W3.md#63-t-degree-3-over-mathbb-f_3) | registry `w3-deg3-F3-level2` |

## 3. Open work, in order

**Common lifts, 30 December 2026.** The [two enlargements](roadmap/AFFINE-FAMILIES.md) apply for any finite number of parameter copies on a nonempty open locus. In particular all ten remaining directions from the sixteen-label example in the transfer note lift on 26 labels, where six other directions remain. The six-copy bound requires an invariant kernel under finite permutations in an infinite system. A general dependent support requires another argument.

**Low-degree homology, 30 December 2026.** The [inertia calculation](roadmap/INERTIA.md) gives a proof on paper that rational first homology of the pure unpointed group is the third augmentation power and that rational second homology is generated by common rulings. Test the pointed analogue using the extra fibre condition. Formula (23) is the displacement around the square of a proposed pairing. Proposition 7 excludes the direct assignment of centres across the ten planes. The reflected columns do not settle the geometric problem.

**Relative classes, 30 December 2026.** [Forgetting the centre](roadmap/RELATIVE-CENTRES.md) replaces the absolute map on numerically corrected lifts by (2). Theorem 2 supplies lifts with zero output on unpointed inertia classes. Theorem 5 gives three terms to examine, using (16) for their coefficient groups. Neither (13) nor regularization kills the remaining map by itself.

**Plane holonomy, 30 December 2026.** [Common resolution](roadmap/PLANE-SWITCHES.md) and [the ruling sequence](roadmap/RULING-RESOLUTION.md) give the second marked test for virtually free groups of loops. The outstanding sufficient condition is vanishing of the map (8). Proving generation of the loop group by its individual transformations would not prove the required third homology statement.

**Fixed-face obstruction, 29 December 2026.** [The two-letter theorem](roadmap/UNPAIRED.md) reduces the entire terminal search to generator shifts of closed four-lists. The outstanding equality is (2) with zero quotient. [An explicit cycle](roadmap/UNPAIRED-EXAMPLES.md) has two different minimum fillings in the combined menu. The next question is how to obtain closed arguments for arbitrary endpoint cancellations, including transport without a finite orbit.

**Pencil network, 29 December 2026.** The [signed table](roadmap/PENCIL-NETWORK.md) has a sharp six-row separator with twenty disjoint copies. This resolves the quantitative question for the fixed correction family. The step to arbitrary mixed input still requires a generation argument.

**Projective patches, 29 December 2026.** The [projective family](roadmap/PROJECTIVE-PATCHES.md) already contains the group homology summand with just six labels per patch in degree four. Arbitrary projectivities over the base field still preserve it. Check any proposed enlargement on the torus example in Section 6, whose ambient class is zero.

**Five directions, 29 December 2026.** Use [the graph construction](roadmap/FIVE-REGULAR.md) to start with independent labels and simple pair intersections. One extra patch can handle a single star of the underlying simplicial complex. Compatibility on overlaps is essential. [Exterior jets](roadmap/EXTERIOR-JETS.md) classify the smallest rows and [the new replay](roadmap/WEB-OBSTRUCTION.md) locates the obstruction to one deformation.

**Finite variables, 29 December 2026.** Use [the three-variable test](roadmap/VARIABLES.md) inside $k(X)(t_1,t_2)$ for the elliptic case. Failing that, work with the simultaneous congruence version and target the image in (2) with two further variables. [The two-point test](roadmap/TWO-POINTS.md) has the same unknown group. Taking local charts separately loses the class. In dimension one this actually happens over the algebraic numbers.

**Rational cover, 29 December 2026.** The [fixed support result](roadmap/PLACE-MOVING.md#fixed-support-and-rank-for-moving-one-class) gives a depth-independent bound on the number of simple wedges, after choosing one ambient filling. For a discrete place with residue $k$ in characteristic zero it would suffice to force a common finite-dimensional space of entries. The approximating polynomials currently have growing degree. This test and the [Čech triangle problem](roadmap/RATIONAL-COVER.md) are both open.

**Local comparison, 29 December 2026.** [Equation (12)](roadmap/LOCAL-SYMBOLS.md#completion-and-separation) asks for injectivity of the map on ordinary rational Milnor $K_2$ to the completion. For the cubic in the handover take $f=T^2-(x^3-x+1)$, $m=2$. A formal coefficient field gives a contraction only after completion. For larger weights the intermediate rows of (6) must also be handled.

**Rational overlaps, 29 December 2026.** [The flow test](roadmap/FOUR-PATCHES.md#3-from-projected-cycles-to-skew-tensors) measures exactly what is needed on rationally supported lists. For five fields test whether extra identities on the gaps force cancellation beyond triangle splitting. A five-list generating a positive-genus field requires a further argument. For involutions the [simultaneous correction](roadmap/FAREY.md) is verified in Lean on all transcendental parameters.

**Six labels, 29 December 2026.** [The matching equation](roadmap/SIX-LABELS.md#6-a-matching-equation) removes the central pencil and recovers every other pencil from a single diameter. Seek one solution of (5) for all values in (9). The six finite-field relation matrices are saturated in the free odd coordinates. Their moment cokernels are finite.

**Finite rank, 29 December 2026.** See [GLN](roadmap/GLN.md) for what transfers from constantterm/gln. The [uniform question](roadmap/HANKEL.md#6-a-uniform-question-over-finite-fields) is still open. Solving each finite input separately, or matching every bounded length without a rank control, is insufficient.

**Integral circuits, 29 December 2026.** Use the [new rational filling](lean/BeilinsonSoule/CircuitOrbit.lean) when the edge component has zero projected incidence. A four-face term may have to cancel nonzero incidence. The seven integral periods alone impose no constraint in the rational problem.

**Angular normalization, 29 December 2026.** In [the normal form](roadmap/ANGLE-NORMAL.md#6-cubic-partitions) it remains to choose the extension of a functional on cycles so that it vanishes on all cubic rows missing the distinguished fibre. An arbitrary extension need not do so. A change by a cochain constant along switches preserves the edge condition.

**One weight higher, 29 December 2026.** Try to bound [the cubic homology](roadmap/RATIONAL-FIELDS.md#1-statement-over-a-rational-base) over the rational function field. Every group-cycle contribution in degree seven there is zero. Arbitrary cycles of moments can use unrelated identifications on their faces. The remaining differential in (3) is the fifth differential for the curve test.

**Quadratic criterion, 29 December 2026.** At weight two use [one moment on the derived group](roadmap/VIRTUAL-CHARACTERS.md#7-what-remains-in-degree-four) of the joint closure. Proper faces of the relative input have zero moment automatically. In comparing a proposed filling, isolate factors only after taking a common group for all the faces. Individual closures lose diagonal identifications. The required finite combination is unknown.

**Finite-face input, 29 December 2026.** Use [the single simplex](roadmap/ONE-SIMPLEX.md) in place of a balanced cycle of many words. Try the weight test with a common multiple of the face orders as in [equation (11)](roadmap/FINITE-FACES.md#7-a-single-exponent-test). A based function always fills the word equation. The price for converting to a cyclic function is spelled out in [the cut equation](roadmap/FREE-PATHS.md#7-a-different-equation-on-a-supplied-input).

**Word primitives, 29 December 2026.** Review [the derived pairing and (6)](roadmap/FREE-GROUPS.md#3-evaluation-on-a-representation-of-an-arbitrary-group). In characteristic zero construct $h$ in (7) for arbitrary cycles, keeping finite representation dimension. Test simultaneous changes of all the arrows of either direction in [the square complex](roadmap/TWO-DIRECTIONS.md). Distinguish split comparisons from [the passage to composition factors](roadmap/MATCHING.md). For elliptic curves it suffices to kill the reflected sum $J$ in [the shape calculation](roadmap/REFLECTION.md) on the stated kernel. None of these tests is settled in general.

**Shape and support, 29 December 2026.** Audit [the projection](roadmap/POINT-SUMS.md) and the [companion calculation](roadmap/COMPANION-DEFECT.md). Seek a proof that a closed sum of differences of switches with identical point-sum labels lies in the sum of quartics and the common kernel. Work with the entire closed sum. An individual difference may have nonzero marked rows. Independently, the [Lean support argument](roadmap/BAR-GROWTH.md) still needs an ingredient specific to the selector to reach arbitrary input lengths. Groups in general have nonzero rational homology.

**Closed switches, 29 December 2026.** Audit [the simultaneous move](roadmap/CLOSED-SWITCHES.md) and its [signed exceptional matrix](roadmap/SWITCH-PANELS.md). For the second test, the next problem is to factor the difference of a quartic-annihilating unmarked functional through marked deletion on a single nonempty open. Check that the primitive has the same value wherever a marked row recurs.

**Review and next obstruction, 29 December 2026.** Audit [the proposed first-test proof](roadmap/FIRST-TEST.md) from the box identities through the simultaneous open conditions. Only selected algebraic steps have Lean proofs. For a finite marked lift the remaining goal is zero in the [quotient of three-cycles by the images of zero-output lifts](roadmap/PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation). The volume example rules out demanding a filling of every fixed lift. The independent all-weight question remains open.

**Pointwise periods, 29 December 2026.** First subtract the [symmetric correction](roadmap/LOG-PERIODS.md) to set the entire pointwise period to zero. A single affine generator can have nonzero period. Use the [translated box theorem](roadmap/AFFINE-BOXES.md) to compare functions of two labels across the companion triangles. The exceptional scalar directions still matter. The [six-row separator](roadmap/ALPHA11.md) is optimal only in its restricted coordinates and pairs nontrivially with the restored top column.

**Affine cycles, 29 December 2026.** Work with [types I and II](roadmap/AFFINE-WINDOWS.md#3-two-families). Test for fillings by actual degree-two five-lists, allowing the diagonal relation and the earlier symmetric rectangles. The projective proof uses odd inversion at the distinguished zero. Preserve the special case of axes of order two. A single summand need not come from an actual switch error, so a failed unrestricted test requires a separate check on the sum. Even a positive solution leaves [the second marked test](roadmap/PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation).

**Generic triples, 29 December 2026.** Audit [the simultaneous rank and open conditions](roadmap/GENERIC-TRIPLES.md). In the second stage check the two special fibres of the ordered surface, the test for simultaneous equalities and the trace subtraction at specialization. Seek a finite solution for all mixed inputs whose triples are individually generic. A relation between several generic triples can survive this move.

**Mixed lifts, 29 December 2026.** Start at [the finite gluing equation](roadmap/MIXED-LIFTS.md#4-the-open-equation). The star construction uses an open in fibre parameters. Covering arbitrary inputs forces special coincidences. For each actual cycle find a finite enlargement satisfying both equations there, or use other boundaries. A separator for 85 columns disappears at 86. Check [the improved degree cutoff](roadmap/CYCLIC-AUDIT.md) and [the new support bounds](roadmap/SHORT-EXTENSION.md) independently. Keep the selector for longer connected cycles.

**Cubic pencils.** Check [the finite model search](roadmap/CYCLIC-QUARTICS.md#6-a-uniform-bound-by-input-length), [the cutoff and highest weights](roadmap/CYCLIC-QUARTICS.md#2-degrees-at-least-21) and [the switch paths](roadmap/PENCIL-MOVING.md#3-obtaining-the-restricted-lift). It suffices to fill arbitrary mixed cycles on one nonempty open of the normalized centre plane. The new representative still uses several pencils in general. Its terms on a single pencil need not pass the switch test.

**Cubic circuits.** Review [the four-face comparison](roadmap/CUBIC-CIRCUITS.md#4-comparing-the-four-face-lists), [local elimination](roadmap/CYCLIC-FRAMES.md#3-local-calculation-away-from-finitely-many-characters) and [the variation step](roadmap/CYCLIC-FRAMES.md#5-variation-kills-this-polynomial). The theorem uses one order-three quotient pencil up to translation. For [noncyclic pencils](roadmap/CYCLIC-FRAMES.md#7-multiplication-on-cyclic-and-other-pencils) multiplication by $n\ge2$ carries at most $2n^2$ unramified fibres to common-value triples in any one output pencil. In a cone calculation keep the fibre through the omitted mark in every term. The general map and the all-weight bound are open.

**BS107–114.** Review the local projective-list comparison in [CUBIC-ROWS §1](roadmap/CUBIC-ROWS.md#1-translation-and-families-for-projective-lists). Test generation in [the remaining kernel](roadmap/CUBIC-ROWS.md#4-a-single-kernel-still-to-test), including cubic rows shared across different high lines. In [the worked example](roadmap/CUBIC-ROWS.md#5-a-rational-family-and-a-complete-finite-calculation) the missing direction moves to a covered one by rational specialization. For [unrestricted support](roadmap/SHORT-SUPPORT.md) use the projected matrix words. An unprojected group theorem at every support would contradict the determinant example. Elliptic and full vanishing remain open.

**BS99–106.** The [adjoint trace test](roadmap/TWISTED-LISTS.md#6-a-finite-trace-test-for-the-remaining-elliptic-inputs) reduces the family of elliptic curves to dense groups with full trace field. Test generation after lifting the twisted cycle to the full signed simplex. A pairing over the twisted field with proper joint Zariski closure suffices, including the null-line case. Check the retained fields on both sides separately, since [the joint field may be elliptic](roadmap/TWO-FIELDS.md#4-a-family-with-joint-elliptic-trace-field). For arbitrary ranks seek a sequence of [linear changes and rational charts](roadmap/LINEAR-LAYERS.md#2-a-descent-test-with-no-rank-cutoff). The missing [uniform support bound](roadmap/LINEAR-LAYERS.md#5-a-support-bound-equivalent-to-the-full-target) is equivalent to the full conjecture. The elliptic case and the full target are open.

**First actions after the PR #9 audit.** Use [the revised plan](roadmap/CLOSURE.md). Discard optimized replay reports. Rebuild with assertions enabled and check the three files as in [SUMS §5](roadmap/SUMS.md#5-from-the-certificate-to-the-full-cycle). The archive was verified unchanged. Reproduce [both pencil solves](roadmap/PENCILS.md#5-reproduction) including the lower correction. The old gap is still one for the original columns. The enlarged library fills it.

### 3.1 Review the local proof and its field consequence

- **Finite groups.** Check [the Fourier argument](roadmap/FINITE.md) and its treatment of invalid instances. For a $C_3$ slice in $\mathbb Z\oplus C_3$, check the [five-column lift](roadmap/DEGREE-TWO.md). The exception applies to the whole group $C_3$.
- **Induction.** Read [LOCAL.md](roadmap/LOCAL.md) in order. Check that the [large-span moves](roadmap/RANK.md) and [span-two moves](roadmap/SKEW.md) retain every term. In adjacent slices check the localization argument, the computation of the quotient by the augmentation ideal and the use of [one alternating witness](roadmap/WEDGE.md) across multiple intervals.
- **Termination.** The spanning proof gives a finite witness for every input. Hence rational elimination on growing boxes terminates. Keep all exterior coordinates. A practical width bound in general rank would improve the construction. The [rank-one algorithm](roadmap/L-Z-C2.md) already controls the width for $\mathbb Z\times C_2$.
- **Prescribed primes.** The torus $k_P^\times/k^\times$ is in bijection with $\mathbb P^1(k)$ for each irreducible quadratic $P$. It has order three precisely over $\mathbb F_2$. Check that case directly. Extra torsion at prescribed primes, such as the order-four class of $1+i$ over $\mathbb Q$, is covered by the general theorem.
- **Field lift.** Check [Step A](roadmap/W3.md#3-reduction-to-a-local-problem-at-each-irreducible-quadratic), lift the local witnesses to whole instances of $E$, and keep all split and lower-degree terms. Apply the [quadratic identity](roadmap/SPLIT.md) and [degree-one lemma](campaign22/PLAN.md#a-solved-base-case-and-a-canonical-target-for-split-maps) to the closed remainder. The input bound is on the degree of each rational map.

### 3.2 Extend degree descent

For a closed input of degree at most three whose fibre factors all have degree at most two, the [three-pair](roadmap/MIXED.md) and [two-pair](roadmap/TWO-PAIRS.md) reductions leave at most one irreducible pair per cubic. The [six-term identity](roadmap/SIX.md) solves the [one-pair problem](roadmap/ONE-PAIR.md) over all finite fields and number fields. The [correction theorem](roadmap/CORRECTION.md) identifies exactly which classes the construction reaches. Use [reflection](roadmap/TRANSLATION.md) when the quadratic is purely inseparable. General one-pair descent and irreducible cubic fibres remain open.

- **Two explicit targets.** For zero, kill the moment kernel in the [source presentation](roadmap/CIRCLE.md) modulo the indicated relations. For surjectivity, prove the [restricted expansion](roadmap/TRANSGRESSION.md#6-the-remaining-comparison) of inverse transfers. Audit the chain comparison and scale separately. The [bounded correction](roadmap/CUBE.md) concerns only inputs already given as cubics. The joint test over $\mathbb R$ at $t^2+1$ suffices for weight two in degree zero throughout characteristic zero by [independent copies](roadmap/SWAP.md).
- **First arithmetic test.** Check [the endomorphism at a quadratic point](roadmap/CORRECTION.md#5-the-endomorphism-at-a-quadratic-point) by tracing the five-point construction through the edge and localization maps. At $t^2-(y^3+17)$ over $\mathbb Q(y)$ separate two questions. Does the endomorphism vanish? Is it surjective onto the full relative residue group? The current surjection only concerns the image of the specified cubics.
- **Support.** Audit [the specialization argument](roadmap/RELATIVE.md) at a bad point, then [the torus action](roadmap/PURITY3.md) and [involution descent](roadmap/CUBICPRIME.md). Extension of constants need not induce an injection on relative residue quotients.
- **Cubics.** [Campaign 23](campaign22/PLAN.md#23--derive-a-formal-split-fibre-rule) now has a [split cubic rule](roadmap/CUBIC.md) including repeated fibres. Seek a reduction when the three fibres do not all split. Distinguish maps with a cubic prime in a fibre from those involving only linear and quadratic factors.
- **Quartics.** The cubic note treats split compositions with a quadratic outer map. The general split quartic move can leave two other quartics and one new irreducible quadratic factor. Remove these before claiming descent.
- **Separate question.** Conjecture W3₂ in characteristic other than two restricts the 22-term relations to translates of $E$. The unrestricted quadratic identity settles (S) for the full presentation. It leaves this restriction open.
- **Ruled out.** The [single-centre counterexample](roadmap/SPLIT-OBSTRUCTION.md) rules out (S$_T$) even with no window bound. The functional vanishes on expansions of all quadruples in $\mathbb Z/4$, including images of valid quadruples that become invalid under projection.
- **Correction.** The earlier split test dropped non-degree-one terms when their line sums lay outside the relation window. For $\mathbb Z\times\mathbb Z/2$ with input radius one and relation radius three, the corrected exact gap is five. The commands in §5 reproduce the [corrected calculation](roadmap/W3.md#62-evidence-for-s_t).

### 3.3 Full conjecture in parallel

- **Four-fibre equation.** Preserve both [source witnesses](roadmap/FRAME-RESIDUES.md#1-the-source-and-a-single-differential). Use [twenty-output relations](roadmap/FIBRE-RESIDUES.md#3-twenty-outputs-suffice-for-an-incoming-generator-family) and project every column, including low deletions. Use the [simultaneous system](roadmap/FIBRE-RESIDUES.md#triangular-transfers-including-special-inputs) $T=Da+\Pi b$, $Fb=0$. The [signed return test](roadmap/RESIDUE-RETURNS.md#1-what-a-signed-return-certifies) isolates surviving combinations. Seek their simultaneous generation by coupled moves, since [two high entries](roadmap/RESIDUE-RETURNS.md#3-why-two-high-entries-cannot-finish-order-five) alone cannot achieve this.
- **Full support.** [The interior faces and proper supports](roadmap/FLAG-OVERLAPS.md#4-which-terminal-sums-vanish) have fillings. Seek a sum of cycles satisfying [the covector test](roadmap/FLAG-OVERLAPS.md#6-a-sufficient-condition-with-varying-covectors) in the required class, or another independent relation. Keep both primitive witnesses and [check the coefficient](roadmap/FLAG-OVERLAPS.md#7-the-primitive-coefficient-and-the-remaining-assertion). The nonbounding test fails the primitive restriction.
- **Exterior image.** Prove [inclusion (2)](roadmap/COMMON-SOURCE.md#3-recovering-the-part-at-the-common-determinant) on prescribed primitive inputs. Concentration at one determinant gives independent tails there. A nonzero combination requires corrections on other determinants.
- **Source equation.** Construct [the factorization](roadmap/SOURCE-FACTORIZATION.md#5-encoding-the-actual-primitive-restriction) on every finite source with both auxiliary boundaries allowed. Alternatively prove [the dual inclusion](roadmap/SOURCE-FACTORIZATION.md#6-which-separating-functionals-can-survive) for unrestricted reciprocity functionals. An example with nonzero determinant pairing fails the required doubling test.
- **Joint transfers.** Prove existence in [the two panel equations](roadmap/FLAG-TRANSFERS.md#4-the-two-equations-and-their-separate-solutions) for every prescribed input. [The gluing theorem](roadmap/TRANSLATED-GLUING.md#1-statement-and-terminating-construction) handles one class with genuine translation loops. A proof for arbitrary correlations between the exterior and central determinants is missing.
- **Flag equations.** Solve [equation (3)](roadmap/TERMINAL-FLAGS.md#3-five-insertions-compute-the-incoming-map) for every prescribed sum. All exterior flags count. [RE2](roadmap/TERMINAL-FLAGS.md#4-a-filling-across-three-different-determinants) checks a constructed example with shared flags across three different determinants.
- **Terminal comparison.** Apply [equation (1)](roadmap/TERMINAL-GRIDS.md) to the actual sum extracted from the grid target. Use all determinants in a single equation modulo deficient arrays and deletion cycles. The [900-row comparison](roadmap/TERMINAL-GRIDS.md#6-exact-comparison) checks the sign and every child of a basis sum.
- **Generation in degree four.** For [general height-six sources](roadmap/GRID-BLOCKS.md) include all the terms of the triangular inverse. For the [height-five target](roadmap/TWO-TOPS.md) one may leave at most two highest minors. Alternatively apply [the one-label calculation](roadmap/FIVE-SYMBOLS.md) at every highest minor, including ties. Prove simultaneous membership in its equation (1) or kill the signed basis sum in (3). Check the complete matrices with `python3 -IB roadmap/grid_blocks.py --engine ../Riemann-Encabulator-2`.
- **Strict descent.** Use [the open conditions](roadmap/STRICT-GRIDS.md#3-compatible-open-conditions-and-ties) on the unprojected top terms. Check new lower faces before repeating. The [tied-pivot test](roadmap/STRICT-GRIDS.md#5-exact-descent-at-order-six) keeps all order-six rows and records the lower residual. Use [iteration and specialization](roadmap/ITERATED-GRIDS.md) on group inputs. Solve [the prepared equation](roadmap/FIVE-SIX-GRIDS.md) with all exterior rows at five and six. The 20-grid family gives one exact relation. General generation remains open.
- **Full-field rows.** Apply [both plane tests and the height cutoff](roadmap/DUAL-CONES.md#1-the-new-test) on all signed rows. Use [the rectangle lifts](roadmap/DETERMINANT-LINKS.md#2-the-obstruction-and-its-inverse-construction) before projection. Track the entire new support. The [order-five example](roadmap/DETERMINANT-LINKS.md#5-exact-example-at-the-first-remaining-order) detects a false stopping rule. Prove a finite global repair allowing equal or higher intermediate orders.
- **Paired stars.** Test the [row-wise cone](roadmap/PAIRED-STARS.md#1-a-cone-specific-to-each-tuple) and the [polynomial-subring criterion](roadmap/PAIRED-STARS.md#4-sufficiency-over-a-polynomial-subring) after collecting the elliptic signs. Use [the joint repair](roadmap/PAIRED-STARS.md#7-a-simultaneous-projection-on-the-entire-equation) to discard both families simultaneously. Resolve the surviving interactions between product pencils.
- **Stable duality.** [Solve (1)](roadmap/STAR-DUALITY.md#6-the-elliptic-sign-and-a-terminating-partial-filling) after the two sign projections. Remove matched opposite minors. Use symmetric six-tuples in the sense of linear combinations and keep every exterior row. [The general mixed test](roadmap/STAR-DUALITY.md#5-removing-the-vector-homology-test-in-all-weights) suffices in all degrees.
- **Star kernel.** For odd elliptic inputs [solve (9)](roadmap/STAR-KERNEL.md#4-which-relative-generators-can-enter-the-repair) on all quadruples, including exterior ones. Try splitting the target into [simultaneously labelled cycles](roadmap/STAR-KERNEL.md#5-a-terminating-descent-with-determinant-labels) plus relative generators. [Check the trace](roadmap/STAR-KERNEL.md#8-overlapping-lists-and-the-obstruction-before-forgetting-labels) before retaining group labels. For arbitrary chains outside the first-failure comparison keep the vector homology test too.
- **Two markings.** [Compute the rank-two targets](roadmap/RANK-TWO.md#2-a-target-computed-from-the-cycle) from actual group cycles. Seek a change in the kernel of the star map turning their configurations into vector boundaries. The shared-list argument leaves arbitrary coincidences open.
- **Shared elliptic faces.** [Solve both equations on the same chain](roadmap/TORUS-CYCLES.md#4-consequence-for-simultaneous-equations). Look for a reduction of arbitrary collected faces to [the shared family or its flag test](roadmap/SHARED-FACES.md#4-a-finite-extension-test). Incompatible translations alone no longer obstruct primitive detection.
- **A common elliptic determinant.** [Apply simplex coning](roadmap/COLUMN-POOL.md) where compatible columns over a single determinant exist. Compare different choices of determinant and row scaling before extending this to general primitive cycles.
- **Elliptic terminal complex.** [Use the outgoing equations](roadmap/TERMINAL-DIFFERENTIAL.md) to force a common coefficient on private parts of overlapping supports. A general covering or generation theorem for primitive cycles is missing.
- **A small pole window.** Use [the exact test](roadmap/POLE-WINDOW.md#1-the-test-and-its-quantifiers). At elliptic rank five seek a joint span proof using deletions and the thirty-row family. The construction from a stabilized boundary proves necessity only.
- **Comparing pole reductions.** [Compare the lifts](roadmap/COMPARING-LIFTS.md) before cancelling terminal coefficients. The theorem covers general balanced evaluations and general deletions. No moving argument for unrestricted relations is known here.
- **Single-degree targets.** [Reduce the whole group input](roadmap/SIMULTANEOUS-DESCENT.md#4-pole-bound-and-application-to-every-group-target) and seek a spanning argument for those sums. [Sharp relations](roadmap/SIMULTANEOUS-DESCENT.md#6-sharp-fillings-one-order-higher) link many terminal rows at once.
- **Projective determinant descent.** Use [column scalings and rank projection](roadmap/PROJECTIVE-SYMBOLS.md). Match every surviving full-rank row. Apply the mixed wedge criterion only before discarding dependent arrays.
- **Determinant symbols.** Find [bounded evaluations](roadmap/DETERMINANT-SYMBOLS.md#5-eliminating-the-deletion-columns) giving a deletion cycle with zero full wedge at every determinant. Include mixed terms between points.
- **Trace-fibre fillings.** Remove [these cycles](roadmap/TRACE-FIBRES.md) from the bounded target. Test passive vertices, exceptional reductions and shared edges before combining the remaining columns.
- **Bounded rank-two relations.** Test [equation (1)](roadmap/BOUNDED-RELATIONS.md). In genus one include every exterior row through order 19 and diagonal inputs generated by functions of degree two.
- **Independent line twists.** Choose auxiliary lines using [the twist test](roadmap/PICARD-FLAGS.md#3-what-to-enumerate). Keep full upper equations. A common core line can still prevent cancellation at type zero.
- **Uniform elliptic generation.** Solve [the bounded target equation](roadmap/UNIFORM-GENERATION.md#6-scope-and-replay) with all exterior rows retained. The bound concerns the input, without a corresponding bound on the solution.
- **Large single traces.** Compute [the residual](roadmap/HIGH-TRACES.md#3-what-remains-after-the-contraction) on incompatible comparisons. A bound on the single labels alone does not reduce the commutator orders.
- **Mixed quartics.** Use [the separation estimate](roadmap/MIXED-QUARTICS.md#1-comparing-inverse-conjugators-at-an-edge) at larger orders. The missing step is a reduction of an arbitrary representative modulo diagonal images, or a filling without the bound.
- **Flag incidences.** Start with [every incident column](roadmap/FLAG-INCIDENCE.md#3-telescoping-and-termination) at each prescribed row. Keep the outside equations. The link example requires other type-zero vertices. Seek a termination argument for this change of vertex.
- **Quartic lattices.** The [separation argument](roadmap/QUARTIC-LATTICES.md#6-what-this-resolves) works between the semisimple cases of order four. [Mixed quartics](roadmap/MIXED-QUARTICS.md) combines the lower orders and the unipotent reductions through order four.
- **Two elliptic fibres.** Use the [simultaneous square formula](roadmap/QUARTIC-FIBRES.md#4-a-simultaneous-square-formula) on cycles with all three traces in $k[x]$. For other inputs check the field of each shared symbol before separating pairs.
- **Low commutators.** Reduce the [square residual](roadmap/LOW-COMMUTATORS.md#1-filling-pairs-and-keeping-the-residual) at higher pole order by lifting entire single-labelled cubes. The first new order is four. Include the cross terms when several pole orders occur.
- **One flag at two places.** Fix the [graph target](roadmap/FLAG-CUT.md#4-a-single-line-and-graph-cycles) before searching. A circuit at one horizontal flag must be counted at every one of its horizontal faces. Seek a terminating construction for their sum.
- **Four directions.** Use the [integrality calculation](roadmap/FOUR-PATTERNS.md#1-which-translations-matter) even at multiple branch zeros. Test which exceptional patterns survive with more marks. Seek a reduction from general pairs to these families, retaining all single-label rows.
- **Translated boxes.** Check the [short translations](roadmap/TRANSLATED-BOXES.md#2-a-sufficient-condition-with-no-bound-on-the-number-of-zeros) of each label separately. The [modulus-three defect](roadmap/TRANSLATED-BOXES.md#4-why-the-unrestricted-finite-argument-stops-at-three) is excluded for four directions on elliptic curves with simple branch zeros. Test other subgroups separately.
- **Matrix loops.** Use the [edge equation](roadmap/MATRIX-LOOPS.md#5-the-edge-equation) with the full single-label row. Identify the fixed subtree for each pair and compare different boxes before imposing any extra relations. The [proved family](roadmap/MATRIX-BOX.md) separates different signed orbit maps by adjoining a pair for each nonzero single label.
- **Additive flags.** Follow the [closure plan](roadmap/EXECUTION.md). Use the graph cycles to satisfy the first rows automatically and solve the remaining equations with all module labels. The upper bound must apply to the same representative throughout.
- **Quantitative transfer.** Use the [same two block maps](roadmap/PUNCTURE-TRANSFER.md#5-using-the-same-primitive-on-both-sides) on the same absolute tree filling. The two ordinary type sets after transfer are disjoint. Seek savings within each family. An ordinary rank-six bound would require a separate comparison.
- **Two fixed types.** Use [the seven-position match](roadmap/ANCHOR-PAIRS.md#3-matching-seven-face-positions) on the comparison chain. Record both choices over the same base pair when constructing [the remaining rectangles](roadmap/ANCHOR-PAIRS.md#4-rectangles-and-the-last-nine-positions). The geometric generators still need to cover the repeated remainder.
- **Double boundaries.** At rank 48 build [the sixteen-term columns](roadmap/DOUBLE-BOUNDARIES.md#7-exact-finite-tests-and-limits) with simultaneous orbit labels, retaining exterior terms. The [higher-degree reduction](roadmap/DOUBLE-BOUNDARIES.md#6-higher-degrees) still needs a filling.
- **Two punctures.** In [the elliptic equation](roadmap/TWO-PUNCTURES.md#4-one-equation-for-the-elliptic-case) take full triangle cycles in the quotient by each tetrahedron stabilizer. Preserve the side equations in [the general test](roadmap/TWO-PUNCTURES.md#5-all-weights-and-all-fields). A comparison is available at a first failure. Its middle component still needs to bound.
- **Exterior powers.** Use [the same group input](roadmap/EXTERIOR-MAPS.md) for all representations. The [cofinal bound](roadmap/LATTICE-INTERVALS.md#4-cofinal-estimates-in-arbitrary-stable-size) still needs an independent upper estimate.
- **Disjoint translates.** Build the [rank test](roadmap/CLOSURE.md#3-a-rank-test-that-reaches-every-weight) in weights three and four with the wrong-degree control. The universal step needs a verified relation for every closed input across all weights and prime fields.
- **Alternating classes.** [HORNER.md](roadmap/HORNER.md) §8 asks for an upper bound of one over $\mathbb Q$ for even $q$ and zero otherwise. Seek an argument on the smooth open independent of vanishing on the original hypersurface. Deletion alone retains its full contribution.
- **Translation.** The cycle homotopy in [VANISHING.md](roadmap/VANISHING.md) remains another route.

### 3.4 After t-degree 2

- **Gen₂**, a representative of t-degree at most two for each class with the specified residue support, starting with tests at t-degree three.
  - This is where the difference between genus 0 and genus 1 must first appear, so an obstruction to the conjecture would show up here first.
  - At t-degree 3 the local model is not a functor of the torus. The additive identity in [W3.md §6.3](roadmap/W3.md#63-t-degree-3-over-mathbb-f_3) shows why.
- **W2 at t-degree 3.** This tests whether the weight-2 template survives a degree step.
- **Elliptic four-cycles.** Audit the [family comparison](roadmap/VARIATION.md#2-a-comparison-for-families-over-a-local-ring), especially specialization through the rank-two edge. Replay [the switch graph](roadmap/SWITCHES.md#5-reproduction). After [descent](roadmap/DESCENT.md), test the four-fibre kernel against [the quartic relations](roadmap/QUARTIC-SWITCH.md) as in [the plan](roadmap/CLOSURE.md#2-what-would-close-the-elliptic-case). Replay [the four-torsion lifts](roadmap/QUARTIC-FOUR.md#6-reproduction). For general support prove the [marked compatibility](roadmap/QUINTIC.md#5-a-criterion-for-generation-by-the-quartic-boundaries) or construct other boundaries. Keep the centred one- and two-row sums when testing the pair equations. A [local filling](roadmap/PAIR-LINK.md#6-what-remains-to-glue) still needs consistent coefficients across five pairs. Keep all three correction terms. The [fixed-mark bound](roadmap/TREE-BOUNDS.md) counts rank-two cubes only.
- **Opposite panels.** After [the two sign projections](roadmap/EXTERIOR-MAPS.md#3-elliptic-curves-and-double-covers) use [projected apartments](roadmap/OPPOSITE-PANELS.md). Use [the line twist and completion formula](roadmap/GENERIC-LINE.md) to track the new simple panels. Include other link cycles or centres since general insertion directions have private bottom bundles. A positive exterior-square coefficient still needs an independent cancellation.
- **Fixed boundary.** [At most two prescribed directions](roadmap/FOUR-MARKS.md) now suffice for every filling of a cycle in that subcomplex. Use [the moving theorem](roadmap/MOVE-MARKS.md) to choose representatives away from any finite set. Any proposed filling must account for the new representative. In the [graph](roadmap/DISCRIMINANT.md) retain multiple edges after bridge deletion. For arbitrary fields the [generation identity](roadmap/GENERATION.md) keeps the curve contribution explicitly.
- **Orbit and support.** In [the elliptic kernel](roadmap/FIRST-ORBIT.md#5-what-the-elliptic-prisms-must-carry) project each point to top homology before solving the simultaneous equation. For all weights prove an upper bound on the [chosen specializations](roadmap/COFINAL-FILLINGS.md#5-selecting-a-single-sequence-without-exceptional-primes) for primitive inputs only. In the geometric route audit the [synchronized fibres](roadmap/DIAGONAL.md#7-synchronizing-the-fibres-in-characteristic-zero) and seek the required Frobenius relation on simply connected models.
- **Current elliptic tests.** Compute [the odd primitive image](roadmap/ONE-POINT.md#6-scope-and-an-obstruction-to-stronger-claims), or solve [the simple-list test](roadmap/DERIVATIVE-LIFTS.md#5-why-actual-switch-errors-have-zero-period) and simultaneous filling. In the full quotient [transfer](roadmap/CYCLIC-EXTENSION.md) removes cyclic terms under the stated comparisons. The next two items concern the stronger quartic calculation.
- **Current all-weight test.** Seek an inverse on the [single-curve right sides](roadmap/PRIMITIVE-LAWS.md#5-one-curve-and-one-equation-per-class). [Frobenius](roadmap/FROBENIUS-PRODUCTS.md) applies to products under the specified residue condition.
- **Cyclic pencil.** [The finite group proof](roadmap/HESSIAN.md#6-including-all-three-primary-orders) covers all torsion orders on one pencil. [Section 7](roadmap/HESSIAN.md#7-a-finite-difference-identity-for-points-of-infinite-order) gives a finite difference identity on nontorsion points. [The later proof](roadmap/CYCLIC-QUARTICS.md#5-returning-to-finite-chains) gives actual quartic generation for those inputs. [Uniformity by input length](roadmap/CYCLIC-QUARTICS.md#6-a-uniform-bound-by-input-length) follows from a finite list of module presentations. Practical estimates for points of infinite order remain open.
- **Finite interpolation.** Start at [the common point reduction](roadmap/FINITE-LIFT.md#4-a-single-varying-derivative). Solve for the whole sum modulo rectangles. A single five-list can fail degree-two interpolation. A closed lift still needs [simultaneous filling](roadmap/PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation).
- **Linear bound.** Find one dependence for jointly generic evaluations as in [the single-prime test](roadmap/TRANSLATE-BOUND.md#6-exact-linear-rank-and-the-missing-bound). The product bound is automatic for those inputs. [The tensor version](roadmap/TRANSLATE-BOUND.md#7-a-tensor-bound-with-identical-witnesses-on-both-sides) needs a dependence modulo a single product cut and ambient cycles. In [the cubical model](roadmap/TRANSLATE-CHAINS.md#7-allowing-arbitrary-interleavings) retain the weight-one factor next to an unsplit weight-$q$ factor at degree $N+1$.
- **Direct route.** Start with [§§4–6](roadmap/FIBRE-ENERGY.md#6-termination-and-scope). Find a decrease that survives fresh grade choices and detects torsion. Both ends of a tied replacement must be retained. Run `.venv/bin/python -B roadmap/elliptic_energy.py --engine` to reproduce the ranks. The other route through marked lifts still requires finite support.
- **Finite support.** Start with [the two quotients at infinity](roadmap/COMPANIONS.md#5-the-remaining-support-condition). Prove a finite replacement for a locally finite preimage, first for companion corrections. For a finite closed lift, [the bounded remainder](roadmap/HIGH-SWITCHES.md#6-termination-and-scope) includes pure torsion. Do not treat auxiliary labels as a fixed finite set. Test the [cap differences](roadmap/EXTRA-BOUNDARIES.md#7-computing-a-cap-with-eight-lists) for additional relations.
- **Nonuniform markings.** Express the actual errors from switches by [companion differences](roadmap/MARKED-PAIRS.md#6-the-resulting-test). Then solve [the remaining simultaneous problem](roadmap/PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation) modulo zero-output lifts. Attempt descent on [the exceptional terms](roadmap/BALANCED.md#6-the-surviving-cases) or use [extra five-cells](roadmap/FIFTH-DEFECT.md#4-which-extra-relations-this-tests). A fixed lift with nonzero volume cannot bound.
- **Symplectic route.** The [remaining periods](roadmap/PARITY.md#8-an-infinite-dimensional-kernel-on-the-faithful-part) have to be tested on combinations in the transgression image. The graph source itself is infinite dimensional.
- **Primitive fillings.** On each fixed weight-two input, aim for $o(\log\log p)$ [simple chambers](roadmap/SPLIT-LOCUS.md#4-in-fact-only-simple-chambers-need-to-be-counted) along a sequence of residue characteristics. The [arithmetic estimates](roadmap/FILLINGS.md) turn this into a characteristic-zero filling. The [square](roadmap/SQUARE.md) excludes a proof for arbitrary stable homology. Alternatively kill the [odd transgression image](roadmap/SYMPLECTIC.md#7-a-split-quotient-and-the-sign-that-matters) after primitive projection. The entire transgression cannot be zero.
- **Track C, rank five.** Review [the cellular diagram and product argument](roadmap/ORBIT.md) and prove equality of the two orbit images in (3). Equivalently bound [rank-six fillings](roadmap/FINITE-ORBIT.md) of each stabilized weight-two orbit cycle on an infinite set of good reductions. Keep the $K_2$ calibration in [Track C](roadmap/trackC.md).

### 3.5 Housekeeping left from Phase 0 of the plan

- **0.1.** Record the KRS statements used, with page numbers, in `claims.json` as dependencies.
- **0.2.** Pin one Encabulator 2 commit for both the CI audit and the `encabulator-linear` build.
- **0.3.** Withdraw the novelty claim of Theorem A, which is KRS Ex. 10.8 ([PLAN.md §6](roadmap/PLAN.md#phase-0--foundations-s-now)). This changes a public claim, so it needs the owner's approval.

## 4. Decisions that belong to the owner

Do not act on these without the owner's explicit go-ahead:
- **Contacting authors.** Writing to Kupers, Rudenko and Sierra (they plan to treat Remark 10.10 themselves), or to Knudson or Wendt about Track C. Drafts are fine. Sending is not.
- **Public claims.** Withdrawing or adding a novelty claim, and adding the roadmap results to `claims.json`. Today `claims.json` (77 claims) holds no roadmap results; they live in the roadmap write-ups.
- **Publication.** Releasing a preprint or a new version of [paper/weight-two.pdf](paper/weight-two.pdf).

## 5. Set up and check everything

Python 3.12, as in CI (3.13 also works). The exact versions are pinned in [.github/workflows/research.yml](.github/workflows/research.yml).

```bash
python3 -m venv .venv
```

```bash
.venv/bin/python -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
```

SciPy is optional. Only `w3z.py lp` needs it.

```bash
.venv/bin/python -m pip install scipy
```

What CI runs on every push, in order (allow up to the CI budget):

```bash
python3 -IB tests/audit_claims.py && python3 -IB tests/test_workspace.py && python3 -IB tests/test_roadmap.py && python3 -IB tests/test_links.py
```

```bash
.venv/bin/python -B verify.py --enumerate
```

```bash
.venv/bin/python -B tests/test_plan.py
```

```bash
git diff --exit-code
```

The evidence audit needs the [Encabulator 2](https://github.com/HMarcusWH/Riemann-Encabulator-2) checkers at the commit pinned in CI:

```bash
git clone https://github.com/HMarcusWH/Riemann-Encabulator-2 engine && git -C engine checkout 1aa60664a9dd99078fa2f1bb538bee7e8dc2e2ff
```

```bash
python3 -IB tests/audit_evidence.py --engine engine --python-only --require-recheck && python3 -IB tests/test_evidence.py engine
python3 -IB roadmap/stable_flags.py --engine engine
```

Run the local reduction checks from the repository root. The first compares the formulas with the existing edge model. The second computes a window basis from the boundary and replays every witness.

~~~sh
.venv/bin/python -B roadmap/w3_z_c2.py check 60 --repo .
.venv/bin/python -B roadmap/w3_z_c2.py window 10 --repo .
~~~

Check the finite groups, [unit identities](roadmap/UNIT.md), [three-direction witness](roadmap/WEDGE.md) and the exceptional field $\mathbb F_2$. The general arguments require mathematical review.

~~~sh
.venv/bin/python -B roadmap/w3_finite.py
.venv/bin/python -B roadmap/w3_unit.py
.venv/bin/python -B roadmap/w3_wedge.py
.venv/bin/python -B roadmap/w3deg2.py field 2
~~~

See [L-Z-C2.md](roadmap/L-Z-C2.md) for the optional Encabulator certificate check. To check the split identities, the obstruction to (S$_T$) and the corrected window calculation, run

~~~sh
.venv/bin/python -B roadmap/w3_split.py
.venv/bin/python -B roadmap/w3_cubic.py
.venv/bin/python -B roadmap/w3_obstruction.py
.venv/bin/python -B roadmap/w3torus.py split 2,0 1 3
~~~

Check the change of variables and the binomial identity in the [higher Chow criterion](roadmap/HORNER.md) separately.

~~~sh
.venv/bin/python -B roadmap/horner.py
~~~

Longer checks that are not in CI:
- `.venv/bin/python -B roadmap/w3tables.py` recomputes every W3 table (about 90 minutes).
- `.venv/bin/python -B roadmap/w3z.py window 11` takes about 50 seconds.
- `.venv/bin/python -B roadmap/w3ring.py 3 4 5 6 7 8 2,2 2,4 3,3 2,2,2 2,6` takes a few minutes.
- Fresh certificates need the `encabulator-linear` binary; see [ENCABULATOR.md](ENCABULATOR.md#run-now).

## 6. Where things are

| Path | What |
|---|---|
| `roadmap/` | The December 2026 plan and its rungs. Each write-up ends with its reproduction commands |
| `roadmap/specialization/` | Track S: strata, certificates, completeness checks |
| `roadmap/w2*.py`, `weight2*.py` | Rung W2 |
| `roadmap/w3*.py` | Rung W3. [w3_z_c2.py](roadmap/w3_z_c2.py) handles $\mathbb Z\times\mathbb Z/2$. `w3local.py` (local problem), `w3torus.py` (torus model with all of $J$), `w3ring.py` (edge and invariant models), `w3z.py` (the proof for $\mathbb Z$ and its search tools), `w3tables.py` (every table) |
| `roadmap/evidence/` | Stored evidence. `registry.json` lists certificates by digest; `w3-tables.json` holds the W3 tables |
| `campaign2/`–`campaign22/` | Earlier campaigns, kept as history. Campaign 22 is the pilot that the plan builds on |
| `claims.json`, `obstruction-registry.json`, `dependency-graph.md` | The audited claim graph, checked by `tests/audit_claims.py` |
| `lean/`, `proofs/` | Lean sources and written proofs from the campaigns |
| `final-report.md` | The main research document. §25 covers the plan's results |
| `paper/` | The status paper (PDF) |
| `tests/` | CI checks. `test_plan.py` covers the plan's scripts; `test_links.py` checks every relative link |

## 7. Lessons that cost time

- **Normalize square points.** A square point $\{a,a\}$ has $1_X=2e_a$. When you turn a function on $A^3$ back into edges, divide each coefficient by $\mathrm{mult}(X)\cdot\mathrm{mult}(Y)$. Missing this made $\tilde\Delta$ look outside the span of the relations ([`w3z.py`](roadmap/w3z.py) `fn_to_edges`).
- **Retain exterior terms.** Restricting available relations can leave a false gap. Dropping nonzero coordinates of a relation can hide a genuine obstruction. Keep every exterior term until it cancels, including terms on lines outside the input window.
- **Distinguish gap formulas.** For a full complex with $N$ symbols and $JS=0$ checked exactly, $N-\operatorname{rank}J-\operatorname{rank}S$ over a prime field bounds the rational gap from above. This argument does not apply to a difference of two modular ranks. Verify relative membership with exact witnesses or exact rational elimination.
- **Check the centre.** (L) fails for $\mathbb Z/3$, which cannot contain the distinguished involution. (S$_T$) fails even for $\mathbb Z\times\mathbb Z/2$. The unrestricted proof of (S) uses a different specialization of (41).
- **Separate proof from search.** Prove that the boundary restricts the leading coefficients and that the proposed families span every allowed combination. A single leading edge is sufficient only in some cases. See the [induction on edge span](roadmap/L-Z-C2.md) and [PLAN.md §4](roadmap/PLAN.md#4-what-encabulator-2-can-and-cannot-do-here).
- **Pin exact library versions.** python-flint 0.9.0 is required. The system Python may lack it, so run scripts with `.venv/bin/python`.

## 8. Sources

The literature is listed, with what was read and how, in [PLAN.md §1](roadmap/PLAN.md#1-what-i-checked-on-25-december-2026) and [§10](roadmap/PLAN.md#10-references). The essential ones:
- [KRS, arXiv 2606.23863](https://arxiv.org/abs/2606.23863): the reformulation and the relations (39)–(41).
- [Rudenko, arXiv 1511.00520](https://arxiv.org/abs/1511.00520): the degree filtration that the method imitates.
- [Knudson, arXiv math/9809173](https://arxiv.org/abs/math/9809173) and [Wendt, arXiv 1501.02613](https://arxiv.org/abs/1501.02613): Track C.

PDFs of papers are not stored in the repository, for copyright reasons. Fetch them from arXiv.
