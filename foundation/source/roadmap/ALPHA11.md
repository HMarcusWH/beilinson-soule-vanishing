# Optimal tests for the marked correction

**Research proof, 29 December 2026.** In the [five-pencil example](MIXED-LIFTS.md) remove the vertical column at the full mask and retain all other allowed changes. The resulting obstruction has minimum coordinate support six over the rationals. A general version of this bound is exact for every odd size. The matrix calculation uses [Encabulator 2.0.0-alpha.11](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/v2.0.0-alpha.11). Reproduction commands appear in §4. None of the obstructions survives restoring the full-mask column.

## 1. Statement

Use a set of $2d+1$ indices, $d>0$, and write $s^i$ for toggling $i$. Use even masks $s$ and odd masks $t$. Absorb the alternating signs into the mark coordinates as in [the marked model](../lean/BeilinsonSoule/Marked.lean). A chain has two coefficients $(p_{ti},q_{ti})$ per mark. The observed rows are

$$
P_{ti}=q_{ti},\qquad R_{sij}=p_{s^i,i}-p_{s^j,j}.
$$

Repeated private rows and individual changes of orientation are immaterial. We can omit rows with the associated even mask empty. Put $e_t=[|t|=1]$ and $b_s=[s=\varnothing]$. The initial coefficients are $(0,e_t-b_{t^i})$. A change contributes $(c_{ti},-c_{ti})$ for $t^i\ne\varnothing$. A vertical move contributes $(v_t,0)$ at every $i$, with $v_t=0$ at the singleton and full masks.

**Theorem.** A family of observations detecting every allowed correction has at least $3d$ members. There is a separating linear functional with exactly $3d$ observations. These statements concern the signed incidence model. Application at $d=2$ uses the geometric separation checked in [the original computation](mixed_lifts.py). Higher sizes use no geometric existence assumption.

## 2. Proof by disjoint cuts

Assign an integer height to the odd vertex and a second height to the incidence with an even vertex,

$$
H(t)=3\lfloor |t|/2\rfloor,\qquad
I(s,i)=\max(0,3|s|/2-1-[i\in s]).
$$

The heights on the two ends of each private comparison differ by at most one, as do the inner heights in any regular comparison. For $0\le a<3d$ let $h_a(x)=[x\le a]$. Make the following allowed correction,

$$
v_t=h_a(H(t))-e_t,\qquad
c_{ti}=h_a(I(t^i,i))-b_{t^i}-v_t.
$$

Both endpoints have zero vertical coefficient. The change is zero when $t^i$ is empty. The resulting observations are

$$
P_{ti}=h_a(H(t))-h_a(I(t^i,i)),\qquad
R_{sij}=h_a(I(s,i))-h_a(I(s,j)).
$$

Each observation is nonzero for at most one value of $a$. To detect the $3d$ corrected chains one needs at least $3d$ observations, even if a different nonlinear test of their joint vanishing is allowed.

For the converse, start at a singleton and add two elements at a time. At each step with intermediate even mask $s$ and endpoints $s^i,s^j$ use

$$
 R_{sij}+P_{s^i,i}-P_{s^j,j}
   = e_{s^i}+v_{s^i}-e_{s^j}-v_{s^j}.
$$

The sum telescopes to $1$, for every correction. This proves sharpness and exhibits the signs. The Lean file [Cuts.lean](../lean/BeilinsonSoule/Cuts.lean) proves the lower bound and constructs a detecting family of the asserted size. The displayed telescoping identity is its lemma `compare_cut`. The specific six-term linear functional is also checked in `Marked.test_correction`.

## 3. Independent finite verification

The release's W66 joint tensor rule requires a bounded simultaneous system. The script [alpha11_panels.py](alpha11_panels.py) reconstructs the exact signed matrix. Its 450 rows include 300 private ones, four for each change. These fix all 75 coefficients, of which 20 are nonzero. After substitution the 150 remaining rows give 50 distinct augmented rows up to sign. Ten force the three-bit vertical coefficients to equal one. Thirty compare pairs of those coefficients. Each such row is recorded as a difference of two forced rows. The last ten compare each with the top coefficient or with zero when it is omitted. Each original row retains its index, orientation and expression in the reduced system.

Present the 20 equations with a single degree-one left factor and degree-one right factors indexed by the permitted vertical coefficients. Display the comparisons in reversed order, with the opposite coefficient signs. The Koszul sign then recovers exactly the desired matrix. This is a presentation of ordinary linear equations. It does not import a motivic tensor comparison theorem. The solver produces either eleven ones or a two-row separator. Expanding yields a solution with 31 nonzero coefficients among 86, or a six-term separator for the 85 remaining columns. Both are tested on the unreduced matrix. Changing a tensor order invalidates the signed request. The generated decisions check the reduced equations in Lean with a common positive integer denominator. [Panels.lean](../lean/BeilinsonSoule/Panels.lean) repeats those decisions in the project toolchain.

W68 transfers a signed feasibility witness to a support test. [alpha11_support.py](alpha11_support.py) rechecks the full sparse program, 86 equations on 900 nonnegative variables including normalization. The single dense portable export exceeds the release's proof limits. Identifying coincident signed columns of the augmented matrix leaves 225 classes. A coefficient on a class lifts to a single representative and projection cannot increase support. The portable replays use consecutive blocks of 30, 30 and 25 constraints with the identical signed vector, basis and normalization. Their individual receipts leave smaller supports pending.

For the lower bound the six disjoint sets in §2 contain respectively 80, 60, 120, 80, 20 and 20 rows. The 70 unused rows vanish on all six corrected chains. The script reconstructs the six signed sums $u_0,\ldots,u_5$ and verifies the identities of row vectors
$$
 u_0=\text{target},\quad
 u_0-u_1,\ u_1-u_2,\ u_1-u_4,\ u_3-u_4,\ u_4-u_5
 \ \in\ \operatorname{span}(\text{allowed columns}).
$$
It records the combination for each difference. Thus a normalized separator projects to six ones without any increase in support. On this projected instance the full linked rule excludes every proper subset meeting $u_0$, with counts $1,5,10,10,5$. Corrupting a label, the count at size three, or the primal point fails replay. The higher-level projection is checked by explicit identities in Python and by the argument of §2. The linked rule's minimum receipt is for six coordinates.

## 4. Replay

Use the repository's [Python pins](../.github/workflows/research.yml). Check out [the release](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/33286cb36dc2f90e27dacb76e0f907ab80747d94) at commit `33286cb36dc2f90e27dacb76e0f907ab80747d94` in the sibling directory `RE2-alpha11`, preserving LF line endings. Install its Lean 4.37.1 binary and put the absolute path to the real compiler in `LEAN437`. Build the native workspace with the lock file. The Windows GNU replay used Rust 1.100.1 with `RUSTFLAGS=-C link-self-contained=yes`. Each output directory must be new.

~~~sh
cargo build --locked --release --manifest-path ../RE2-alpha11/companions/mcp/native/Cargo.toml --target-dir ../re2-target
python -X utf8 -IB roadmap/alpha11_panels.py
python -X utf8 -IB roadmap/alpha11_panels.py --engine ../RE2-alpha11 --out ../alpha11-pencils --solver ../re2-target/release/encabulator-solver --lean "$LEAN437"
python -X utf8 -IB roadmap/alpha11_support.py --engine ../RE2-alpha11 --bundle ../alpha11-pencils --out ../alpha11-support
cd lean
lake build BeilinsonSoule
python -X utf8 -IB verify_incidence.py ../../check
~~~

Append `.exe` to the solver path on Windows. The last two commands use the project's Lean 4.35.0. The panels script checks the exact generated source hashes before comparing the renamed declarations to the committed file. The [independent export](../lean/verify_incidence.py) now checks all named project theorems. The passage from elliptic fibers to the finite matrix still uses written proofs and a separate calculation.
