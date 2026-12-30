# An explicit lift of the 1,440 ordered pentads

This archive solves the boundary test in BS-Structural-Replay. It was generated independently of the permutation completion in BS-Termination. The two CSVs are unmodified from the supplied data. Everything else in this archive belongs to this construction. The general field conjecture and arbitrary projective cycles are outside this certificate.

## Replay

Run Python 3.11 or later with assertions enabled in this directory.

```text
python -IB verify.py
python -IB repair.py
python -IB negative.py
python -IB generate.py fresh.dat.gz
python -IB verify.py fresh.dat.gz
python -IB emit.py --source raw --limit 2
python -IB emit.py --source repair --limit 2
```

These use only the standard library. The optional command `python -IB decode.py` also uses SymPy 1.14.0 to evaluate sample instructions in the exact rational function field. The recorded checks used Python 3.12. The full audit reads the literal archive without importing the generator. It expands 5,494,440 pentads, checking their 27,472,200 ordered deletions. The file format is described below. The uncompressed payload has SHA256

`8a7ef133b743015e9f149bff71892b372896546347859ddf802831fec5b80322`.

## The actual witness

An ordered pair of normalized pentads determines a generator in the free ordered endpoint space. The input $z$ is given by paired-endpoints.csv. In the rational function ring regular at $T=0,1$ let the bar replace $T$ by $1-T$, and put $\epsilon p=p/\bar p$. For a path pentad normalize the first three to $(\infty,0,1)$, with remaining entries $u,v$. Set

$$
 (a,c,b,d,g)=\epsilon(u,1-v,1-u,v,u-v),\quad K=acbd/g,\quad
 x=(a,c,acb/g,acd/g,bd/g,bd).
$$

The fifteen labels are $x_i x_j/K$ for $i<j$, and their sum in the free rational symbol space with $[w^{-1}]=-[w]$ is $\Gamma$. Write $N$ for the nine crossing labels between positions 1 through 3 and 4 through 6. The ordered endpoint evaluation is $e$. All formulas below keep the order.

The raw table specifies a chain $R$. For each pair of actual points use the homogeneous line from its first point to its second, with representatives $(x,1)$ for finite $x$ and $(1,0)$ for infinity. Use these same representatives throughout. Endpoint distinctness and the five tests of unequal cross ratios ensure all labels are admissible. For four points with cross ratio $r$ the symbol is
$$
 \Lambda(r)=[\epsilon(1-r)]-[\epsilon r]-[\epsilon(1-r)/\epsilon r].
$$
The alternating sum over the five deletions equals $\Gamma$ by direct expansion. Hence the literal cancellation of all ordered four-point paths in each part of the table proves $\Gamma R=0$ without a polynomial size bound or evaluation at sample values of $T$.

Define $\pi$ on each term by ordering its five positions by the increasing minimum of the six anharmonic values of the first endpoint after deleting that position. Multiply the coefficient by the sign of this permutation and retain the new order. The five scores are distinct on every input used. The four-point formula is alternating, so $\Gamma\pi=\Gamma$. The same ordering on endpoints commutes with $e$.

Use $L$ for the ordinary affine lift of $z$ in normalized coordinates. Its residual agrees with all 5,400 entries of paired-residual.csv. The additional chain $Q$ uses weight three on the transposition swapping the last two marks, with the input signs. Write $\lambda_r=\epsilon(1-T+rT)$. The nine rational dihedral parameters in verify.py give a signed Laurent factorization of the needed cross ratios. Replace every factor $r$ by $\lambda_r$ and the sign by itself. With normalized first coordinates $u_0,v_0$, take the resulting words for $v_0/u_0$ and $(1-v_0)/(1-u_0)$ as $s,t$ respectively. Set
$$
 u=s(1-t)/(s-t),\qquad v=(1-t)/(s-t).
$$
Then $v=\bar u$, the endpoints swap, and $K=-1$. The six entries are $(s,t^{-1},-s,-t^{-1},-t/s,t/s)$. The verifier checks the 10,800 occurrences in the signed Laurent group and their total is zero. This proves $\Gamma Q=0$.

The answer before the separate crossing repair is
$$
 B=L+\pi R-\pi L-\pi Q.
$$
The raw table was constructed to have the same signed canonical endpoint as $z+eQ$. The verifier computes $eB-z$ in the basis of **ordered normalized pairs** and obtains zero. Also $\Gamma B=0$ by the preceding identities. Every step uses rational functions with matching actual endpoints. In particular $B-L$ gives a correction to the original affine residual. It may be written as differences of lifts with the same ordered endpoints by subtracting an affine reference at each endpoint. Each such pair splits into two single-coordinate differences through the intermediate pair. No claim is made that any of these extra terms lies in the 108,000 restricted frames.

## Separate nine and six

Let $J$ average over the ten cuts used by emit.py. Then $\Gamma J=\Gamma$ and $NJ=3\Gamma/5$. The signed label vector $D=5NL-3\Gamma L$ has zero endpoint and zero multiplicative total. The latter follows since the product of all edges in either regular graph is one. The verifier checks both identities.

To keep degrees small, assign every nonzero rational $r$ its signed prime product with each prime $p$ replaced by $\lambda_p$. Call this multiplicative lift $\sigma(r)$. Factor a label $w$ into $\lambda_c$ factors and a sign, using the zero and pole pairs in verify.py. Pass from $\sigma(e w)$ to $w$ by multiplying, with signs of the exponents, by $h_c=\lambda_c/\sigma(c)$. Each $h_c$ has endpoint one. A negative step is the negative of a forward difference with reversed endpoints. Each reference $\sigma(e w)$ cancels by endpoint. Against each forward difference $[ha]-[a]$, subtract $[hb]-[b]$ with the common $b=\lambda_3$. Those terms cancel by the zero exponents of every $\lambda_c$. The program checks both sums literally. The largest degrees among the compared labels and the common-reference labels are 15 and 14 respectively. This bound does not include the auxiliary sextuple itself.

For each resulting block choose $s=\lambda_2$ or $\lambda_3$ as checked by repair.py. Put
$$
 k=s\frac{1+h-1/a-1/b+(1-hab)s}{(1+1/h-a-b)s+1-1/(hab)},\qquad
 X=(h,1,ak,bk,s,k/(habs)).
$$
The numerator and denominator are exchanged up to units by the involution, so $k\bar k=1$. Substitution gives $\prod X=k^3$ and $\sum X=k\sum X^{-1}$. The cut checks use the 495 possible residual values of $a$. Form the signed combination of one-based orders
$$
 -\tfrac12(X_{135246}-X_{235146}-X_{145236}+X_{245136}).
$$
Its full sum is zero. It has ordered endpoint zero since $h$ has endpoint 1. Its crossing sum is $[ha]-[a]-[hb]+[b]$. Let $P$ sum these with the indicated weights. There are 12,318 blocks. Thus $NP=D$ and the split answer is
$$
 B_{\rm split}=L+J(\pi R-\pi L-\pi Q)-P/5.
$$
It satisfies $eB_{\rm split}=z$ and $\Gamma B_{\rm split}=NB_{\rm split}=0$. In particular the other six symbols sum to zero. This uses the four-cut identity supplied in BS-Structural-Handoff and a prime factorization to avoid a long running product.

## Formats

The gzip file begins with one JSON line giving the version, coefficient denominator 240, and first-coordinate point dictionary. Each block has a JSON line giving its part, a five-point second tuple, and a row count. The following bytes consist of exactly that many big-endian records, one signed four-byte numerator and five unsigned one-byte first-coordinate dictionary indices. Points are rational strings, with null for infinity.

`emit.instructions(split=True)` streams the answer as records of type, coefficient, data, pentad order and sextuple order. The default without split emits $B$. The command line prints five lines by default. `--limit 0` streams the entire selected answer. Orders use zero-based images. For line data interpolate the two five-tuples homogeneously. For swap data decode the two signed words with the nine generators in the insertion order of DIO in verify.py. Apply the pentad order, normalize, form $x,K$ and apply the sextuple order. For repair data use the displayed formula with $h,a,b$ given as a sign bit and an exponent list, and $s$ given by its rational parameter. These are exact instructions, so large polynomial expansions are unnecessary. See decode.py for a literal decoder.

The full verifier checks the smaller raw identity and the final endpoints. The separate repair verifier checks the correction using the cut formula. The two scripts do not pass 55 million expanded rational functions through a Lean kernel. Algebraic identities justify the compressed computation.
