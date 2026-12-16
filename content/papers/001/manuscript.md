# Scalar switching of the Gold cube

**hackingmath.ai · Paper 001 · Open research manuscript v0.19 · 16 December 2026**

**Human project initiator and editor:** Jeffrey Hoffmann · ChatGPT-assisted research and proof drafting. See the shared methodology for contribution details.

**License:** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), to the extent rights are held in the original material. Third-party material is excluded.

**Verification and review status:** The unrestricted APN classification in Theorem 1 is machine-verified in Lean 4, as of 16 December 2026. Dimension, counting and other corollaries remain outside this formal certificate. This AI-assisted manuscript has not been submitted to a journal or independently peer reviewed. Historical priority remains unresolved. This revision updates the historical attribution and literature comparison, not the mathematical claims.


## Abstract
For $E=\mathbb F_{2^n}$, $n\ge7$, and $k\in E^*$, we prove that $x^3+kh(x)$, for arbitrary Boolean $h$, is APN exactly when $h$ is an affine function plus $\operatorname{Tr}(cx^3)+\epsilon\operatorname{Tr}(k^{-3}x^9)$, with $\operatorname{Tr}(ck)=0$ and binary $\epsilon$. The proof uses the established switching criterion, a Laurent polynomial identity, cyclic binary carries and an alternating-form obstruction to higher degrees. The unrestricted equivalence is now machine-verified in Lean 4. We also present the dimension and counting consequences of the manuscript's argument; these have not been formally certified. Independent finite certificates cover dimensions 7–12. Historical originality and independent expert review remain open.

**Theorem 1 (machine-verified APN classification).** Let $E=\mathbb F_{2^n}$ with $n\geq7$ and $k\ne0$. For any Boolean function $h:E\to\mathbb F_2$, the map $x\mapsto x^3+kh(x)$ is APN if and only if

$$h(x)=\ell(x)+\operatorname{Tr}(cx^3)+\epsilon\operatorname{Tr}(k^{-3}x^9),\qquad \operatorname{Tr}(ck)=0,$$

where $\ell:E\to\mathbb F_2$ is affine, $c\in E$ and $\epsilon\in\mathbb F_2$. No initial degree restriction is imposed on $h$.

**Dimension consequences (not machine-verified).** The manuscript's dimension argument gives $\dim_{\mathbb F_2}H_k=2n+1$ and $\dim U_k=\binom n2-n$. The formal certificate for Theorem 1 does not include these dimension statements or the counting, optimal-test and equivalence-class consequences in Section 6. They remain subject to independent review.

## 1. Definitions and reduction

All arithmetic on E and all Boolean values in this proof have characteristic two. Let $q=2^n$, $M=q-1$, and $\operatorname{Tr}:E\to\mathbb F_2$ be the absolute trace. For a Boolean function h define $\Delta_a h(x)=h(x+a)+h(x)$. Set $B(a,b)=ab(a+b)$, the polar of the cube. An APN map has every nonzero directional derivative at most two-to-one. Since every derivative is invariant under translation by its direction, the APN property is equivalent to its second difference never vanishing for linearly independent binary directions a,b at any x.

For $F_h(x)=x^3+kh(x)$, the second difference is $B(a,b)+k\Delta_a\Delta_b h(x)$. For independent a,b, $B(a,b)$ is nonzero. This is the specialization of the rank-one switching criterion of Edel and Pott [2, Theorem 9], attributed there to Dillon. Thus

$$
\begin{aligned} F_h\text{ is APN}&\iff h\in H_k,\\ H_k&=\{h:\Delta_a\Delta_b h(x)=0\text{ for all }x,a,b\\&\qquad\text{with }B(a,b)=k\}.\end{aligned}\qquad (1)$$

The condition $B(a,b)=k$ already ensures independence. $H_k$ is a linear space, stable under translations and finite differences. For quadratic or lower h, its polar is independent of x.

Let $U_k$ be the subspace of the exterior square of E as a binary space spanned by all $a\wedge b$ with $B(a,b)=k$. The dimension of admissible quadratic polars is $\binom n2-\dim U_k$.

## 2. Trace representation of quadratic functions

Modulo affine functions, every Boolean function of degree at most two can be represented as

$$h(x)=\operatorname{Tr}\left(\sum_{i=1}^{\lfloor n/2\rfloor}c_i x^{2^i+1}\right).\qquad (2)$$

For $i<n/2$ the coefficients $c_i$ are independently and uniquely specified in E. For even n and $i=n/2$, the coefficient is specified modulo $\mathbb F_{2^{n/2}}$; the term vanishes exactly when $c_i$ belongs to that subfield. Indeed, expanding the trace yields distinct binary cyclic exponent orbits of $2^i+1$, of length n for $i<n/2$ and n/2 at the even midpoint. In the latter case $x^{2^{n/2}+1}$ lies in the subfield, so the trace term depends precisely on the relative trace $c_i+c_i^{2^{n/2}}$. Uniqueness of the reduced univariate field polynomial establishes independence of the nonmidpoint terms and of the midpoint term modulo its kernel; their total dimension is $\binom n2$, the dimension of quadratic polars. This proves (2). Affine terms can be freely added and never affect (1).

Fix $k\ne 0$. Write $b=at$ for $a\ne 0$, and $z=k/a^3$. Then $B(a,b)=k$ iff $t^2+t=z$. Such a t exists iff $\operatorname{Tr}(z)=0$, since the image of the binary-linear map $t\mapsto t^2+t$ is the trace-zero hyperplane (kernel {0,1}). For these t, $t^{2^i}+t=\sum_{j=0}^{i-1}z^{2^j}$. Substitution into the polar of (2) gives the following Boolean function, defined for every $a\ne 0$, even when no such t exists:

$$
\begin{aligned}D(a)&=\operatorname{Tr}\left(\sum_i c_i\sum_{j=0}^{i-1} k^{2^j}a^{2^i+1-3\cdot2^j}\right),\\T(a)&=\operatorname{Tr}(ka^{-3}).\end{aligned}\qquad (3)$$

Therefore the quadratic condition in (1) is equivalent to

$$(1+T(a))D(a)=0\quad\text{for all }a\ne0.\qquad (4)$$

Expand the traces into field polynomials, and reduce all exponents modulo M. Equation (4) says that **every coefficient** of this reduced Laurent polynomial is zero: a polynomial of degree at most M-1 vanishing on M distinct nonzero field elements must be identically zero. We use a few coefficients of this identity to classify the entire space, rather than enumerate the field.

## 3. Isolate all trace gaps $i\ge4$

For clarity, exponents of powers of two in this section are positions on the cyclic set $\mathbb Z/n\mathbb Z$, and powers of two themselves are considered modulo M. Any sum of at most five such powers is reduced to its cyclic binary representation by replacing two occurrences at position p by one at p+1, wrapping around n if necessary. Each replacement decreases the number of summands. Because $n\ge 7$, no resulting list of distinct positions of size at most five is the all-ones representation of zero. A nonempty reduced list is consequently unique. This justifies comparison of these cyclic bit sets in the following argument.

Fix a gap s with $4\le s\le\lfloor n/2\rfloor$. Consider the coefficient at exponent

$$e_s=-5\cdot2^s-2\pmod M.\qquad (5)$$

In the expansion of D, a term indexed by (i,j,l), with $1\le i\le\lfloor n/2\rfloor$, $0\le j<i$, $0\le l<n$, has exponent and coefficient

$$
\begin{aligned} E_{ijl}&=(2^i+1-3\cdot2^j)2^l,\\ C_{ijl}&=c_i^{2^l}k^{2^{j+l}}.\end{aligned}\qquad (6)$$

Multiplying it by a term of T indexed by t subtracts $3\cdot2^t$ from its exponent and multiplies its coefficient by $k^{2^t}$.

We claim that the only term of TD at exponent $e_s$ is (i,j,l,t)=(s,0,0,s+1), except that at the even midpoint $n=2s$ there is also (s,1,s,0). There is no term from D at that exponent. Here is a complete cyclic-carry argument, including the midpoint exception.

A contribution from TD at (5) requires

$$\begin{aligned}3\cdot2^{j+l}+3\cdot2^t &\equiv 2^{i+l}+2^l+2^1+2^s+2^{s+2}\\ &\pmod M.\end{aligned}\qquad (7)$$

The left side is the sum of two cyclic adjacent bit pairs. If their starts are equal, it reduces to one adjacent bit pair; if their starts differ by one, it reduces to two bits separated by three cyclic positions; otherwise it consists of four distinct bits partitionable into adjacent pairs. In particular its weight is either two or four. A contribution from D satisfies the same equation but omits the second pair on the left, and hence requires weight two.

Let S={1,s,s+2}. The cyclic gaps between successive positions of S are at least two; its unique gap of size two is from s to s+2. Let L={l,l+i} be the two distinct unknown positions on the right of (7).

* If L is disjoint from S, the right side has weight five. If both members of L lie in S, carrying at those two positions leaves three distinct bits: neither successor lies in S, and the successors are distinct. Both possibilities are impossible.
* Thus L={p,w} with p in S, w outside S. If $w=p$+1, two carries replace p and w by p+2. This gives weight three unless p+2 lies in S, which is possible only for $p=s$. In that case a further carry leaves the two bits {1,s+3}. The endpoints of L are then {s,s+1}, so the restriction on i implies $l=s$,$i=1$,$j=0$. Two adjacent pairs, one starting at s, can give weight two only if the other starts at s, s-1 or s+1. The resulting bit sets are {s+1,s+2}, {s-1,s+2}, {s,s+3}, respectively. None equals {1,s+3}. A lone pair starting at s cannot equal it either. This case is impossible.
* If $w\ne p$+1, exactly one carry leaves four distinct bits (S\{p}) union {p+1,w}. The two remaining original members of S are nonadjacent. For the four bits to split into adjacent pairs, p+1 must neighbor one of those remaining members. The unique size-two gap of S forces $p=s$, with p+1 paired to s+2. The other new bit w must be adjacent to 1, so $w=0$ or 2.
* When $w=2$, the unknown endpoints are {2,s}. The restriction $i\le\lfloor n/2\rfloor$ forces $l=2$ and $i=s$-2. But the two starts on the left of (7) must be 1 and s+1, neither in the allowed interval $l\le j$+$l<l$+i, namely 2,...,s-1. This is impossible. When $w=0$, the endpoints are {0,s}. The required starts are 0 and s+1. If $l=0$,$i=s$ then $j=0$ and $t=s$+1. The reverse orientation is permitted only when $n=2s$; in that case $l=s$,$i=s$ and $j=1$,$t=0$. These are exactly the claimed terms.

In the four-bit case a direct term from D cannot occur. The only possible two-bit case was already excluded. This proves the claim for all $n\ge 7$ (there is no s to consider at $n=7$). The inequalities used at the midpoint are valid also for $n=8$,$s=4$: the gaps other than s to s+2 are at least three and s+$3\le n$-1.

The coefficient in (4) at (5) is therefore

$$
\begin{cases}k^{1+2^{s+1}}c_s,&2s<n,\\ k^{1+2^{s+1}}(c_s+c_s^{2^s}),&2s=n.\end{cases}\qquad (8)$$

Since $k\ne 0$, all terms with gap $s\ge 4$ vanish as Boolean functions, including the even midpoint by the subfield criterion of Section 2. This is an all-dimension combinatorial argument, not an extrapolation from numerical ranks.

## 4. Isolate the remaining gaps 1, 2 and 3

With all gaps $\ge4$ removed, the trace identities $\operatorname{Tr}(v^2)=\operatorname{Tr}(v)$ and $\operatorname{Tr}(Aa^2)=\operatorname{Tr}(A^{q/2}a)$ put (3) in the form

$$
\begin{aligned}D(a)&=H+\operatorname{Tr}(Aa+B_1a^{-1}+Ca^3+E_1a^{-3}),\\H&=\operatorname{Tr}(c_1k),\\ A&=(c_2k)^{q/2},\quad B_1=c_2k^2,\\C&=(c_3k)^{q/2}+c_3k^2,\quad E_1=c_3k^4.\end{aligned}\qquad (9)$$

We use two more isolated coefficients in (4).

**Coefficient at exponent -46.** The binary representation of 46 has positions {1,2,3,5}. The direct terms in (9) cannot have this negative exponent: a positive single bit or adjacent pair has a negative residue of weight n-1 or n-2, and the negative single bit and adjacent pair have weight one or two. H and H T also cannot contribute. Products from the $B_{1}$ term have negative-exponent weight at most three, and products from $E_{1}$ have negative-exponent weight two or four, with any weight-four result split into two adjacent pairs. The set {1,2,3,5} cannot split that way (bit 5 is isolated).

For a product from A the required equality is $3\cdot2^t\equiv46+2^l\pmod M$. A carry can occur only at $l=1$,2,3,5; the corresponding ordinary integers are 48,50,54,78. Only $48=3\cdot2^4$ is an adjacent bit pair. For a product from C the equality is $3\cdot2^t\equiv46+3\cdot2^l\pmod M$. A collision requires l in {0,1,2,3,4,5}; the sums are 49,52,58,70,94,142. None is a cyclic adjacent bit pair, including 142 mod 127 =15 at $n=7$. Without a collision the weights are five or six respectively. Hence the only contribution is $A^2k^{16}=c_2k^{17}$, which vanishes. Since $k\ne 0$, $c_{2}=0$.

**Coefficient at exponent -21.** Now $A=B_{1}=0$. The target has negative-exponent positions {0,2,4} (weight three), excluding the direct and H terms and $E_{1}$ products as above. A C product requires $3\cdot2^t\equiv21+3\cdot2^l\pmod M$. A collision requires l in {0,1,2,3,4,n-1}; the ordinary sums for $l=0$,...,4 are 24,27,33,45,69. Only $24=3\cdot2^3$ is an adjacent pair (33 has two nonadjacent bits). For $l=n-1$, the cyclic carry at bit 0 leaves four distinct bits at 1,2,4,n-1. Without a collision the weight is five. Consequently the only term is $Ck^8$, which vanishes, and $C=0$.

Squaring the equality $(c_3 k)^{q/2}=c_3 k^2$ yields $c_3 k=c_3^2 k^4$, so $c_{3}=0$ or $k^{-3}$. For $c_3=\epsilon k^{-3}$, equation (9) becomes $D=H+\epsilon T$. Equation (4) reduces to H(1+T)=0. The function T is not identically one on $E^*$: its reduced polynomial has zero constant coefficient (none of $-3\cdot2^t$ is zero mod M), whereas the constant function one has constant coefficient one. Hence $H=0$. Conversely these conditions on $c_{1}$,$c_{2}$,$c_{3}$ give $D=\epsilon T$ and satisfy (4) identically.

We have proved the full quadratic classification:

$$
\begin{aligned}h\in H_k,\ \deg h\le2\quad&\iff\\ h(x)&=\ell(x)+\operatorname{Tr}(cx^3)+\epsilon\operatorname{Tr}(k^{-3}x^9),\\ &\quad \operatorname{Tr}(ck)=0.\end{aligned}\qquad (10)$$

The coefficients for gaps one and three are independent modulo affine functions for $n\ge 7$, by Section 2. The affine space has dimension n+1, the c-space dimension n-1, and $\epsilon$ contributes one. Thus the quadratic part of $H_k$ has dimension $2n+1$, the admissible polar space has dimension n, and

$$\dim U_k=\binom n2-n.\qquad (11)$$

This proves the claimed quadratic rank formula for every $n\ge 7$ and $k\ne 0$.

## 5. Exclude arbitrary higher-degree offsets

Let $H_k$ be the translation-stable vector space of Boolean offsets with all second derivatives in singular directions $B(a,b)=k$ vanishing at every basepoint. Suppose the quadratic classification has been proved for $n\ge 7$. Its quadratic polar space is the binary space of forms

$$
\begin{gathered}\operatorname{Tr}(cB(a,b))+\epsilon\operatorname{Tr}(k^{-3}(a^8b+ab^8)),\\\operatorname{Tr}(ck)=0,\quad \epsilon\in\mathbb F_2.\end{gathered}
$$

Extend scalars to an algebraic closure L, and use the covectors $e_i(x)=x^{2^i}$, i modulo n, which are linearly independent over L: a nonzero L-linear combination of $x^{2^i}$ of degree at most $2^{n-1}$ cannot vanish at all $2^n$ points of E. They therefore form a basis of the extended dual space. The extended polar space is

$$
\begin{aligned}H={}&\left\{\sum_i C_i e_i\wedge e_{i+1}:\sum_i k^{2^i}C_i=0\right\}\\&+L\left(\sum_i(k^{-3})^{2^i}e_i\wedge e_{i+3}\right).\end{aligned}
$$

The gap-one and gap-three edge sets are disjoint, and the gap-three edges are distinct for $n\ge 7$. Every coefficient in the indicated gap-three generator is nonzero.

If h in $H_k$ has algebraic degree exactly three, its third finite difference is a nonzero alternating trilinear form S. Each contraction of S with an input vector is the polar of the corresponding first derivative of h. Since $H_k$ is stable under differences, all contractions lie in its quadratic polar space. After extending scalars, this holds for every L-linear direction. In particular, let $f_j$ be the basis dual to $e_j$. The contraction i_($f_j$) S contains no wedge involving $e_j$, by alternation. But the only possible source of the coefficient on $e_j$ wedge e_(j+3) in H is the gap-three generator, where that coefficient is nonzero. Thus the gap-three coefficient of i_($f_j$) S is zero. Every such contraction is therefore supported exclusively on the adjacent edges of the cyclic n-gon.

Write S in the wedge basis of alternating three-forms. If any triple {i,j,l} has nonzero coefficient, contracting with $f_i$, $f_j$ and $f_l$ shows that each of its three pairs must be an adjacent edge of the n-gon. That would be a triangle in a cycle of length $n\ge 7$, impossible. Thus $S=0$, a contradiction.

If h has algebraic degree $d>3$, take d-3 coordinate derivatives along distinct variables of a maximal-degree monomial. The result has degree exactly three: the chosen monomial survives with its remaining three variables, and no other monomial can yield that same coefficient. Difference stability keeps the result in $H_k$, contradicting the previous paragraph. Hence every member of $H_k$ has degree at most two, as claimed.


This completes the manuscript proof of Theorem 1. The alternative formal proof described in Section 8 establishes the same classification; the exposition and consequences remain open to public criticism.

## 6. Corollaries and boundaries

The direct switching space has $2^{2n+1}$ elements. For distinct nonzero directions k, the nonzero modifications are disjoint (a nonzero difference has exactly one nonzero vector in its binary output line). The number of labelled APN functions reachable by zero or one scalar switch is therefore $1+(2^n-1)(2^{2n+1}-1)$. This is not a count of EA/CCZ classes.

The map $z\mapsto z+k\operatorname{Tr}(cz)$ is an involution when $\operatorname{Tr}(ck)=0$, and fixes k. Thus every direct switch is EA-equivalent to either $x^3$ or the known representative $x^3+k\operatorname{Tr}(k^{-3}x^9)$ [9, equation (6) and Corollary 4]. Here EA means input/output affine bijections and an affine output addition; CCZ means affine equivalence of graphs. Input scaling by s and output scaling by $s^{-3}$ replace k by $k/s^3$; Frobenius conjugation replaces k by $k^2$. Consequently there are at most two EA classes in odd dimension and three in even dimension, including the centre. We state upper bounds only here; separation of the known EA/CCZ classes is unnecessary for Theorem 1 and is not claimed as a novel contribution of this manuscript. In particular the claim is not about iterated switching: Edel and Pott report 17 CCZ classes in the $n=8$ EA-switching closure [2, §3].

Let S be the singular-plane wedge span. A basis of S gives R=$\binom n2-n$ directional tests of the form $\Delta_a\Delta_b h=0$ at every basepoint. Their solution space is translation-stable and has the same quadratic polars; the proof of §5 works verbatim for that solution space, since it uses only its quadratic polar space and difference stability. Thus these R tests suffice. Fewer have a strictly larger quadratic polar annihilator and admit an invalid quadratic witness. This is optimal only in the specified full-direction test model, not in a truth-table query model.

## 7. Finite theorem independent of the Laurent argument

**Theorem 2 (finite certification).** The classification of Theorem 1 holds for every nonzero switching direction in dimensions 7 through 12, without relying on the general coefficient-isolation argument.

The finite verifier `reproduce/verify_release.py` enumerates singular planes using the equation $t^2+t=k/a^3$ and explicitly verifies the independent polar space generated by projected cube components and the switched trace. All of these polars vanish on the singular planes. Their computed dimension is n. The computed wedge rank is exactly $\binom n2-n$. Hence the computed polar annihilator equals the displayed n-dimensional space. To exclude all higher degrees independently of §5's cycle argument, the verifier computes the rank of the rows obtained by wedging every basis singular wedge with every coordinate vector. This rank is $\binom n3$: its annihilator, the cubic prolongation, is zero. A degree-three member would define a nonzero alternating trilinear form in that annihilator. The difference reduction in §5 then excludes every higher degree. All affine functions are free, so the finite switch dimension is exactly $2n+1$.

| n | Projection types checked | Singular wedge rank | Cubic prolongation dimension | Switch dimension |
|---:|---:|---:|---:|---:|
| 7 | 1 | 14 | 0 | 15 |
| 8 | 3 | 20 | 0 | 17 |
| 9 | 1 | 27 | 0 | 19 |
| 10 | 3 | 35 | 0 | 21 |
| 11 | 1 | 44 | 0 | 23 |
| 12 | 3 | 54 | 0 | 25 |

Transport by input scaling and output scaling covers all directions: replacing k by $s^3$ k gives the same switching problem under $x\mapsto sx$ and the corresponding multiplication of the output by $s^3$. There is one cube coset for odd n and three for even n. The verifier checks that the representatives exhaust the cosets and that all defining field polynomials are irreducible. The exact output is in `reproduce/verifier_results.txt`. These certificates do not establish the result outside the tested dimensions.

## 8. Validation status and review targets

### Machine-verified classification

The Lean 4 endpoint `HackingMath.CoefficientBridge.paper001_apn_classification` proves Theorem 1 for every finite field of characteristic two of cardinality $2^n$, with $n\ge7$, nonzero $k$, and arbitrary bit-valued $h$. The predicate `apnCollision` says that for every nonzero direction $a$, equality of derivatives at $x$ and $y$ forces $y=x$ or $y=x+a$. In characteristic two these two inputs always share their derivative, so the predicate expresses the usual APN bound. The classification uses a binary constant $d$ and a binary-valued additive map $l$ in place of the single affine map $\ell$.

- [Immutable Lean source, commit 12caf37b6bebbff2cf136b97385e7933ecfecbac](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/blob/12caf37b6bebbff2cf136b97385e7933ecfecbac/formal/Paper001CoefficientBridge.lean).
- [Successful pull-request verification, run 49899434102](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/actions/runs/49899434102); [successful push verification, run 49899420222](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/actions/runs/49899420222).
- Lean and Mathlib v4.36.0; 31 draft and 118 bridge declarations audited. The endpoint depends only on `propext`, `Classical.choice`, and `Quot.sound`. No admitted proof was accepted. The resolved Lake dependency manifest is recorded by CI, not committed as a transitive lockfile.
- [Reproduction instructions and verification scope](https://hackingmath.ai/papers/001/verification/).

### Correspondence of proof routes

The formal development proves the APN-to-kernel equivalence directly from derivative collisions (`scalar_cube_apn_iff_kernel`). It constructs the quadratic trace representation (`quadratic_polar_reconstruction`), proves high-gap and low-gap elimination and assembles the quadratic classification (`hypothesis_Q`). The higher-degree exclusion follows the cyclic edge obstruction of Section 5, using uniqueness of three-index Frobenius polynomial coefficients instead of an explicit scalar extension. Induction on the number of nonperiods replaces the maximal-degree monomial argument: a finite difference along a nonperiod inherits all previous periods and acquires that direction as an additional period. The theorem `cubic_trace_rigidity` forces the third difference to vanish; `paper001_classification` then establishes the unrestricted kernel equivalence. Composing with the APN bridge gives the final endpoint.

### Separate computational evidence and boundaries

The universal coefficient-isolation lemma was rechecked in the hand proof and in 26 unbounded integer counterexample queries (all UNSAT, with four SAT positive controls). The direct modular exponent audit checks 1,161 targets in 62 dimensions. These two audits are supplied as `reproduce/audit_cyclic_smt.py` and `reproduce/audit_exponents.py`, together with solver inputs and logs. The SMT encodings check specified arithmetic statements, not the Lean proof; the two forms of evidence are distinct. The finite certificates above have a separate exact linear-algebra justification. All computations and formalization were conducted within the same AI-assisted research process; no external endorsement is claimed. The dimension formula, wedge rank, labelled counts, minimum full-direction tests and EA/CCZ consequences are not covered by the formal certificate. The subsequent dimension experiment was not accepted by CI and is excluded from the verified source. Paper 002 is not formally certified by this work. We welcome corrections to the cyclic case split, field coefficient comparison, degree reduction, or attribution. No conclusion about arbitrary APN centres, higher output rank, ABC or RH follows.

## References and priority notes

[1] L. Budaghyan, C. Carlet, G. Leander, Constructing new APN functions from known ones, Finite Fields Appl. 15 (2009), 150–159. DOI 10.1016/j.ffa.2008.10.001. Corollary 1 and §2.1 give the switched cube and the quadratic search through dimension 15; the supplied 2007 preprint has the same subject.

[2] Y. Edel, A. Pott, A new almost perfect nonlinear function which is not quadratic, Adv. Math. Commun. 3 (2009), 59–81. DOI 10.3934/amc.2009.3.59. Author-hosted manuscript https://www.yvesedel.de/Papers/switch.pdf, see also ePrint 2008/313; Theorem 9 and subsequent code formulation: the paper gives the general arbitrary-Boolean switching condition and distinguish direct neighbours from the switching closure. This prior framework is not claimed as new.

[3] R. Arshad, Contributions to the theory of almost perfect nonlinear functions, PhD thesis, 2018. DOI 10.25673/13406. §4.3, Theorem 4.13 and Example 4.15 reproduce the general criterion and its finite linear algebra.

[4] C. Beierle, C. Carlet, Gold functions and switched cube functions are not 0-extendable in dimension n \> 5, Des. Codes Cryptogr. 91 (2023), 433–449. DOI 10.1007/s10623-022-01111-6. An extension obstruction, not the present classification.

[5] O. Kuznetsov, Dimension Rigidity and Projective Geometry of Trace-Product Switchings of the Gold Cube, arXiv:2608.04261v1 (2026). Classifies a restricted scalar family and particular rank-two updates. The supplied preprint is not a general arbitrary-degree scalar classification.

[6] C. Carlet, Boolean Functions for Cryptography and Coding Theory, Cambridge University Press (2021). DOI 10.1017/9781108606806. Established context for the known switched classes.

[7] H. Taniguchi, A. Polujan, A. Pott, R. Arshad, Changing almost perfect nonlinear functions on affine subspaces of small codimensions, Electronic Journal of Combinatorics 32(4) (2025), P4.61; arXiv:2501.03922. Section 2.1 gives generalized switching and projection criteria. Sections 3–4 concern restricted support modifications.

[8] E. Bellini, Testing CCZ-equivalence to permutations via projections of Walsh zero spaces, with applications to APN functions, arXiv:2611.10269v1 (6 November 2026). Section 5 describes exact switching kernels, trivial parts and finite switching closures, including absence of nonquadratic neighbours for the classes examined in dimensions 8–10. Section 7 studies the same known switched-cube parameter family. These are substantial precedents; the proposed unrestricted uniform completeness argument is the point for review.

[9] L. Budaghyan, C. Carlet, G. Leander, On a construction of quadratic APN functions, Proceedings of the 2009 IEEE Information Theory Workshop, pp. 374–378. Equation (6) and Corollary 4, p. 376, establish that $x^3+a^{-1}\operatorname{Tr}(a^3x^9)$ is APN for every positive dimension and every nonzero $a$. The complete parameterized construction in Theorem 1 is therefore prior art, by substitution $a=k^{-1}$. Propositions 1–3 give construction conditions for cube and ninth-power combinations; their Open Problem 1 (p. 375) addresses a different permutation classification for general linear maps. We do not claim to solve that problem. Full licensed text inspected 16 December 2026.

[10] J. Baudrin, P. Galissant, L. Perrin, Exploring the Set of APN Functions, IACR ePrint 2026/2799. Proposition 8 and Definition 5 provide the general trivial-switch quotient framework. The present dimension argument predicts a one-dimensional nontrivial quotient for each Gold-cube direction; this dimension claim is outside the Lean certificate. Earlier selected sections were examined; the full text was not reopened in this update and the supplementary datasets were not independently checked.

The candidate contribution is the unrestricted necessity and completeness direction for the Gold cube, not the known construction, general switching criterion, trivial switching subspace or new equivalence classes. Recent work on restricted trace products [5], permutation equivalence [8], and switching neighborhoods [10] is closely related but no matching uniform theorem was identified in the material examined. The [dated originality supplement](https://hackingmath.ai/originality/) records additional nearby research and access limitations. A bounded literature review cannot establish priority. Reproduction of known examples is not originality.

