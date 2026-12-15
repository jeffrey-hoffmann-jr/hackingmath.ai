# Paper 002 · Exact correlation fibers and optimal certificates for projected Gold lifts

**Open research draft v0.16 · 15 December 2026**

## What is the question?

Suppose a Boolean function is hidden, but an observer can measure its average signed parity over every possible direction of a four-point parallelogram. Does complete data determine the original function? If not, can we identify all the alternatives, and how many measurements suffice to certify that classification?

The manuscript studies one specific family built from a projection of the Gold cube. It is an inverse problem with exact, noise-free measurements and fixed coordinate labels.

## Proposed answer

For a reference function of $2n-1$ binary variables, the proposed general argument gives exactly $2^{4n}$ compatible Boolean functions. After removing translations and affine additions, two distinct possibilities remain. The proposed minimum number of aggregate parallelogram observations needed to certify membership in this reference family is

$$2n^2-5n+2.$$

For $n=7$, there are 13 binary variables, over 11 million possible direction planes, and exactly 65 aggregate observations suffice for certification in this model. Each aggregate observation may still require summing over all input positions. This is a count of measurements, not a polynomial-time algorithm.

## What has been verified?

The finite results for dimensions $n=7$ through $12$, including the minimum probe counts, are independently supported by exact finite ranks without the universal assumption. The general argument depends on the quadratic classification in Paper 001. The two papers are open research drafts and historical originality is unresolved.

**We invite criticism:** Check the dependency on Paper 001, the wedge-rank and cubic-prolongation arguments, the optimality proof, or the supplied finite certificates.
