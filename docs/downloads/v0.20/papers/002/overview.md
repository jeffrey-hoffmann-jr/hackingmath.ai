# Paper 002 · Exact correlation fibers and optimal certificates for projected Gold lifts

**Open research manuscript v0.20 · 24 December 2026**

## What is the question?

For each pair of directions, an observer adds up the parity signs of all four-point parallelograms. Do these sums determine the hidden Boolean function? Which functions give the same answers, and how many sums must we check to certify a match?

The manuscript studies one specific family built from a projection of the Gold cube. It is an inverse problem with exact, noise-free measurements and fixed coordinate labels.

## What the measurements tell us

For a reference function of $2n-1$ binary variables, there are exactly $2^{4n}$ compatible Boolean functions. After removing translations and affine additions, two distinct possibilities remain. The minimum number of aggregate parallelogram observations needed to certify membership in this reference family is

$$2n^2-5n+2.$$

For $n=7$, there are 13 binary variables, over 11 million possible direction planes, and exactly 65 aggregate observations suffice for certification in this model. Each aggregate observation may still require summing over all input positions. This is a count of measurements, not a polynomial-time algorithm.

## What has been verified?

Lean verifies Theorems 1–3. The general proof derives the quadratic classification it needs from Paper 001. For dimensions 7 through 12 a separate proof uses the archived measurements and avoids that classification.

For example, in dimension seven, $2^{28}=268{,}435{,}456$ functions give the same complete set of answers. The 65 measurements certify membership in that group. They cannot tell those functions apart.

The manuscript is open for independent review. Historical originality remains unresolved. [See the checked statements, exclusions and reproduction instructions](https://hackingmath.ai/papers/002/verification/).
