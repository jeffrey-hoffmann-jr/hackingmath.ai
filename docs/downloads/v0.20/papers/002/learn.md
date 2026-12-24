# Learn the mathematics · Paper 002

## 1. What does an observer measure?

A parallelogram in a binary vector space consists of four points $z,z+u,z+v,z+u+v$. The XOR of the four function values is its parity. Add the signs of those parities over all basepoints. Each even parity contributes $+1$ and each odd parity contributes $-1$.

$$A_P(u,v)=\sum_z(-1)^{P(z)+P(z+u)+P(z+v)+P(z+u+v)}.$$

A maximum positive or negative value means every parallelogram with these directions has the same parity. A zero means the parities are evenly balanced. A single correlation is an aggregate measurement, not a single evaluation of the function.

## 2. Construct two indistinguishable functions

Remove the output line spanned by $k$ from the Gold cube, leaving a quotient-valued map $F(x)=\pi(x^3)$. Pair its value with an independent binary vector $y$ to obtain $P_0(x,y)=\langle y,F(x)\rangle$. Then consider

$$P_1(x,y)=P_0(x,y)+\operatorname{Tr}(k^{-3}x^9).$$

These two distinct functions have identical signed parallelogram correlations in the labelled coordinates. The reason is cancellation over $y$ at nonsingular direction pairs, and vanishing of the added term's second derivative at singular pairs. The verified classification shows that, up to translations and affine additions, these are the only possibilities for this signature.

## 3. Why does a single extra measurement matter?

For $n=7$, only 65 suitably selected aggregate correlations suffice to certify membership in the reference fiber (an exact finite result). It takes an additional probe beyond the quadratic wedge rank because an entirely quadratic function can imitate the independent saturated correlations. The count is not a running-time guarantee: each measurement still sums over thousands of positions.

## 4. Test the observations

The example below uses $n=7$, $k=1$, and 13 total variables. It computes the exact signed sums for selected direction pairs. It also displays a six-point parity that distinguishes the two reference lifts. A six-point parity is a different measurement, not another parallelogram correlation. The six-point witness is for these labelled representatives; no claim is made that it distinguishes every arbitrary translated representative by itself.
