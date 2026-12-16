# Learn the mathematics · Paper 001

**Verification update (v0.19):** the unrestricted APN classification is machine-verified; dimension and counting claims remain outside the certificate. [Evidence and scope](https://hackingmath.ai/papers/001/verification/).

## 1. Finite fields and Boolean functions

A Boolean function outputs either 0 or 1. We work over a binary finite field $E=\mathbb F_{2^n}$: a set of $2^n$ elements with addition, multiplication and division by nonzero elements. Field addition in a polynomial basis is bitwise XOR. The absolute trace $\operatorname{Tr}(z)=z+z^2+\cdots+z^{2^{n-1}}$ takes field values into bits.

## 2. A derivative without calculus

For a function $F$, define $\Delta_a F(x)=F(x+a)+F(x)$. The differential uniformity is the maximum number of inputs that produce the same derivative value for a nonzero direction. APN (almost perfect nonlinear) means this maximum is two. For $F(x)=x^3$,

$$\Delta_a\Delta_bF(x)=ab(a+b).$$

When $a,b$ are independent binary directions the product is nonzero. Hence the cube is APN. This property is useful in the study of cryptographic S-boxes, but is not a security guarantee by itself.

## 3. Modify the cube

Fix a nonzero $k$. We alter the output by a Boolean selector $h$: $G(x)=x^3+kh(x)$. A second derivative of the new function can vanish only when $ab(a+b)=k$ and the selector's second derivative is one. This converts a nonlinear property into linear binary parity constraints on the truth table of $h$.

The proposed theorem says that all allowable selectors are affine functions, trace components of the cube orthogonal to $k$, and at most one additional binary choice involving the trace of $x^9$. This last construction is known; the proposed contribution is completeness, not discovering the switched cube.

## 4. Test a switch

The interactive example uses $\mathbb F_{2^7}$ with polynomial $X^7+X+1$ and $k=1$. It computes the complete derivative distribution for each chosen function; it is an exact finite example, not a proof of the universal theorem.
