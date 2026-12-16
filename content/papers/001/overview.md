# Paper 001 · Scalar switching of the Gold cube

**Open research manuscript v0.19 · 16 December 2026**

## What is the question?

The Gold cube, $F(x)=x^3$ over a binary finite field, is an almost perfect nonlinear (APN) function: for a given nonzero change of input and specified change of output, there are at most two matching inputs. This is an important extremal property in cryptographic mathematics. It does not, by itself, guarantee a secure encryption system.

We investigate how much of this function can be changed while preserving that property. Fix one nonzero output direction $k$, and add $kh(x)$, where $h$ is any Boolean function. Which choices of $h$ work?

## Verified classification and dimension consequences

The machine-verified classification specifies every admissible offset without a degree assumption. The manuscript's separate dimension argument gives, in every input dimension $n\geq7$, there are exactly $2^{2n+1}$ such Boolean offsets, all of degree at most two. In dimension eight, for example, this would restrict the $2^{256}$ possible offsets to $2^{17}=131{,}072$ admissible ones. The switched-cube construction itself is already known; the proposed contribution is a completeness argument, ruling out every other offset in the specified direct-switch model.

## What has been verified?

Lean verifies the unrestricted APN classification for every n ≥ 7. The dimension and counting statements above are not part of that certificate. Exact finite certificates independently cover all switching directions in dimensions 7–12. See the [formal verification evidence and scope](https://hackingmath.ai/papers/001/verification/) for proof source, audit and reproduction instructions. Historical originality and independent mathematical validation remain open. This is not a claim about repeated switching or every APN function.

**We invite criticism:** Can you find an exception in the cyclic coefficient-isolation proof, an overlooked published theorem, or a way to reproduce the finite classifications independently?
