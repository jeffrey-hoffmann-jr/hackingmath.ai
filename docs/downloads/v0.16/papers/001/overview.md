# Paper 001 · Scalar switching of the Gold cube

**Open research draft v0.16 · 15 December 2026**

## What is the question?

The Gold cube, $F(x)=x^3$ over a binary finite field, is an almost perfect nonlinear (APN) function: for a given nonzero change of input and specified change of output, there are at most two matching inputs. This is an important extremal property in cryptographic mathematics. It does not, by itself, guarantee a secure encryption system.

We investigate how much of this function can be changed while preserving that property. Fix one nonzero output direction $k$, and add $kh(x)$, where $h$ is any Boolean function. Which choices of $h$ work?

## Proposed answer

The manuscript gives a general proof argument that, in every input dimension $n\geq7$, there are exactly $2^{2n+1}$ such Boolean offsets, all of degree at most two. In dimension eight, for example, this would restrict the $2^{256}$ possible offsets to $2^{17}=131{,}072$ admissible ones. The switched-cube construction itself is already known; the proposed contribution is a completeness argument, ruling out every other offset in the specified direct-switch model.

## What has been verified?

Exact finite certificates establish the classification for all switching directions in dimensions 7–12. The manuscript's general argument is available for review, with specific arithmetic steps also checked by a solver. Historical originality and independent mathematical validation remain open. This is not a claim about repeated switching or every APN function.

**We invite criticism:** Can you find an exception in the cyclic coefficient-isolation proof, an overlooked published theorem, or a way to reproduce the finite classifications independently?
