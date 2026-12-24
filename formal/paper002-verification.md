# Paper 002 verification

**24 December 2026 · Manuscript v0.20 · Lean and Mathlib v4.36.0**

For a fixed projected Gold lift, the complete collection of signed sums leaves two possibilities after translations and affine additions. For input dimension seven, exactly 65 measurements suffice to certify that a function belongs to the same family. The 65 answers do not identify one function within that family.

[Read the manuscript](../manuscript/) · [Checked source](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/blob/d85d9e03b1d809abba945e47c1245671353e0d6d/formal/Paper002Milestone01.lean) · [Verification run](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/actions/runs/51494573586) · [Proof instructions](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/blob/d85d9e03b1d809abba945e47c1245671353e0d6d/.github/workflows/paper002-formal.yml)

## What Lean proved

The model uses a field of size $2^n$ with $n\ge 7$ and a nonzero projection parameter $k$. The observation is the signed sum over every basepoint for a labelled pair of directions. Candidates may be arbitrary Boolean functions.

### Theorem 1 · Which functions give the same answers?

The fiber has $2^{4n}$ members. Translations and affine additions leave exactly two classes. The formalization uses the trace pairing to identify the dual of the quotient. It fixes a normalization for the affine parameters.

Read [Theorem 1](../manuscript/#theorem-1) alongside `signatureFiber_explicit_iff`, `signatureFiber_card`, `fiber_two_representatives` and `signatureFiber_quotient_card`.

### Theorem 2 · How many measurements suffice?

The exact minimum is $2n^2-5n+2$. The lower bound for deterministic adaptive procedures applies along the reference answers. A fixed schedule attains the bound. One measurement can still require a sum over the entire domain.

Read [Theorem 2](../manuscript/#theorem-2) alongside `exact_fixed_probe_minimum` and `exact_adaptive_probe_minimum`.

### Theorem 3 · What can be proved independently of Hypothesis Q?

For dimensions 7 through 12 the same conclusions hold for every nonzero parameter. Optimal certificates can use only saturated measurements, where all signs agree. The proof checks 12 representative cases and transports the results by scaling.

| Dimension | Independent wedges | Minimum measurements |
|---:|---:|---:|
| 7 | 64 | 65 |
| 8 | 89 | 90 |
| 9 | 118 | 119 |
| 10 | 151 | 152 |
| 11 | 188 | 189 |
| 12 | 229 | 230 |

Read [Theorem 3](../manuscript/#theorem-3) alongside `finitePolars`, `finiteCubic`, `finiteSaturated` and `finiteTheorem3`.

## How the two routes differ

The general proof derives Hypothesis Q from Paper 001’s quadratic coefficient lemmas. The finite proof uses 1,777 selected probes. It checks 36,976 evaluations on zero and the coordinate directions and proves the binary elimination procedure sound. Auxiliary coordinates complete each basis and do not count as measurements. Separate odd relations rule out quadratic candidates.

The Python replay checks 37,210 evaluations, including the extra saturated probe in each case. It also recomputes the cubic ranks. Lean proves cubic rigidity using algebra after the finite rank calculation. Its dependency audit checks both finite conclusions for all 12 rank and sample tables and rejects dependencies on the general classification.

## What the audit covers

The run checked 506 declarations in Paper 002 and 149 supporting declarations in Paper 001. The axiom audit permits only propositional extensionality, classical choice and quotient soundness.

The optional general all-saturated argument in Appendix A and the individual parity and truth-table query claims in Section 5 are outside the formal proof. The manuscripts remain open for [independent review](../../../review/). No priority claim follows from verification.

[Download v0.20](../../../downloads/hackingmath-paper002-v0.20.zip) · [Download the original data](../../../downloads/v0.17/reproduce/projected_certificates.json) · [See the independent verifier](../../../downloads/v0.17/reproduce/verify_release.py)
