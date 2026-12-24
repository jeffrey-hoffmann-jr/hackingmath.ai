# Invitation to mathematical review

These manuscripts seek critical, independent feedback from visitors. In particular, a report that finds an error, overlooked exception or existing theorem is valuable. Public posting is not journal peer review.

## Priority targets

**Paper 001**

- For v0.18, independently reproduce the pinned Lean endpoint and compare its exact statement to Theorem 1. See [verification evidence](https://hackingmath.ai/papers/001/verification/). Review the dimension and counting consequences separately; they are not machine-verified.

- §§2–4: Verify the trace representation and even midpoint, the Artin–Schreier substitution, coefficient identity and cyclic-carry case split. Pay particular attention to n=7 and n=8, exponents −46 and −21, and the second midpoint term. Compare the mathematical conditions to the SMT encoding rather than treating an UNSAT result as a theorem certificate.
- §5: Check scalar extension of the polar subspace, exclusion of the gap-three generator from coordinate contractions and degree reduction by finite differences.
- §7: Independently regenerate the finite singular-plane ranks, cubic prolongation ranks and cube-coset representatives.
- Identify prior results that give the same arbitrary-degree direct-switch classification or the quadratic classification in all dimensions.

**Paper 002**

- Reproduce [the v0.20 Lean proof](https://hackingmath.ai/papers/002/verification/). Compare the signed sum, equivalence relation and reference transcript to the manuscript. Check the finite proof’s independence from Hypothesis Q and the input tables against the archive.

- §2: Verify the signed derivative expansion and complete compatibility of the explicit 4n-dimensional family.
- §3: Check the joint-image criterion for the projected cube, the bivariate coefficient comparison and trace constraint.
- §4: Check the dimension-one cubic prolongation and the higher-degree reduction. Verify that the quotient uses translations and affine additions, not arbitrary coordinate changes.
- §§5–6: Check optimality against arbitrary Boolean candidates and the finite certificate route. An exact aggregate probe is not a single point query.
- Appendix A: Separately review the optional all-saturated construction. This argument is not necessary for the primary general theorem with a zero probe.

## Review submission template

- Paper number and version:
- Theorem/section and equation number (or certificate case):
- Category: counterexample / proof correction / prior literature / reproduction / alternative proof / question
- Precise claim under review:
- Reasoning, source or reproducible input:
- Suggested correction and which conclusions it affects:
- Attribution preference: anonymous / public name with consent

For reproductions, include Python version, commands, result and any discrepancy. For mathematical counterexamples, give the field representation, parameter and explicit function if applicable. For prior literature, give an identifier and location in the work. The public channel is GitHub Issues; an account is required to post. Do not post private information. Attribution preferences concern acknowledgement in the manuscript, not anonymity of the GitHub account.
