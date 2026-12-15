# Experiment 033 — Release audit and dependency ledger

15 December 2026 · v0.15. Internal AI-assisted adversarial audit, not peer review.

## Scope and outcome

Reopened the two v0.14 manuscripts and examined their actual arguments. Preserved the core claims and made the dependency of the universal results explicit. No counterexample or fatal proof error was identified in this limited audit. This is not a guarantee of correctness. Narrowed the main equivalence discussion to proved upper bounds and previously known switched representatives; the separate geometric separation argument is not required for either public manuscript and is not included as a new claim. The finite theorem in paper 001 is now justified independently of its universal polynomial argument, not simply by agreement with expected values.

| Target | Adversarial check | Result / limitation |
|---|---|---|
| Scalar switching criterion | Reduce derivative collisions to nonzero four-point differences; verify iff and arbitrary degree | Matches established switching criterion |
| Trace representation | Check disjoint exponent orbits, midpoint subfield kernel, dimension count | Hand audit; no discrepancy identified |
| Coefficient isolation | Inspect cyclic carries including n=7,8; rerun unbounded QF_LIA SMT queries and separate modular exponent matching | 26 UNSAT, 4 SAT controls; 48,672 concrete carry checks; 1,161 independent target checks across 62 dimensions. Encodings and mathematical exhaustiveness remain review targets |
| Higher-degree exclusion | Check alternating cubic contractions, gap-three support and no-triangle logic | No flaw found; finite cubic prolongation independently zero in 12 cases |
| Lift compatibility | Evaluate actual reference and packed generators on affine information sets | 37,210 paired checks; all passed |
| Joint image and linear map | Review elimination using H0(z)=z²+kz; justify component integrability of alternating binary forms; compare exponent pairs | No discrepancy identified; finite rank bypasses lemma |
| Cubic prolongation and optimality | Check alternating contractions, degree-four contradiction, independent saturated constraints, quadratic impostor | Finite cubic nullity one, augmented rank R+1, and zero probe independently verified in every tested case |
| Prior literature | Verify titles/identifiers and selected passages; add modern switching and flat-count context | Bibliographic audit in REFERENCES.md; not exhaustive, some inaccessible records |

## Dependencies

001 general: established switching criterion → quadratic trace representation → cyclic coefficient isolation → quadratic polar classification (Q) → cubic prolongation zero → unrestricted switching classification. Counting and minimum full-direction tests follow from this.

002 general: Q + explicit compatible family → saturated wedge annihilator → cubic prolongation dimension one → complete signed fiber → matching upper and lower certificate bounds. The optional all-saturated variant uses the extra constant-coefficient obstruction. The main result does not depend on that variant or on general APN equivalence-class separation.

Finite fallback: for every n=7–12, field and cube cosets checked → singular wedges and scalar polar independence and cubic rank checked (001) → independent direct saturation, known compatible functions, wedge rank, cubic rank and augmented sign rank checked (002). These finite arguments do not assume Q. They do not establish the general theorem.

## Executed evidence

- Fresh deterministic generation: 12 cases, 3,132 singular planes, 24,677 candidate probes, 37,210 affine reference checks; all assertions passed.
- New finite verifier: independent carryless multiplication and low-pivot elimination, no generator imports; recomputed 12 scalar switching classifications and verified 12 projected certificates; 37,210 paired direct reference and packed-kernel checks passed. It reads generated certificates, so it is a verification implementation, not an independent discovery by a different researcher.
- Direct modular coefficient audit: 62 dimensions, 1,161 targets, all passed.
- SMT rerun: Z3 4.13.3, all 26 encoded counterexample queries UNSAT, four positive controls SAT. Solver proof objects not produced or checked. Full proof-assistant certification remains outstanding.

The finite verifier and generator ran with Python 3.13.5. Runtime and precise solver timings are not claims of efficiency. Ordinary Python (not -O) is required for assertions. See reproduce/README.md.

## Release decision

The two manuscripts can be shared as open, versioned review drafts, not as validated new theorems. The owner approved the human project identity and licenses for v0.16; a functioning feedback route still needs configuration and testing. Public posting and independent review have not yet occurred. Keep claims of originality provisional. The site should expose the manuscripts directly as papers 001 and 002, with shared methodology and review guidance; no project-level directory. Older experimental records are preserved outside the release package and should not be mistaken for the current statements.

## Rendering audit

The initial PDF conversion exposed a presentation defect: literal angle brackets and asterisks in plain-text formulas could be interpreted as HTML or emphasis, dropping mathematical notation. The Markdown source was corrected to protect these tokens; the document AST was checked for unintended raw HTML and emphasis, then both PDFs were regenerated and visually inspected. This was a document-rendering defect, not a mathematical counterexample. The supplied Markdown/PDF versions are the corrected ones. Some detailed formulas retain explicit plain-text notation for faithful review; a fully typeset journal version may be prepared after external feedback.
