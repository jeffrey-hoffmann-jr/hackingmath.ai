# Paper 002: frozen formal verification scope

Base: Paper 002 v0.17, commit 4c74443620ad5913a3e65df492b1f30cf8524faf; Paper 001 v0.19 proof files unchanged.
No new mathematics, no Paper 003, no claims of novelty or external review.
Primary endpoints: the exact full-signature fiber and quotient count (Theorem 1),
and exact fixed/adaptive aggregate probe minimum (Theorem 2). The finite
certificates (Theorem 3) remain separately identified computational evidence;
do not claim they are Lean-certified without formal checking. Appendix A
and the ancillary pointwise/truth-table query bounds are outside this initial
primary-endpoint scope and will remain explicitly outside the certificate.

| Milestone | Acceptance criterion |
|---|---|
| 1. Reference and observation semantics | Define the actual projected lift and signed correlation, prove saturation/cancellation and explicit compatible family inclusion; derive needed trace-dual identification. |
| 2. Saturated polar annihilator and dimension | Prove the joint-image linear-map lemma, derive Hypothesis Q using the existing audited Paper 001 classification, establish the exact 2n polar / 4n offset dimensions and saturated wedge rank. |
| 3. Cubic rigidity and full fiber | Prove mixed and pure tensor constraints, exclude higher degrees, establish both directions of the full fiber theorem and its two translation/affine classes. |
| 4. Exact aggregate certificate | Prove a basis plus a zero probe suffices, the fixed and deterministic adaptive lower bounds, and the stated closed form. Audit all final endpoints against actual definitions. |

Milestone 1 candidate: Paper002Milestone01.lean defines the actual trace-dual
lift, signed integer correlation, second difference, and gives proposed
saturation, constant-offset and expansion lemmas and a direct bridge to the
verified Paper 001 classification. Trace-dual identification/cardinality,
balanced cancellation and the compatible-family inclusion are still outstanding.
The candidate is NOT certified until CI compilation and the strict axiom audit
succeed. The new branch is not production and no website status is changed.

## Milestone 1 — second candidate

First run 49955647359: Paper 001 dependencies passed all 149 audited declarations. Paper 002 compilation reported two tactic errors (positive saturation and constant sign shift); ten reports contained only allowed axioms, but the complete audit did not run. The revised candidate repairs both errors and adds six declarations for sign-reversing cancellation, trace pairing, exact dual annihilator, and zero correlation for nonsingular x-direction pairs. All 18 reports must compile and pass the strict audit. Remaining reference saturation and compatible-family inclusion are not yet established in Lean. No scope changes.

## Milestone 1 continued

Run 49957214445 at 4b91dfe passed all 18 Paper 002 declarations and the 149 existing Paper 001 declarations. Earlier run 49955647359 failed two proof scripts; corrected in the green commit. The next candidate adds translation invariance, affine invariance, scalar-offset inclusion for the classified Paper 001 family, and their combination. It remains unverified until the new workflow passes. The trace-dual cardinality and explicit mixed-direction saturation criterion remain outstanding; no theorem endpoint or count is yet certified.

## Milestone 1: exact mixed-direction formula and domain size

Run 49959356415 failed at the translation proof because the lambda applications had not been beta-reduced before rewriting. The two dependent axiom reports included sorryAx; no successful audit claimed. This candidate explicitly reduces those applications and adds the exact mixed-direction reference correlation (including its sign and zero cases), plus the trace hyperplane cardinality via an explicit two-coset equivalence. These seven additional declarations and the prior batch remain candidates until the entire strict audit succeeds. The actual quotient-dual identification and final explicit-generator correspondence must still be checked before closing milestone 1.

## Milestone 1: targeted repair of run 49967808093

The latest run confirmed that the translation correction, family inclusion, mixed expansion and traceDual_card_double elaborate without unapproved axioms. 30 of 32 reports were clean, but the run failed and the strict audit did not complete. The two failing declarations were reference_correlation_formula (missing Decidable instance at theorem statement elaboration, followed by cascading projection errors) and traceDual_card (rewriting n in the dependent traceDual type). This repair introduces referenceExpected with its classical decision procedure scoped to the definition, uses explicitly typed premises for the branches, and proves a separate exponent equality before rewriting the cardinality equation. No mathematical premise or acceptance criterion has changed. No new unverified theorem batch is added before a green checkpoint. Keep the previous verified commit 4b91dfe439e5bfb500b9e558479a8c68074c369b as the last successful evidence until a complete green audit. Paper 001 proof files, production and manuscript remain unchanged.

## Milestone 1: green checkpoint and final foundation candidates

Run 49968751603 at db3fa356acb7f7842d33a51f88f61e8fcef16365 passed all 32 Paper 002 reports and all 149 Paper 001 reports; only propext, Classical.choice, Quot.sound permitted. The next seven candidates establish the exact observation-domain size, unique trace character representation of additive Boolean functionals killing k (the quotient-dual universal-property formulation), and explicit cross-term family inclusion using translated scalar offsets and affine corrections. This batch must pass before closing milestone 1. The explicit family definition uses classified x-offsets (including their affine part); the separate affine term is redundant but harmless. Dimension and uniqueness of the manuscript's nonredundant parameters remain milestone 2. No published files or Paper 001 proof files changed.

## Milestone 1 completed; milestone 2 joint-image repair

Run 49969751927 on 5ba79050abe23c088c4e41a56903b59f095d56e3 passed all 39 Paper 002 declarations and all 149 unchanged Paper 001 declarations. Milestone 1 is closed: the observation-domain cardinality, exact correlation formula, trace-character identification, and explicit compatible-family inclusion are verified. The two principal theorem endpoints and dimension claims remain open.

The separate joint-image branch run 49970291386 compiled the 32-declaration checkpoint plus eight of ten proposed Section 3 lemmas with clean axiom reports, but failed on joint_image_scalar_converse: Lean tried to unfold both definitions in both hypotheses, including cubeB in a hypothesis containing only quotientAS. The dependent joint_image_equation_iff report therefore also included sorryAx. Split the unfold into the two correct hypotheses, with no changes to statements or algebraic proof. Integrate the successful 39-declaration Milestone 1 source and its audit list byte-for-byte except for appending the ten Section 3 candidates. Expect exactly 49 reports in the next strict audit. No claim of verification for the new batch until CI succeeds. The next substantive task remains the joint-image linear-map classification and polar dimensions, not new research. No production or manuscript changes.
