# Paper 001 — formal verification (experimental)

This is Experiment 048, an infrastructure milestone following Experiment 047.
The proposed universal classification `paper001Target` is a proposition definition,
not a proved theorem. No green CI check should be described as proof of Paper 001.

## Reproduce

Install Lean via Elan, then from this directory run:

```sh
lake update
lake exe cache get
lake env lean Paper001Draft.lean > lean-check.log 2>&1
# Proceed only if Lean returned exit code 0.
python3 check_axioms.py lean-check.log
```

Lean and Mathlib are pinned to v4.36.0 release tags. The generated Lake manifest
should be reviewed and committed after the first successful dependency resolution
to lock transitive revisions. CI records the Lean version and resolved manifest.
A failed check is useful evidence and must not be bypassed by adding assumptions,
`sorry`, `admit`, trusted native proofs, or weakening a theorem.

## Scope of first check

Seven small component lemmas (the six Experiment 047 proofs with the rational
identity split into two). The cubic lemma is explicitly conditional on support,
alternation, and diagonal hypotheses. The trace identity assumes additivity and
square invariance. The axiom audit accepts only propext, Classical.choice, and
Quot.sound, and requires an axiom report for each of the seven declarations.
It does not establish that the formal statements faithfully model the paper.

## Remaining obligations

1. Formalize the finite-field trace properties and the APN switching equivalence.
2. Derive the explicit family inclusion using those definitions.
3. Formalize the quadratic trace basis and Laurent interpolation.
4. Bridge coefficient isolation to the unbounded arithmetic carry argument.
5. Derive the cubic tensor premises and the arbitrary-degree reduction.
6. Prove the classification proposition and the dimension 2n+1 separately.
7. Review statements and dependencies, and seek external expert review.

Historical originality is not established by Lean. This project does not modify
the website or its publication status. See the Lean reference on validating proofs:
https://lean-lang.org/doc/reference/latest/ValidatingProofs/
