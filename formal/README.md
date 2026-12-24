# Paper 002 — Theorems 1–3 (24 December 2026)

[Lean source](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/blob/d85d9e03b1d809abba945e47c1245671353e0d6d/formal/Paper002Milestone01.lean) · [Passing workflow](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/actions/runs/51494573586) · [Statement map and scope](https://hackingmath.ai/papers/002/verification/)

The general proof uses the quadratic classification of Paper 001. For dimensions 7–12, `finiteTheorem3` and `finiteCubic` use the signed tables, binary elimination and shared algebraic lemmas. The dependency check rejects the general classification in those two proofs. Lean establishes cubic rigidity algebraically. The separate Python verifier checks the numeric cubic ranks. The run audited 506 Paper 002 declarations, plus the 149 supporting Paper 001 declarations.

## Reproduce the Paper 002 checks

Use the pinned toolchain in this directory with Elan and Python 3. The [workflow](../.github/workflows/paper002-formal.yml) includes the complete build sequence. From `formal/`, run the commands in the Paper 001 reproduction section below. Then run

```sh
set -euo pipefail
python3 -I check_paper002_finite.py > finite-replay.json
diff -u paper002-odd-relations.json finite-replay.json
lake env lean Paper002Milestone01.lean 2>&1 | tee paper002-check.log
python3 check_paper002_axioms.py paper002-check.log
```

The finite checks require Python assertions. The two coexisting routes prove the aggregate observation claims. The pointwise parity and truth-table query arguments in §5 and Appendix A's general all-saturated construction are outside the Lean claims.

# Paper 001 — verified classification (16 December 2026)

The four agreed proof milestones are complete. The unrestricted APN classification in the v0.17 manuscript is proved by `HackingMath.CoefficientBridge.paper001_apn_classification`. The exact checked source is [commit 12caf37b6bebbff2cf136b97385e7933ecfecbac](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/blob/12caf37b6bebbff2cf136b97385e7933ecfecbac/formal/Paper001CoefficientBridge.lean); [PR CI](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/actions/runs/49899434102) and [push CI](https://github.com/jeffrey-hoffmann-jr/hackingmath.ai/actions/runs/49899420222) succeeded. 31 draft + 118 bridge declarations were audited. The endpoint depends only on `propext`, `Classical.choice`, `Quot.sound`. The `paper001Target` definition is now proved by `paper001_classification`.

## Reproduce

Install Elan; use the Lean and Mathlib v4.36.0 release tags specified in this directory. From `formal/`:

```sh
set -e
lake update
lake exe cache get
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/Paper001Draft.olean Paper001Draft.lean > lean-check.log 2>&1
lake env lean -o .lake/build/lib/lean/Paper001CoefficientBridge.olean Paper001CoefficientBridge.lean > bridge-check.log 2>&1
python3 check_axioms.py lean-check.log bridge-check.log
```

CI preserves the logs and resolved dependency manifest as artifacts. The release tags are pinned, but the transitive Lake manifest is not committed; inspect the CI artifact for the exact resolved graph. Never bypass a failed check with assumptions, sorry, admit, trusted native proofs, or weaker statements.

## Scope and closure

The formal theorem quantifies over finite characteristic-two fields of cardinality 2^n (n ≥ 7), nonzero k, and arbitrary bit-valued h. It establishes the exact APN collision equivalence with the displayed affine + cube trace + ninth trace family. The proof is not a certification of the entire manuscript: the dimension, wedge span, counts, optimal tests, EA/CCZ corollaries, Paper 002, independent review and historical originality are outside the checked endpoint. The subsequent failed dimension experiment is intentionally excluded. Historical experiment notes describe their status at the time of writing, not the current endpoint.

The original research objective is closed. See [public verification supplement](https://hackingmath.ai/papers/001/verification/) for manuscript correspondence and review instructions. Preserve the existing dated manuscript and release downloads. Future theorem expansion requires separate approval.
