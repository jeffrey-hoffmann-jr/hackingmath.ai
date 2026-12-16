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
lake env lean Paper001CoefficientBridge.lean > bridge-check.log 2>&1
python3 check_axioms.py lean-check.log bridge-check.log
```

CI preserves the logs and resolved dependency manifest as artifacts. The release tags are pinned, but the transitive Lake manifest is not committed; inspect the CI artifact for the exact resolved graph. Never bypass a failed check with assumptions, sorry, admit, trusted native proofs, or weaker statements.

## Scope and closure

The formal theorem quantifies over finite characteristic-two fields of cardinality 2^n (n ≥ 7), nonzero k, and arbitrary bit-valued h. It establishes the exact APN collision equivalence with the displayed affine + cube trace + ninth trace family. The proof is not a certification of the entire manuscript: the dimension, wedge span, counts, optimal tests, EA/CCZ corollaries, Paper 002, independent review and historical originality are outside the checked endpoint. The subsequent failed dimension experiment is intentionally excluded. Historical experiment notes describe their status at the time of writing, not the current endpoint.

The original research objective is closed. See [public verification supplement](https://hackingmath.ai/papers/001/verification/) for manuscript correspondence and review instructions. Preserve the existing dated manuscript and release downloads. Future theorem expansion requires separate approval.
