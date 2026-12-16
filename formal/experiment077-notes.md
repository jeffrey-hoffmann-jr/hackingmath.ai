# Experiment 077 — constructive Artin–Schreier converse

Experiment 076 PR run 49718267341 passed the strict audit: 17 original + 89 bridge declarations = 106. Seven new candidate declarations prove a trace-one element exists via a polynomial root bound, construct the inverse via telescoping, and connect trace-zero to existence of a singular pair with fixed nonzero a.

For trace-one b the witness is W_m = sum_{j<m} b^(2^j) traceF j z. The finite identity is W_m^2+W_m = b^(2^m) traceF m z + z traceF m (b^2). At m=n, periodicity and trace-one give the desired inversion for trace-zero z. The result is classical; this is integration, not a novelty claim.

Independent Python verifier executed in the assistant runtime: n=1..12, 42,666 exact witness identities including 21,333 trace-zero witnesses and 21,333 trace-one controls; 12 exact image/fiber checks. For n<=7 all trace-one b tested; for n>7 four deterministic random b per field. No counterexamples. New Lean proof candidates not locally compiled; no full converse yet. Source/audit updated atomically; no merge.