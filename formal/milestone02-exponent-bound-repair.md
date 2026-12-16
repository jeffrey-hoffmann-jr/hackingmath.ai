# Milestone 2 — last reported exponent bound repair

PR run 49839001437 failed with exactly one compiler error in the bound for the reduced final trace exponent. The midpoint normalization now compiled without error; its axiom report in this run is checked separately. The preceding repair inserted the non-equality in the wrong branch; explicitly rewrite the index to n-1 and discharge n-1 ≠ n in the correct branch before omega. No mathematical statement, theorem count, audit rule, or external dependency changes. Full clean CI is still required. No merge.
