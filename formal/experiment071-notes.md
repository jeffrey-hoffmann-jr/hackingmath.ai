# Experiment 071 — signed Laurent bridge

Experiment 069 failed at a redundant tactic (run 49715398410, line 1021: No goals to be solved). This revision makes the follow-up tactic conditional in all three first-carry cases. Experiment 070 had not completed at the time of editing. Latest fully audited baseline is still Experiment 068 (72 declarations).

New candidate proofs convert a signed Laurent exponent equality with an integer multiple of 2^n-1 into equality of cyclic bit sums modulo 2^n-1. The witness for a wrapped power is 0 or the reduced power itself. The final two theorems compose with the direct-list exclusion and product-list isolation theorems, respectively. These are candidate Lean proofs until CI succeeds; no claim of local compilation.

Independent exact arithmetic check executed for n=8..44: 1,835,552 direct residue identities and 5,506,656 product residue identities (t=0,s+1,n-1), with zero failures and zero direct collisions. The test verifies the algebraic bridge, not the full universal proof. Atomic source/audit update; no merge.