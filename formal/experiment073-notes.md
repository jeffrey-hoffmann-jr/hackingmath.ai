# Experiment 073 — integer residue conversion repair

Experiment 071 run 49716209179 identified a remaining reflexive goal after push_cast in signed_difference_nat_residue, plus the high-gap errors already addressed in Experiment 072. Close the cast normalization explicitly. Experiment 072 has not completed at the time of this edit. No new declarations or audit changes. The 72-declaration Experiment 068 baseline remains the last confirmed passing revision. Do not merge until the current head passes CI.
