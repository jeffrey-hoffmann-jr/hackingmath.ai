# Milestone 2 — explicit field type at contradiction

PR run 49840561746 confirmed midpoint normalization uses only propext, Classical.choice and Quot.sound. The sole reported error is a stuck NeZero 1 typeclass at the final contradiction in singular-pair existence. Explicitly type the equality as (1 : K) = 0 before applying one_ne_zero. No change to mathematical hypotheses, conclusions, theorem count or audit. Full clean CI remains required. No merge.
