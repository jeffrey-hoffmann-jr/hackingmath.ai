# Milestone 1 — direct term simplification

Run 49720909127 passed the complete fail-closed audit (31 draft and 97 bridge declarations). In particular high_gap_elimination has only propext, Classical.choice and Quot.sound: explicit signed Laurent vanishing now provably forces ordinary high-gap coefficients to vanish and the midpoint coefficient to have relative trace zero.

Run 49721193779 failed with one rewrite error in high_gap_elimination_from_polar: two conditional expressions simplified to if True rather than their branches before applying rational_term_to_signed. Add if_true to the local simplification. The other steps of the integrated candidate reported no compiler errors in that run. The new run must still pass the complete audit before the polar version is considered verified. No new declarations, external dependencies, mathematical assumptions or tests. No merge.
