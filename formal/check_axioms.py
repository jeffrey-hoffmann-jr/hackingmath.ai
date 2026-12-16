"""Fail closed if expected theorems have missing or unapproved axioms."""
import re
import sys
from pathlib import Path

EXPECTED = {
    "cube_polar", "eighth_telescope", "coboundary_trace_zero",
    "ninth_coboundary", "ninth_coboundary_square",
    "cubic_annihilation", "cycle_triangle_free",
    "pow_two_pow_add", "traceF_add", "traceF_shift", "traceF_square",
    "ninth_polar", "ninth_singular_trace", "classified_implies_kernel_periodic",
    "classified_implies_kernel", "traceF_telescope", "singular_gap_laurent",
    "square_add_char_two",
    "traceF_sq_eval",
    "traceF_bit",
    "traceF_has_one",
    "artinWitness_identity",
    "artin_schreier_trace_iff",
    "singular_pair_trace_iff",
    "frobenius_finset_sum_078",
    "trace_gap_expand_078",
    "trace_product_distribute_078",
    "gap_term_rational_078",
    "gapTraceD_expand_078",
    "gapTraceProduct_expand_078",
    "gapTraceProduct_zero_080",
}
BRIDGE = {"CoefficientBridge." + s for s in (
    "coeff_empty", "coeff_single", "coeff_pair", "high_gap_zero",
    "midpoint_relative_trace_zero", "gap_two_zero", "gap_three_values",
    "binaryValue_lt_pow", "binaryValue_sparse", "binaryValue_injective_length",
    "sparse_residue_unique", "cyclic_carry",
    "pow2_factor", "pow2_mono", "low46_A_product",
    "pow2_int_mono", "pow2_mod128_zero", "pow2_residue128",
    "low21_all_collisions", "low46_all_collisions",
    "low46_finite_table", "pow2_mod128_cap",
    "high_product_expected_ordinary", "high_product_expected_midpoint",
    "high_direct_two_bit_nonadjacent",
    "sum_index_mod_cases", "high_four_bit_indices", "high_two_bit_indices",
    "cyclic_carry_context", "cyclic_carry_list",
    "bitSum_append_065",
    "split_mem_065",
    "split_duplicate_065",
    "carry_anywhere_065",
    "carry_step_065",
    "normalize_exists_065",
    "bitSet_split",
    "erase_top_bounded",
    "bitSet_bound",
    "bitSet_injective",
    "bitSet_full",
    "bitSet_sparse",
    "bitSet_residue_unique",
    "bitSum_toFinset", "normalized_support_unique",
    "nodup_lists_residue_support",
    "distinct_left_length_bound",
    "high_left_duplicate",
    "cyclicNext_lt",
    "cyclicNext_cases",
    "cyclicNext_ne",
    "cyclicNext_injective",
    "cyclic_edge_pair_equal",
    "cyclic_edge_pair_adjacent",
    "cyclic_edge_pair_disjoint",
    "support_match_length",
    "carry_four_first",
    "carry_four_second",
    "carry_four_third",
    "left_swap_added",
    "high_left_first_one",
    "high_left_first_middle",
    "high_left_first_last",
    "high_left_after_one",
    "high_left_after_middle",
    "high_left_after_last",
    "high_left_even_classify",
    "support_membership_transfer",
    "three_in_two_edges",
    "high_four_edges_shape",
    "high_two_bit_shape",
    "high_direct_list_exclude",
    "high_four_bit_shape",
    "next_three_ne",
    "high_adjacent_product_exclude",
    "high_product_list_isolation",
    "pow2_wrap_witness",
    "signed_difference_nat_residue",
    "laurent_direct_to_bits",
    "laurent_product_to_bits",
    "high_laurent_direct_exclude",
    "high_laurent_product_isolation",
    "residuePolynomial_eval",
    "residuePolynomial_coeff",
    "residuePolynomial_degree_bound",
    "polynomial_zero_on_nonzero",
    "coefficient_fibers_zero",
    "isolated_fiber_single_zero",
    "isolated_fiber_pair_zero",
    "signedResidue_lt",
    "signedResidue_decompose",
    "signed_power_reduce",
    "finite_field_signed_power_reduce",
    "rational_term_to_signed",
    "rational_term_reduce",
    "signed_coefficient_fibers_zero_080",
    "high_gap_elimination",
    "high_gap_elimination_from_polar",
    "gap_laurent_vanishing_from_polar",
    "gap_two_elimination_from_polar",
    "gap_three_classification_from_polar",
    "low_gap_normalization_from_polar",
    "low_gap_classification_from_polar",
    "kernel_classified_of_trace_representation",
    "quadratic_linearized_representation",
    "quadratic_bilinear_trace_representation",
    "quadratic_symmetric_coefficients",
    "quadratic_midpoint_coefficient",
    "quadratic_polar_reconstruction",
    "hypothesis_Q",
    "paper001_of_cubic_exclusion",
    "cubic_exclusion_of_trace_rigidity",
    "cubic_frobenius_coefficients_zero",
    "cubic_trace_tensor_representation",
    "cubic_trace_rigidity",
    "paper001_classification",
    "scalar_cube_apn_iff_kernel",
    "paper001_apn_classification",
    "cube_ninth_polar_independent",
)}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def audit(log, expected=EXPECTED):
    pattern = r"'HackingMath\.([A-Za-z0-9_.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    found = {}
    for name, raw in re.findall(pattern, log):
        if name in found:
            raise ValueError(f"duplicate report: {name}")
        found[name] = {a.strip() for a in raw.split(",") if a.strip()}
    if set(found) != expected:
        raise ValueError(f"missing: {expected - set(found)}; unexpected: {set(found) - expected}")
    for name, axioms in sorted(found.items()):
        bad = axioms - ALLOWED
        if bad:
            raise ValueError(f"{name}: unapproved axioms {bad}")
        print(f"{name}: {sorted(axioms)}")
    print(f"PASS: {len(expected)} audited declarations.")

if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit("usage: python check_axioms.py lean-check.log [bridge-check.log]")
    audit(Path(sys.argv[1]).read_text(encoding="utf-8"))
    if len(sys.argv) == 3:
        audit(Path(sys.argv[2]).read_text(encoding="utf-8"), BRIDGE)
