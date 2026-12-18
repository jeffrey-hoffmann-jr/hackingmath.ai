"""Fail closed on missing, duplicate or unapproved Paper 002 axiom reports."""
import re,sys
from pathlib import Path
expected=set("""bit_add secondDifference_bit secondDifference_add secondDifference_swap bitSign_add_one signedCorrelation_pos_iff signedCorrelation_neg_iff signedCorrelation_const_shift traceDual referenceLift_bit reference_second_expansion pure_x_singular_offset signedCorrelation_zero_of_flip trace_pairing_nonzero traceDual_annihilator traceDual_separates reference_second_y_shift reference_nonsingular_zero signature_translation affine_second_zero signature_affine_add xOffset_dependent_second_zero xOffset_second_zero signature_classified_xOffset signature_translated_family cubeB_add_right mixedLinear_add cube_first_expansion reference_second_reduced reference_correlation_formula traceDual_card_double traceDual_card observationDomain_card trace_character_exists trace_character_unique quotient_character_representation reference_translate_x classified_translate signature_explicit_family artinSchreier_kernel joint_polar_identity joint_discrepancy joint_representatives_iff joint_quotient_image_iff gapPotential_polar hypothesisQ_scalar artinSchreier_add artinSchreier_trace_zero jointScalar_hypothesisQ artinSchreier_eq_iff translation_parameter_injective artinSchreier_cubeB_expansion reduced_coefficients_translation bivariate_frobenius_unique joint_vector_recombine jointLeftCoeff_expansion jointCyclicCoeff_expansion jointCubeCoeff_expansion jointGapCoeff_expansion trace_coordinate_reconstruction joint_vector_recombine_full joint_coefficient_equality joint_coefficient_support joint_translation_of_recombined joint_translation_additive_lift traceProjection_fix traceDual_character_normalized traceDual_rep_eq_iff traceDual_additive_lift joint_translation_traceDual saturated_of_mixed_zero saturated_pure_x saturated_pure_y mixedLinear_pairing saturated_cross_constraint trace_frobenius_invariant trace_artinAdj jointWitness_pairing joint_image_from_cross_constraint saturated_cross_translation saturated_polar_classification_forward saturatedPair_iff saturated_scalar_vanish saturated_polar_classification_iff scalar_polar_zero_parameters explicitPolar explicitPolar_injective explicitPolar_range_card""".split())
allowed={"propext","Classical.choice","Quot.sound"}
log=Path(sys.argv[1]).read_text()
found={}
for name,raw in re.findall(r"'HackingMath\.Paper002\.([A-Za-z0-9_]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log):
    if name in found: raise SystemExit(f"Duplicate {name}")
    found[name]={s.strip() for s in raw.split(",") if s.strip()}
if set(found)!=expected: raise SystemExit(f"Missing {expected-set(found)}, unexpected {set(found)-expected}")
for name,axioms in sorted(found.items()):
    if axioms-allowed: raise SystemExit(f"{name}: unapproved {axioms-allowed}")
    print(name, sorted(axioms))
print(f"PASS: {len(expected)} Paper 002 declarations audited.")
