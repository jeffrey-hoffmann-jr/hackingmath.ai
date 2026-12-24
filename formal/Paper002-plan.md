# Paper 002: frozen formal verification scope

Base: Paper 002 v0.17, commit 4c74443620ad5913a3e65df492b1f30cf8524faf; Paper 001 v0.19 proof files unchanged.
No new mathematics, no Paper 003, no claims of novelty or external review.
Primary endpoints: the exact full-signature fiber and quotient count (Theorem 1),
and exact fixed/adaptive aggregate probe minimum (Theorem 2). The finite
certificates (Theorem 3) remain separately identified computational evidence;
do not claim they are Lean-certified without formal checking. Appendix A
and the ancillary pointwise/truth-table query bounds are outside this initial
primary-endpoint scope and will remain explicitly outside the certificate.

| Milestone | Acceptance criterion |
|---|---|
| 1. Reference and observation semantics | Define the actual projected lift and signed correlation, prove saturation/cancellation and explicit compatible family inclusion; derive needed trace-dual identification. |
| 2. Saturated polar annihilator and dimension | Prove the joint-image linear-map lemma, derive Hypothesis Q using the existing audited Paper 001 classification, establish the exact 2n polar / 4n offset dimensions and saturated wedge rank. |
| 3. Cubic rigidity and full fiber | Prove mixed and pure tensor constraints, exclude higher degrees, establish both directions of the full fiber theorem and its two translation/affine classes. |
| 4. Exact aggregate certificate | Prove a basis plus a zero probe suffices, the fixed and deterministic adaptive lower bounds, and the stated closed form. Audit all final endpoints against actual definitions. |

Milestone 1 candidate: Paper002Milestone01.lean defines the actual trace-dual
lift, signed integer correlation, second difference, and gives proposed
saturation, constant-offset and expansion lemmas and a direct bridge to the
verified Paper 001 classification. Trace-dual identification/cardinality,
balanced cancellation and the compatible-family inclusion are still outstanding.
The candidate is NOT certified until CI compilation and the strict axiom audit
succeed. The new branch is not production and no website status is changed.

## Milestone 1 — second candidate

First run 49955647359: Paper 001 dependencies passed all 149 audited declarations. Paper 002 compilation reported two tactic errors (positive saturation and constant sign shift); ten reports contained only allowed axioms, but the complete audit did not run. The revised candidate repairs both errors and adds six declarations for sign-reversing cancellation, trace pairing, exact dual annihilator, and zero correlation for nonsingular x-direction pairs. All 18 reports must compile and pass the strict audit. Remaining reference saturation and compatible-family inclusion are not yet established in Lean. No scope changes.

## Milestone 1 continued

Run 49957214445 at 4b91dfe passed all 18 Paper 002 declarations and the 149 existing Paper 001 declarations. Earlier run 49955647359 failed two proof scripts; corrected in the green commit. The next candidate adds translation invariance, affine invariance, scalar-offset inclusion for the classified Paper 001 family, and their combination. It remains unverified until the new workflow passes. The trace-dual cardinality and explicit mixed-direction saturation criterion remain outstanding; no theorem endpoint or count is yet certified.

## Milestone 1: exact mixed-direction formula and domain size

Run 49959356415 failed at the translation proof because the lambda applications had not been beta-reduced before rewriting. The two dependent axiom reports included sorryAx; no successful audit claimed. This candidate explicitly reduces those applications and adds the exact mixed-direction reference correlation (including its sign and zero cases), plus the trace hyperplane cardinality via an explicit two-coset equivalence. These seven additional declarations and the prior batch remain candidates until the entire strict audit succeeds. The actual quotient-dual identification and final explicit-generator correspondence must still be checked before closing milestone 1.

## Milestone 1: targeted repair of run 49967808093

The latest run confirmed that the translation correction, family inclusion, mixed expansion and traceDual_card_double elaborate without unapproved axioms. 30 of 32 reports were clean, but the run failed and the strict audit did not complete. The two failing declarations were reference_correlation_formula (missing Decidable instance at theorem statement elaboration, followed by cascading projection errors) and traceDual_card (rewriting n in the dependent traceDual type). This repair introduces referenceExpected with its classical decision procedure scoped to the definition, uses explicitly typed premises for the branches, and proves a separate exponent equality before rewriting the cardinality equation. No mathematical premise or acceptance criterion has changed. No new unverified theorem batch is added before a green checkpoint. Keep the previous verified commit 4b91dfe439e5bfb500b9e558479a8c68074c369b as the last successful evidence until a complete green audit. Paper 001 proof files, production and manuscript remain unchanged.

## Milestone 1: green checkpoint and final foundation candidates

Run 49968751603 at db3fa356acb7f7842d33a51f88f61e8fcef16365 passed all 32 Paper 002 reports and all 149 Paper 001 reports; only propext, Classical.choice, Quot.sound permitted. The next seven candidates establish the exact observation-domain size, unique trace character representation of additive Boolean functionals killing k (the quotient-dual universal-property formulation), and explicit cross-term family inclusion using translated scalar offsets and affine corrections. This batch must pass before closing milestone 1. The explicit family definition uses classified x-offsets (including their affine part); the separate affine term is redundant but harmless. Dimension and uniqueness of the manuscript's nonredundant parameters remain milestone 2. No published files or Paper 001 proof files changed.

## Milestone 1: accepted checkpoint

Run 49969751927 at 5ba79050abe23c088c4e41a56903b59f095d56e3 completed successfully: 39 Paper 002 declarations and 149 Paper 001 declarations passed the strict axiom audit. The separate component run 49969751966 also passed. The reference correlation formula, observation-domain cardinality, quotient character representation, and explicit compatible-family inclusion now meet the frozen milestone 1 acceptance criteria. This is not a certificate of the full fiber or the measurement minimum.

## Milestone 2: entry gate

First establish the joint-image linear-map lemma in the actual trace-dual setting; then connect the resulting constraints to Paper 001 classification (Hypothesis Q). Only after those are audited, prove parameter independence, exact polar and offset dimensions, and saturated wedge rank. Keep the milestone 1 certificate intact and do not change the production site or manuscript. No milestone 2 theorem is yet claimed verified.

## Milestone 2: first algebraic candidate

Stage manuscript Section 3 equation (1): Artin–Schreier kernel, joint polar identity, discrepancy calculation, simultaneous representative solvability, and quotient-image criterion. These five declarations extend the strict audit to 44. This is the first algebraic step of the linear-map lemma, not the full rigidity conclusion; the coefficient-support argument and Hypothesis Q bridge remain outstanding. Await a complete green audit before accepting this candidate.

## Milestone 2: joint-image checkpoint and scalar Hypothesis Q

Run 50084804376 at a804c7dced32005205ea8edf313041472198b62c passed all 44 Paper 002 declarations and 149 Paper 001 declarations. The new candidate adds five audited declarations: scalar Hypothesis Q via the existing quadratic polar reconstruction and low-gap classification, Artin–Schreier additivity and trace-zero image, and application of Hypothesis Q to each trace component of the joint-image constraint. The expected audit count is 49. The vector-valued coefficient recombination and coefficient support rigidity, parameter dimensions, and wedge rank remain outstanding. No production changes.

## Milestone 2: scalar Hypothesis Q checkpoint and rigidity endpoints

Run 50087105595 at cf9b5919ee97071a0f5cc0f21c17c727e98f1037 passed 49 Paper 002 and 149 Paper 001 audited declarations. Scalar Hypothesis Q and its application to every trace component are now checked. Stage four further lemmas: faithful quotient encoding, translation parameter injectivity via quartic root bound, explicit Artin–Schreier translation expansion, and the final trace-based coefficient rigidity step conditional on the reduced three-coefficient form. Expected audit count 53. The coefficient support reduction itself and vector-valued recombination are still missing; do not treat the conditional lemma as the full joint-image theorem. No production changes.

## Milestone 2: repair run 50128223091

Paper 001 passed all 149 declarations. Paper 002 compilation failed in translation_parameter_injective (polynomial coefficient simplification and implicit degree-bound arguments) and reduced_coefficients_translation (unreduced square-map applications and unavailable pow_eq_zero). The other two new declarations reported allowed axioms only, but the strict full audit did not run. Replace the quartic polynomial API proof with Paper 001's audited isolated_fiber_single_zero lemma on exponents {1,2,4}; explicitly beta-reduce the square-map equalities and use pow_ne_zero. No mathematical premise changes. Expected audit remains 53; last fully verified count remains 49 until green. Do not add more candidates before this repair passes.


## Milestone 2: coefficient comparison strategy (unverified proof plan)

The next step can avoid proving a new uniqueness theorem for the scalar
Hypothesis Q parameters. Choose a binary basis (e_i) of K, with coordinate
characters lambda_i : K -> F_2. Regard lambda_i as K-valued additive maps,
using the canonical inclusion of F_2. The audited trace_character_exists
provides u_i with lambda_i(x)=Tr(u_i x). For C(a,b)=b^2 Z(a)+a^2 Z(b),
apply jointScalar_hypothesisQ to u_i and choose c_i,e'_i with Tr(c_i k)=0.
Reconstruct using x=sum_i e_i lambda_i(x), obtaining
C(a,b)=M(B(a,b))+v Tr(k^{-3}(a^8 b+a b^8)),
where M(s)=sum_i e_i Tr(c_i s) and v=sum_i e_i e'_i.
In particular M is additive and M(k)=0. No uniqueness of c_i,e'_i
is needed for this recombination.

For the coefficient comparison, interpolate Z and M using the already
audited quadratic_linearized_representation. Use the audited
cubic_frobenius_coefficients_zero to prove bivariate coefficient uniqueness
by padding a two-variable array with a third index supported only at zero
and specializing the third variable to 1 (or multiplying the identity by
that variable). This avoids a new polynomial degree argument.

Define J_s(i)=(i+s) mod n and use the cyclic edge arrays from the existing
cubic_trace_tensor_representation proof as a model. In the resulting
bivariate arrays, writing Z(a)=sum z_i a^(2^i) and M(s)=sum m_i s^(2^i):
* LHS at ordered pair (i,j) is z_i [j=1]+z_j [i=1].
* M array at (i,j) is m_i [j=J_1(i)]+m_j [i=J_1(j)].
* gap-three array at (i,j) is
  v*(k^{-3})^(2^i) [j=J_3(i)] +
  v*(k^{-3})^(2^j) [i=J_3(j)].

At (2,5), neither LHS term nor M term survives; the reverse gap-three
edge does not occur for n>=7. Nonzero k forces v=0. At (i,1) for
i outside {0,1,2}, the RHS vanishes, forcing z_i=0. At (0,1) and
(1,2), obtain m_0=z_0 and m_1=z_2. At (i,J_1(i)) for i outside {0,1},
the LHS vanishes, forcing m_i=0. The diagonal (1,1) cancels in
characteristic two and imposes no restriction on z_1.
M(k)=0 implies z_0*k+z_2*k^2=0, so z_0=k*z_2.
The square map is a bijection of K, so choose t with t^2=z_2.
Invoke reduced_coefficients_translation and
translation_parameter_injective once their repaired proofs are audited.
This gives existence and uniqueness for the K-valued additive lift
version of the joint-image theorem. The quotient-lift construction and
dimension/wedge statements still need separate formal proofs.

This is a mathematical implementation plan only, not a Lean certificate.
The repair workflow 50203718734 was still running when this plan was
prepared. Keep the last green checkpoint at 49 declarations until
the complete repair audit succeeds.

## Milestone 2: green repair and coefficient infrastructure

Run 50203718734 at d999b37a24f4d6d9422d42cc6053a27c29ecfa61 passed all 53 Paper 002 and 149 Paper 001 reports. Stage three new declarations: bivariate Frobenius coefficient uniqueness via the audited cubic theorem, vector recombination conditional on trace-coordinate reconstruction, and the left-hand coefficient expansion. Expected audit count 56. Basis reconstruction, right-hand cyclic expansions and coefficient isolation are still outstanding. These are candidates, not yet certified.


## Milestone 2: repair and cyclic right-hand expansions

Run 50208157770 at 971cb5a598f0feaf2b21d75499a8021082345e6c passed all 149 Paper 001 reports but failed the Paper 002 compilation at jointLeftCoeff_expansion: coefficient distribution requires ring normalization rather than rfl. No other compilation error was reported. Repair that final step and add the common cyclic array expansion and its cubeB and gap-three trace specializations, modeled on Paper 001's audited cubic trace tensor proof. Expected strict audit count: 59. Last accepted Paper 002 audit remains 53 until the full workflow passes. Next: unconditional trace reconstruction, coefficient equality and support isolation.


## Milestone 2: green expansions and candidate additive-lift theorem

Run 50222892619 at ba91bf1c906a9afcca54594393de00664c6d9344 passed 59 Paper 002 declarations and all 149 Paper 001 declarations; all strict axiom reports were accepted. Stage the next six candidates: trace-coordinate reconstruction via a binary basis, unconditional vector recombination, equality of the two bivariate coefficient arrays, cyclic support isolation, translation existence and uniqueness conditional on recombination, and the additive-lift joint translation theorem. Expected strict audit count: 65. No new mathematical hypothesis is intended beyond the manuscript's additive-lift premises; these six candidates have not yet been checked by Lean. The last accepted count is 59. Even if the next audit passes, the quotient-lift construction and dimension/wedge statements are still outstanding, so do not mark Milestone 2 or the whole paper as complete.


## Milestone 2: repair run 50223457857

Paper 001 passed all 149 audited declarations; Paper 002 failed at exactly three proof obligations: the two finite ZMod 2 coordinate cases need explicit algebraMap zero/one preservation (local instance simp did not discharge the goals), and two support simplifications need explicit normalization of the introduced Fin index hypotheses to the local names o,p,q. Repair these without changing any theorem statement, premises, or strict audit allowlist. Expected audit remains 65; last accepted count 59 until the new workflow passes. No additional candidates until this repair succeeds.


## Milestone 2: final support-normalization repair

Run 50224175836 passed both Paper 001 audits and the binary trace-coordinate proof; the remaining two support goals were reduced to a literal if True expression by simp only. Finish those two simplifications with the ordinary simplifier. No statements, premises, expected declarations, or allowed axioms change. Last accepted Paper 002 count remains 59 pending the complete 65-declaration audit.


## Milestone 2: accepted additive-lift theorem and isolated quotient candidate

Run 50224722251 at 81b34ff0b47710267cdab90a483d4517651ebe2d passed 65 Paper 002 declarations and all 149 Paper 001 declarations. Separate component run 50224722250 also passed. In particular joint_translation_additive_lift has passed strict compilation and the axiom audit; the K-valued additive-lift version of the joint-image result is now verified.

Leave formal/paper002-milestone01 at this green checkpoint. Continue on formal/paper002-quotient-candidate with five additional audited theorem candidates: complementary trace projection, unique normalized trace-dual character representatives, equality of trace-dual evaluations iff Artin–Schreier encodings agree, existence of additive representatives, and the unique translation theorem directly on the trace-dual observation space. Target 70 audited Paper 002 declarations; all five remain candidates until a complete green run. Do not advance the verified branch until the candidate passes. Next: use trace-character separation of the Artin–Schreier discrepancy to derive the joint-image premise from the saturated cross-polar constraint; then scalar polar independence, full polar parameter independence and dimension/annihilator rank. No production or manuscript changes.

## Milestone 2: quotient theorem accepted; saturated polar bridge candidate

Run 50225218837 at 184346482191fae4cf8b75af621989bfe399d3a0 passed 70 Paper 002 and 149 Paper 001 audited declarations. Promote the stable verification branch to that commit. The unique joint translation theorem on the actual trace-dual observation space is certified. Stage five new candidates on the quotient candidate branch: sufficient mixed saturation criterion, pure-x and pure-y saturation, explicit mixed pairing identity, and extraction of the cross-polar constraint from a saturated annihilator. Expected audit count 75. The converse joint-image separation step, full polar classification and dimension/wedge rank remain outstanding. No publication changes.

## Milestone 2: accepted saturation bridge and converse separation candidate

Run 50335881440 at 24cb8a2102c1d1dce8cef0b43ef3a18e14e41f5d passed all 75 Paper 002 and 149 Paper 001 reports; stable branch advanced to that commit. Stage four new audited declarations for trace Frobenius invariance, the trace adjoint of the Artin–Schreier map, explicit joint dual witness pairing, and converse separation from the mixed cross constraint to joint-image membership. This direct witness avoids a general double-annihilator library development. Expected audit count 79; not yet verified. The full polar classification and exact dimension/rank statements remain outstanding. No production changes.

## Milestone 2: repair run 50336925304

Paper 001 passed all 149 audited declarations. Paper 002 reported one compilation error in the membership proof of jointWitnessD: the trace-adjoint rewrite was applied before unfolding the traceDual membership predicate. Explicitly change the goal to its defining trace equality before rewriting. The dependent witness pairing and separation reports inherited sorryAx from this failed definition. The Frobenius invariance and trace adjoint themselves reported approved axioms only. Expected audit remains 79; the stable branch stays at 75 until the repaired workflow passes. No theorem statements, assumptions, or audit rules are changed.

## Milestone 2: separation accepted and forward polar classification candidate

Run 50339688246 at ce5fc2c274d2732aa444ba9d7eb7fd701a19e520 passed 79 Paper 002 and 149 Paper 001 reports. Stable branch advanced to this green checkpoint. Stage two theorem candidates assembling the certified mixed separation and joint translation theorem into unique mixed-block translation, and deriving the necessity direction of the full saturated polar classification by splitting into pure-x, mixed, and pure-y blocks. Target 81. The converse, parameter independence and dimensions/rank still require separate proofs. No publication changes.

## Milestone 2 follow-up to run 50346814523

Use product zero and additive cancellation in the two map-zero proofs. The final rewrite already closes the block decomposition, so drop the trailing tactic. The audit still requires all 81 declarations.

## Milestone 2 — converse and parameter independence

Test saturation in both directions using the reference correlation formula.
The converse uses the ninth-power singular trace identity and the mixed
pairing. Recover the scalar coefficients by specializing the joint comparison
to the zero map, then separate translations on mixed inputs. Count the range
of the explicit parameter family. This candidate targets 88 audited declarations.
The range count alone does not certify the annihilator dimension, offset
dimension, wedge rank or full signature fiber.

## Milestone 2 — intrinsic polar space and binary dimension

Run 50382716780 passed 81 Paper 002 and 149 dependency audits. Run
50383026110 exposed a simplification mismatch in parameter injectivity.
Restrict simplification on pure inputs so both scalar coefficients remain
visible. Define the saturated polar space by its intrinsic conditions and
prove equality with the explicit family. Check its cardinality, closure
and binary dimension. The offset dimension and saturated wedge rank are
separate obligations. No manuscript or release changes.

## Milestone 2 — explicit offset family

Run 50384851930 certified the binary polar dimension 2n and 95 Paper 002
declarations alongside 149 Paper 001 checks. The next step assigns a
quadratic primitive to each polar and a normalized affine part to each
offset. Test binary values, signature preservation, injectivity and the
range cardinality. Counting this construction alone does not exclude other
members of the full signature fiber.

## Milestone 2 — intrinsic offset dimension

Define offsets as bit-valued functions whose polar at zero is in the
saturated polar group. Prove two primitives of the same polar differ by
an affine function, represent that affine part in normalized coordinates,
and compare the intrinsic group to the explicit range. The intended
endpoints are binary dimension 4n and compatibility of every such offset.
The wedge rank and the unrestricted fiber converse remain separate.

## Milestone 2 — exterior square and binary forms

Run 50411473113 verified 113 Paper 002 declarations and all 149 Paper 001
dependencies, including the 2n and 4n dimensions. Define the wedge span
by its actual generators. Relate its annihilator to binary-valued
alternating forms via the exterior square's universal property. The
next step is to specialize this correspondence to saturated pairs.

## Milestone 2 — saturated wedge rank

For the actual saturatedPair predicate, compare the dual annihilator to
saturatedPolars via a bijection, then derive its dimension from its
cardinality. Use the dimension of the exterior square of the observation
domain to obtain equation (3). The rank endpoint is saturatedWedge_rank.
The cubic argument and unrestricted signature converse are separate.

## Milestone 3 — saturated probes and contractions

Test the conditional converse for quadratic discrepancies, existence
of a balanced reference probe, and exclusion of quadratic candidates.
Show that whenever a first difference is quadratic, agreement on a
spanning family of saturated probes places that difference in the
certified offset group. No cubic rigidity or higher-degree exclusion
is assumed to be complete.

The first rank builds (50423071190, 50423152841) failed on the unqualified exterior power type. Use ExteriorAlgebra.exteriorPower for the type and exteriorPower for the universal property lemmas.

## Repair of run 50423718825

The only failed declaration was saturatedWedge_rank. Its concrete
annihilator cardinality conversion exceeded the elaboration budget.
Prove that conversion for a general finite-dimensional binary vector
space, audit it separately, and give only the concrete specialization a
larger local budget. The rank statement and axiom policy are unchanged.

## Milestone 3 — mixed cubic contractions

Recover an additive mixed parameter from the unique translation of each
slice. For the dichotomy use an elementary cardinality argument in Lean:
a nonzero kernel vector bounds the image by four and a nonzero image
vector bounds the kernel by four. A nonzero vector with vanishing
diagonal pairing exists by polarizing at one, so the dichotomy applies
to the parameter or its sum with the identity. This checks the mixed
conclusion of Section 4 independently of its exponent-support proof.
The pure-x block, cubic rigidity as a whole and higher-degree exclusion
are still separate obligations. No changes to the manuscript.

## Cardinality conversion after 50497404217

Avoid synthesizing the finite-module instance on the dual subspace
while elaborating the cardinality formula. Derive finiteness directly
from the nonzero cardinality in a standalone lemma, then specialize it.
Both rank lemmas have a bounded local elaboration budget.

## Milestone 3 — third differences and bounded-degree probe theorem

Use Paper 001's cubic_trace_rigidity on the pure-x restriction. Combine
it with the mixed result and the computed third difference of the actual
reference lift. The endpoint cubic_probe_sufficiency requires constant
second differences of all first differences, agreement on a spanning
family of saturated probes, and one zero correlation. It does not prove
higher-degree exclusion or the optimality of the number of probes.

## Milestone 3 — degree bound and full signature fiber

Run 50497916880 exposed a namespace error after the cardinality repair.
Call Subspace.finrank_add_finrank_dualAnnihilator_eq explicitly.

For higher-degree exclusion this formalization uses induction on the
number of directions that are not periods, instead of coordinate
monomials. Differencing in such a direction strictly decreases that
number. A first difference cannot have the reference third difference,
since the direction is a period of its own first difference and the
reference third difference has zero radical. Apply the resulting degree
bound to arbitrary binary candidates. The targeted endpoints are
spanning_probe_sufficiency, signatureFiber_eq_range and signatureFiber_card.
These statements do not certify the quotient count or the lower bounds.

## Milestone 3 — quotient by translations and affine additions

Use a binary coefficient to select the reference lift or its sum with
the ninth-power trace term. Compare second differences at the translated
basepoint and use parameter injectivity to separate the two orbits.
The relation on the fiber allows exactly a translation of the input
and addition of a bit-valued affine function. Its quotient is counted
directly using a bijection with Bool. Arbitrary linear changes of
coordinates are not part of this statement.

Run 50498690985 at 909a2599f9d36dd0fe7dc1ed7a56a9736e04120a passed 169 Paper 002 declarations plus 149 dependencies. Milestone 2 is complete. The unrestricted fiber equality and cardinality, degree bound and sufficiency for a spanning family plus a reference zero are also certified. The quotient proof is the next addition.

## Milestone 4 — quadratic witnesses and the answer space

Run 50499061933 at 22cd56f verified 179 Paper 002 declarations and 149
Paper 001 reports. This completes the full fiber and two-class quotient
in Milestone 3. For the lower bound in Section 5, construct quadratic
primitives of binary alternating forms and isolate the linear dimension
argument. Probe families are indexed so that repeated observations are
counted, including on a deterministic reference transcript.

## Milestone 4 — fixed probes

Run 50503383141 stopped in the insertion step of binary_polar_primitive.
Reduce the function application before rewriting with the induction hypothesis.
The kernel of the masked wedge evaluation map controls the entire saturated
span. Its image must be proper, since otherwise a quadratic could match
the measured signs. For the converse, choose a basis from the actual
saturated generators and add a zero probe. The minimum is stated for
indexed families of independent binary direction pairs.

Run 50503858821 verified the primitive, dimension, kernel and construction
steps. Two remaining sign cases in certifying_probe_not_surjective require
the conditional to be evaluated before product cardinalities are expanded.
Resolve both with the original sign hypothesis. The adaptive argument
then replays each recorded probe and implements the fixed schedule.

## Primary endpoint review for the verification branch

All statements use a finite field of characteristic two with cardinality
2^n, n ≥ 7, and a nonzero k. The input space is the product of the field
and its trace annihilator of k. Binary values are field elements equal to
zero or one. A probe returns the full integer sum of signed second
differences at a labelled pair of directions.

| Manuscript claim | Lean declarations and scope |
| --- | --- |
| Quadratic premise | `hypothesisQ_scalar` uses the Paper 001 coefficient bridge. The final endpoints take no additional classification assumption. |
| Theorem 1, membership | `signatureFiber_eq_range` identifies the entire binary fiber. `signatureFiber_explicit_iff` gives unique parameters in `explicitOffset` for any w with trace(wk) = 1. `trace_pairing_nonzero` supplies w. |
| Fiber size and quotient | `signatureFiber_card` gives 2^(4n). `fiberRepresentative_formula`, `fiber_two_representatives` and `signatureFiber_quotient_card` give two classes under input translations and affine scalar additions. |
| Theorem 2, construction | `wedge_basis_probes` selects actual saturated generators. `optimal_probe_family` adds one zero probe. Over the binary field a pair is independent exactly when both directions are nonzero and distinct. |
| Fixed minimum | `fixed_probe_lower_bound` allows repeated indices and dependent pairs. `exact_fixed_probe_minimum` restricts the attainable costs to independent pairs and proves the least cost is 2n² − 5n + 2. |
| Deterministic adaptive strategies | `acceptingPath_replay` transfers the entire reference path, including the stopping decision. `deterministic_adaptive_probe_lower_bound` requires only sound acceptance and an accepting reference path. `exact_adaptive_probe_minimum` attains the bound with a fixed schedule. |

The candidate requests a separate axiom report for every top-level
definition and theorem in the Paper 002 file, including 21 earlier
definitions previously covered only through their uses. The audit still
allows only propext, Classical.choice and Quot.sound. Acceptance requires
both workflows to pass on this commit.

The finite computations of Theorem 3, Appendix A, individual parity and
truth-table query bounds, historical priority and independent review
remain outside this verification. No production or manuscript change.

## Section 6 supplement — finite replay and the saturated certificate criterion

The original four milestones passed at 3483d754fcd4402d0312c998dd439e828e57671b
in runs 50504811424 and 50504811390. The following supplement separates
the finite data from the general proof.

* `quadratic_wedge_relation` proves that a zero sum of wedges forces a
  zero sum of the corresponding second differences of any binary quadratic.
* `saturated_certificate_of_odd_relation` takes saturated probes of the
  required rank and a subset with zero wedge sum and reference parity sum
  one. No quadratic can match the probes. The degree bound and third
  difference classification then imply exact membership for arbitrary
  binary candidates. This implication uses the general classification.
* The Python replay separately runs the original generator in a temporary
  directory and compares every certificate byte. It executes the separate
  release verifier, including its cubic nullity check, against the archived
  file. It then identifies each packed dual basis vector by its trace
  character, reevaluates the affine information sets and tracks each pivot's
  support in the trace coordinates. The two sums are checked again on
  the recovered support. The full field coordinates embed the trace
  hyperplane injectively, so they preserve the wedge dependencies.
* The coverage check enumerates the sets of all s³k for nonzero s and
  checks disjointness and exhaustion for each n. Replacing k by s³k
  carries (x,y) to (sx,s⁻³y), preserving both the trace constraint and
  reference value. Only the coset representatives undergo the rank checks.

Run from the repository root with Python 3.10 or later.

```sh
python3 -I formal/check_paper002_finite.py > /tmp/paper002-replay.json
diff -u formal/paper002-odd-relations.json /tmp/paper002-replay.json
```

In each report row, `odd_relation` indexes the release case's `selected`
array followed by `extra_saturated`, starting at zero. The last index is
the extra probe. A sign bit of one denotes negative saturation. The
report covers 12 representatives for 8,058 nonzero parameters over the
six fields. The finite computations, coordinate conversion and transport
are outside the Lean kernel. This is not a Lean proof of the independent
finite argument of Theorem 3.

## Section 6 supplement — transport between parameters

The finite replay and 232-declaration audit passed at b2846e0 (run
50588398959). The scaling map now acts directly on the trace dual in Lean.
It is additive and bijective and preserves the reference. Pulling back any
binary candidate preserves all labelled signed correlations, so a saturated
certificate transfers with exactly the same number of probes.

For dimensions 7, 9 and 11 an explicit inverse to cubing reduces the proof to
k = 1. For a field of order 3d + 1, equal d-th powers imply that the ratio
is a cube. Three distinct character values therefore suffice. The transport
proof does not require Hypothesis Q, or any formal assertion about Python.
The representative certificates themselves still require separate checks.

Run 50665894421 stopped at the generator power equality in equal_cube_character. Expose the power expression after unpacking membership in the power submonoid, so both rewrites use the same normal form.

## Section 6 supplement — release characters and packed relations

At n = 8 the three encoded parameters 1, 2, 4 represent 1, x, x².
At n = 10 and 12 the parameters 1, 2, 3 represent 1, x, x+1.
For any root x of the corresponding binary modulus in the given field,
the release_characters lemmas reduce the two nontrivial character values
by explicit polynomial identities. They satisfy u²+u+1 = 0 and u+v = 1.
The saturatedCertificate_release lemmas use this to extend certificates
from those three representatives to every nonzero k. The odd cases only
require the certificate at 1. These implications take the representative
certificates as premises.

For each archived case, releaseRows contains the direction and sign triples
on the reported dependency, in the original packed binary coordinates.
check_paper002_finite.py checks that each list and dimension match the
regenerated evidence. The releaseRelation declarations compute all rows
of the symmetric binary matrix sum and the parity of its signs by kernel
reduction. These computations do not use native_decide. The matrix entry
at (i,j) sums the coefficients u_i v_j + v_i u_j over the selected pairs.

The link from the packed integers to the abstract exterior algebra, the
signs as evaluations of the reference, and the rank computations still
require separate formal proofs. The Python replay remains necessary. The
twelve packed calculations do not by themselves prove Theorem 3.

## Section 6 supplement — interpreting the packed relations

Run 50666835735 at b081203 passed all 278 reports. The next step connects
the kernel computations to the abstract exterior algebra. Decode words
by adding the selected coordinate vectors. Each new coordinate contributes
exactly one packed matrix row to the wedge sum. Induction over the word
width therefore transports a vanishing binary matrix to a vanishing
exterior sum, for any choice of coordinate vectors. A functional
representing a quadratic polar must respect that relation. Its values
cannot agree with sign bits whose XOR is one.

The decoding lemma does not assume that the supplied coordinates form
a basis. The numerical signs and saturation of the corresponding
reference probes remain separate proof obligations.

In run 50670684099 the induction step used a fresh universe for a local addition identity and the base case simplified the goal alone. Specialize the identity to the exterior square and normalize both sides of the base case.

## Section 6 supplement — from packed relations to the certificate size

The general theorem `saturatedCertificate_of_obstruction` selects a basis
using the general saturated rank already proved in Lean. If a quadratic
candidate fits that basis, all quadratic candidates fitting it agree on
every saturated pair. A single extra saturated probe therefore excludes
them all. The packed relations supply this obstruction once the
reference evaluations are established.

The reference second difference is affine in the basepoint.
`reference_affine_samples` proves that checking zero and the chosen
spanning directions suffices. Each `releaseSamples_certificate_N`
uses the actual kernel-checked row relations for dimension N. Its
remaining sample hypotheses ask for coordinate vectors covering the
observation space and the stated second differences on that affine
information set. In even dimensions, the supplied field element must
satisfy the release modulus. Parameter transport handles the other k.

The Python replay separately checks coordinate rank, trace membership and all
15,392 such evaluations for the 733 rows. The supplements below describe
the corresponding Lean work. The conditional Lean results use the general classification to
derive the rank and the degree bound. They do not verify the ranks of
the specific archived bases or the independent computational route
of Theorem 3.

## Section 6 supplement — numerical replay in the Lean kernel

Run 50671637138 at 660c686 verified the sample implications. The new
releaseSampleCheck declarations recompute the packed polynomial-basis
reference at the four points of each affine sample. The algorithm uses
shift-and-reduce binary multiplication, cubing, pivot removal and a
16-bit parity fold. It is intended here for the six release dimensions.
The kernel evaluates all 12 lists by ordinary reduction.

packedSampleCheck_realize transfers the finite checks to releaseSamples
given a coordinate chart identifying the numerical reference with the
abstract trace lift. Existence of that chart and the independent ranks
are separate proof obligations.

Run 51474074058 elaborated all twelve packed computations but failed parsing the comparison in unpackDirection_single. Separate the less-than token from its operand. Retain all sample checks and the strict axiom policy.

## Section 6 supplement — polynomial arithmetic and coordinate frames

The packed calculation masks the word to its stated width. Its two
projection blocks have disjoint support and combine by XOR. packedScalar
evaluates a bit string at x. With a monic modulus vanishing at x,
packedScalar_reduce proves the reduction step, packedMulLoop_correct
proves multiplication and packedCube_correct proves cubing.

A releaseFrame supplies spanning directions, the first coordinates and
the single-bit trace pairing matrix. releaseFrame_chart extends these
linear data to the packed reference function. The six releaseFrame_certificate
theorems then use the kernel-checked samples, odd relations, general
classification and transport. These implications assume the frame and
a root of the stated modulus, and do not check the independent rank route.

## Section 6 supplement — closing the coordinate and root hypotheses

Each releaseFrameCheck supplies a trace-dual table. The first n entries
pair with the power basis and the final n−1 entries give the second
coordinates of the frame. The checker tests nonvanishing of the line
by a trace witness, trace membership, the matrix of the projection,
and a left inverse for the frame. Across the 12 representatives these
include 222 membership tests, 2,233 projection entries and 4,244
left-inverse entries. unpackDirection_cover converts the left inverse
to coverage using the cardinality of the observation domain.

Each releaseRoot_certificate uses only a root of the release polynomial
in addition to the usual field and parameter hypotheses. For each of
the six moduli, repeated squaring verifies the Frobenius identity for
a root in an algebraic closure. The splitting of X^q − X over the
field of q elements then gives a root in the field itself.

The releaseCertificate_N statements assert existence of saturated
certificates of sizes 65, 90, 119, 152, 189 and 230 for dimensions
7 through 12. They use the general classification for the rank and
degree arguments. The independent finite proof and the exact ranks
of the archived bases remain separate from these statements.

## Section 6 — a separate finite elimination check

For each released case rankRows lists a permutation of every selected
probe with its sign and 2n extra coordinate pairs tagged 2. Only the
former are measurements. rankPivot checks the entire ordered list for
strict descending binary pivots with no missing column. rankSamples
checks the affine sample parities of the observed rows. The finite
replay checks the exact signed multiset against the release archive.
The rank predicate is separate from the general classification.

## Section 6 — finite proof independent of Hypothesis Q

rankDecode_word relates the packed triangle to the exterior square.
rankPivot_sound proves exhaustiveness by eliminating the highest bit.
rankCheck_ext and rankBound_of_samples show that the 2n complementary
bits determine any alternating binary form annihilating the saturated
directions. The explicit family already supplies that many independent
parameters. Counting proves the exact polar description. Cube scaling
extends it from the 12 tables to every nonzero parameter.

The lemmas ending in _fromPolars accept the description as an explicit
argument. The general proof supplies it through the scalar classification.
finiteTheorem3 supplies it through finitePolars instead, including in the
all-saturated certificates. finiteCubic uses the same finite argument
and the trace tensor lemma to rule out additional cubic directions.
Thus the finite Lean proof shares elementary algebra and the rigidity
argument, and does not need Hypothesis Q. The separate Python replay
also checks the cubic matrix numerically. Lean does not implement a
second row reduction of that matrix.

A kernel dependency walk checks both finite endpoints for all 12 rank
and sample witnesses and rejects classification dependencies. The
axiom whitelist remains unchanged.
