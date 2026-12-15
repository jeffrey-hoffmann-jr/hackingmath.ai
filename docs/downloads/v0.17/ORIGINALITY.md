# Historical originality: follow-up audit

15 December 2026 · supplemental to research release v0.15. No claim of priority or independent proof validation.

## Paper 001 — close prior art

| Source | Established overlap | Distinction to check |
|---|---|---|
| [Budaghyan, Carlet & Leander (2009)](https://doi.org/10.1016/j.ffa.2008.10.001) | The switched cube and a finite quadratic search (through dimension 15 in the supplied 2007 preprint, §3.1). | Not an identified all-dimension, arbitrary-Boolean classification for every nonzero direction. |
| [Edel & Pott (2009)](https://doi.org/10.3934/amc.2009.3.59), Theorem 9 | General rank-one switching criterion, arbitrary Boolean offsets and linear constraint method; finite switching classifications. | The specific universal dimension and explicit basis of the Gold-cube kernel are the proposed contribution, not the criterion. |
| Arshad (2018), dissertation, §4.3 | Switching criterion and exact finite example. | Prior computational method, not a located uniform proof. |
| [Beierle & Carlet (2023)](https://doi.org/10.1007/s10623-022-01111-6), Theorem 2 and Remark 1 | Non-0-extendability for quadratic switched cubes; normalization for odd dimensions; cites earlier classification through n=9. | Different property; theorem assumes quadratic offsets. |
| [Kuznetsov (2026)](https://arxiv.org/abs/2608.04261) | Universal dimension restrictions on a specific trace-product switching family; rank-two extensions. | Restricted scalar family, not arbitrary Boolean offsets. |
| [Bellini (2026)](https://arxiv.org/html/2611.10269v1), §§5, 7, 8.6 | Exact switching searches and the same parametrized switched-cube family; CCZ permutation-equivalence results. | No uniform arbitrary-offset completeness theorem identified in inspected sections. |
| [Baudrin, Galissant & Perrin (2026)](https://opencryptology.org/2026/2799) | Algorithms for switching neighborhoods and removal of trivial neighbors. | Full PDF obtained; §4.1–4.4 and selected §5 results inspected. Proposition 8 establishes the 2n-dimensional trivial subspace; Definition 5 factors it out. No uniform exact Gold-cube switch-space theorem located. |

The sharp claim to compare is: for all n≥7 and every k≠0, the entire binary space of offsets h with x³+kh(x) APN consists precisely of affine functions, trace components Tr(cx³) with Tr(ck)=0, and one extra generator Tr(k⁻³x⁹). Its dimension is 2n+1. No originality is asserted for the underlying APN functions, the general switching criterion, or the known equivalence-class count.

## Important refinement from Baudrin–Galissant–Perrin

The full [November 2026 preprint](https://opencryptology.org/2026/2799.pdf), pp. 14–19 and 26–27, is now accessible. Proposition 8 and Definition 5 identify the general trivial switching subspace and its quotient. In their terminology Paper 001 proposes that the non-trivial quotient of the Gold cube is one-dimensional in every nonzero direction for n≥7, with the ninth-power trace as an explicit generator. Section 5.1.4 defines the neighbourhood spectrum. Paper 001 would give an exact constant spectrum, with 2^n−1 copies of 2^(2n+1) when restricted to nonzero directions. The spectrum concept and the 2n-dimensional trivial subspace are prior art, not new contributions. Their finite switching-neighbour graph results concern larger equivalence/iteration constructions, not the same direct-switch question. The public datasets are a useful external comparison target but have not been independently downloaded or evaluated here.

## Paper 002 — adjacent literature

Higher-order derivatives are classical: see [Distinguishing properties and applications of higher order derivatives of Boolean functions (2014)](https://doi.org/10.1016/j.ins.2014.02.108) (abstract and introduction inspected). That work concerns fast points and degree reduction, not an identified exact fiber theorem for this reference. Related areas include differential equivalence, propagation criteria, Gowers uniformity norms and k-deck reconstruction; these are search directions, not evidence of historical priority. The precise observation here is the **labelled signed sum of second derivatives over all basepoints**, not the global average of those sums, the full four-point correlation on independently varying shifts, or a difference distribution table. The restriction matters.

The specific claims to compare are the 2^(4n) fiber size, two classes modulo translations and affine additions, and exact aggregate query count 2n²−5n+2 for the projected Gold lift, against arbitrary Boolean candidates. The uniform results depend on Paper 001's quadratic classification; n=7–12 have separate finite certificates. No exact predecessor was located in the targeted search. Coverage for this inverse problem is less complete than for APN switching.

## Assessment and unresolved checks

Paper 001 has a precise candidate contribution with substantial nearby prior art. Paper 002 has a more distinctive combination of results but a less mature literature survey. Neither is certified original. No claim is made that a search engine exhausts the literature. In particular, compare the published Baudrin–Galissant–Perrin neighbourhood-spectrum datasets for small dimensions, check the ITW 2009 switched-cube construction paper and its citations, and seek expert review of equivalent formulations in incidence codes and higher-order autocorrelation. If a matching theorem is found, revise the claim to credit it, identify any distinct proof or extension, or withdraw novelty claims. The 2018 dissertation and 2007 preprint were examined in earlier rounds; the current search checked bibliographic records and the described accessible sections, not all full texts. No new mathematical proof audit was performed in this follow-up.
