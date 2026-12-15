# Reproducing papers 001 and 002

All core calculations use the Python standard library, exact integer arithmetic and binary linear algebra. Tested with Python 3.13.5. Python 3.10+ is recommended. Run from this directory, without `-O` (assertions are checks).

```sh
python generate_certificates.py
python verify_release.py
python audit_exponents.py
```

The generator recreates `projected_certificates.json` deterministically. The finite verifier reads this JSON but imports no generator code; it recomputes field arithmetic, scalar singular-plane ranks, scalar cubic prolongation, projected direction signs, compatible-space rank, wedge and cubic ranks, augmented sign rank and a zero probe. The finite proofs in the manuscripts explain how these checks imply classification for arbitrary Boolean candidates in the finite range. The verifier tests all cube cosets for n=7–12. It is not a full formal theorem checker.

For the optional symbolic audit, install the Z3 shared library (tested with libz3.so.4, Z3 4.13.3 on Linux). Then run:

```sh
python audit_cyclic_smt.py
```

Alternatively run the standalone SMT-LIB files in `parallax_030_smt/` with a compatible Z3 executable. Expected results: 26 UNSAT, four SAT controls. The optional script writes solver inputs; elapsed times may vary. The translation to the symbolic model is itself part of the mathematical argument and must be reviewed. This is not Lean/Coq certification.

## Data and conventions

Integers represent binary polynomial-basis field elements; `modulus` includes the leading monic term. `k` is the output line generator. For scalar lifts, the low n bits of a direction encode x, the next n−1 bits encode y in the quotient-dual basis. Projection clears the least set bit of k by XOR with k, removes that coordinate and packs the remaining coordinates in increasing order. `selected` contains independent saturated direction pairs, `signs` contains the parity (0 corresponds to +N, 1 to −N), `extra_saturated` rules out the quadratic impostor, and `zero_probe` has reference correlation zero. `rank2`, `rank3`, and `nullity` are summaries, not trusted by the verifier. The field/coset scope is explicit; no numerical approximation is used.

The accompanying text logs were produced by actual runs in this release. A separate archive of earlier exploratory work exists but is not needed to execute these commands. Integrity checksums are in SHA256SUMS.txt at the release root; verify before regenerating outputs. The archive includes no third-party PDFs or private conversation transcripts. Original code is offered under the MIT license; original text is offered under CC BY 4.0. See LICENSES.md at the release root.
