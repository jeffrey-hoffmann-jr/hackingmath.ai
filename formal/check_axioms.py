"""Fail closed if any expected theorem has missing or unapproved axioms."""
import re
import sys
from pathlib import Path

EXPECTED = {
    "cube_polar", "eighth_telescope", "coboundary_trace_zero",
    "ninth_coboundary", "ninth_coboundary_square",
    "cubic_annihilation", "cycle_triangle_free",
    "pow_two_pow_add", "traceF_add", "traceF_shift", "traceF_square",
    "ninth_polar", "ninth_singular_trace", "classified_implies_kernel_periodic",
    "classified_implies_kernel",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(log):
    pattern = r"'HackingMath\.([A-Za-z0-9_]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    found = {}
    for name, raw in re.findall(pattern, log):
        if name in found:
            raise ValueError(f"duplicate report: {name}")
        found[name] = {a.strip() for a in raw.split(",") if a.strip()}
    if set(found) != EXPECTED:
        raise ValueError(f"missing: {EXPECTED - set(found)}; unexpected: {set(found) - EXPECTED}")
    for name, axioms in sorted(found.items()):
        bad = axioms - ALLOWED
        if bad:
            raise ValueError(f"{name}: unapproved axioms {bad}")
        print(f"{name}: {sorted(axioms)}")
    print("PASS: 15 lemmas including classified -> singularKernel. Converse and dimension theorem remain unproved.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python check_axioms.py lean-check.log")
    audit(Path(sys.argv[1]).read_text(encoding="utf-8"))
