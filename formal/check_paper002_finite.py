"""Replay Paper 002 section 6 and check the odd relations in trace coordinates.

Run with python3 -I formal/check_paper002_finite.py from a repository checkout.
No generator output is written to the release tree. The JSON report goes to stdout.
"""
from functools import reduce
from itertools import combinations
from math import comb
from operator import xor
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1] / "content" / "reproduce"
CERT = "projected_certificates.json"
VERIFY = ROOT / "verify_release.py"
if not __debug__:
    raise RuntimeError("Certificate checks require assertions")
field = runpy.run_path(str(VERIFY))
mul, power = field["multiply"], field["power"]


def replay():
    def run(source):
        return subprocess.run([sys.executable, "-I", str(source)], check=True,
                              text=True, stdout=subprocess.PIPE).stdout.splitlines()

    with tempfile.TemporaryDirectory() as tmp:
        source = Path(shutil.copy(ROOT / "generate_certificates.py", tmp))
        output = run(source)
        assert (Path(tmp) / CERT).read_bytes() == (ROOT / CERT).read_bytes(), "regeneration mismatch"
        assert output == (ROOT / "generator_results.txt").read_text().splitlines()
    # Only the first banner contains the interpreter version.
    verified = run(VERIFY)
    assert verified[1:] == (ROOT / "verifier_results.txt").read_text().splitlines()[1:]


def trace_basis(n, k, modulus):
    """Identify every packed y bit with its trace character on the quotient."""
    q = 1 << n
    squares = [mul(x, x, modulus) for x in range(q)]
    trace = []
    for x in range(q):
        value = 0
        for _ in range(n):
            value ^= x
            x = squares[x]
        assert value in (0, 1)
        trace.append(value)
    # key bit i = Tr(c * X^i) in the polynomial basis.
    dual = {}
    for c in range(q):
        key = sum(trace[mul(c, 1 << i, modulus)] << i for i in range(n))
        dual[key] = c
    assert len(dual) == q
    pivot = k & -k
    chars = []
    for i in range(n):
        bit = 1 << i
        if bit != pivot:
            # Projection XORs k into x iff the pivot bit of x is set.
            key = bit ^ (pivot if bit & k else 0)
            c = dual[key]
            assert trace[mul(c, k, modulus)] == 0
            chars.append(c)
    values = [0]
    for c in chars:
        values += [v ^ c for v in values]
    assert set(values) == {c for c in range(q) if not trace[mul(c, k, modulus)]}
    return trace, values


def check_case(case):
    n, k, m, modulus = (case[key] for key in ("n", "k", "m", "modulus"))
    q = 1 << n
    rank = comb(m, 2) - 2*n
    pairs = case["selected"] + [case["extra_saturated"]]
    assert m == 2*n-1 and len(pairs) == rank+1 == 2*n*n-5*n+2 == case["min_probes"]
    assert (case["rank2"], case["rank3"], case["nullity"]) == (rank, comb(m, 3)-1, 4*n)
    assert case["affine_checks"] == (m+1)*len(pairs)
    trace, dual = trace_basis(n, k, modulus)
    cubes = [power(x, 3, modulus) for x in range(q)]

    def ref(z):
        return trace[mul(dual[z >> n], cubes[z & (q-1)], modulus)]

    def samples(u, v):
        assert type(u) is int and type(v) is int and 0 < u < 1 << m and 0 < v < 1 << m and u != v
        return [ref(z) ^ ref(z ^ u) ^ ref(z ^ v) ^ ref(z ^ u ^ v)
                for z in [0] + [1 << i for i in range(m)]]

    assert set(samples(*case["zero_probe"])) == {0, 1}
    rows, signs, pivots = [], [], {}
    edges = list(combinations(range(2*n), 2))
    for index, (u, v) in enumerate(pairs):
        answers = samples(u, v)
        assert len(set(answers)) == 1, (n, k, index, "unsaturated")
        signs.append(answers[0])
        # Embed the trace-dual hyperplane in the full field. Using all 2n
        # coordinates preserves wedge relations because the embedding splits.
        a = (u & (q-1)) | (dual[u >> n] << n)
        b = (v & (q-1)) | (dual[v >> n] << n)
        row = sum((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) % 2 << t
                  for t, (i, j) in enumerate(edges))
        rows.append(row)
        support = 1 << index
        while row:
            pivot = row.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = (row, support)
                break
            other, mask = pivots[pivot]
            row ^= other
            support ^= mask
        assert bool(row) == (index < rank), (n, k, index, "wrong pivot")
    assert len(pivots) == rank and signs[:-1] == case["signs"]
    indices = [i for i in range(rank+1) if (support >> i) & 1]
    assert indices[-1] == rank
    assert reduce(xor, (rows[i] for i in indices)) == 0
    assert reduce(xor, (signs[i] for i in indices)) == 1
    return dict(n=n, k=k, rank=rank, probes=len(pairs),
                extra_sign_bit=signs[-1], odd_relation=indices)


def coverage(cases):
    covered = {}
    for n in range(7, 13):
        group = [c for c in cases if c["n"] == n]
        assert len(group) == (1 if n % 2 else 3)
        p = group[0]["modulus"]
        cubes = {power(s, 3, p) for s in range(1, 1 << n)}
        seen = set()
        for c in group:
            assert c["modulus"] == p
            orbit = {mul(c["k"], cube, p) for cube in cubes}
            assert seen.isdisjoint(orbit)
            seen.update(orbit)
        assert seen == set(range(1, 1 << n))
        covered[n] = len(seen)
    return covered



def check_lean_inputs(cases, results):
    """Bind each literal Lean row list and its dimension to the release data."""
    source = Path(__file__).with_name("Paper002Milestone01.lean").read_text()
    for case, result in zip(cases, results, strict=True):
        n, k = case["n"], case["k"]
        pairs = case["selected"] + [case["extra_saturated"]]
        signs = case["signs"] + [result["extra_sign_bit"]]
        rows = [f"({pairs[i][0]},{pairs[i][1]},{signs[i]})" for i in result["odd_relation"]]
        lines = [",".join(rows[i:i+5]) for i in range(0, len(rows), 5)]
        name = f"releaseRows_{n}_{k}"
        block = (f"def {name} : List (ℕ × ℕ × ℕ) :=\n  [" + ",\n   ".join(lines) +
                 "]\n\nset_option maxHeartbeats 3000000 in\n" +
                 f"theorem releaseRelation_{n}_{k} : packedRelationCheck {2*n-1} {name}=true :=")
        assert source.count(block) == 1, (n, k, "Lean inputs diverge from archive")

        # Compare the complete signed input, including multiplicities.
        import re
        name = f"rankRows_{n}_{k}"
        assert source.count(f"def {name} :") == 1
        table = source.split(f"def {name} :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
        entries = [tuple(map(int, z)) for z in re.findall(r"\((\d+),(\d+),(\d+)\)", table)]
        assert "".join(table.split()) == "[" + ",".join(f"({a},{b},{s})" for a,b,s in entries) + "]"
        assert len(entries) == comb(2*n - 1, 2)
        observed = sorted(t for t in entries if t[2] != 2)
        assert observed == sorted((a,b,s) for (a,b),s in zip(case["selected"], case["signs"], strict=True))



def check_release_samples(cases, results):
    """Check the hypotheses of releaseSamples in the polynomial-basis field."""
    count = 0
    for case, result in zip(cases, results, strict=True):
        n, k, m, modulus = (case[key] for key in ("n", "k", "m", "modulus"))
        trace, dual = trace_basis(n, k, modulus)
        basis = [1 << i for i in range(n)] + [dual[1 << i] << n for i in range(n-1)]
        assert field["rank"](basis) == m
        # All m directions belong to the m-dimensional observation domain.
        assert all(trace[mul(z >> n, k, modulus)] == 0 for z in basis)

        def decode(word):
            return reduce(xor, (b for i, b in enumerate(basis) if word >> i & 1), 0)

        def reference(z):
            return trace[mul(z >> n, power(z & ((1 << n)-1), 3, modulus), modulus)]

        pairs = case["selected"] + [case["extra_saturated"]]
        signs = case["signs"] + [result["extra_sign_bit"]]
        for index in result["odd_relation"]:
            u, v = map(decode, pairs[index])
            for z in [0] + basis:
                value = reference(z ^ u ^ v) ^ reference(z ^ u) ^ reference(z ^ v) ^ reference(z)
                assert value == signs[index], (n, k, index, z, "decoded reference parity")
                count += 1
    print(f"PASS: {count} decoded reference parities for the Lean sample hypotheses.", file=sys.stderr)


if __name__ == "__main__":
    replay()
    data = (ROOT / CERT).read_bytes()
    cases = json.loads(data)
    assert len(cases) == 12
    report = dict(certificate_sha256=hashlib.sha256(data).hexdigest(),
                  covered_nonzero_parameters=coverage(cases),
                  cases=[check_case(c) for c in cases])
    check_lean_inputs(cases, report["cases"])
    check_release_samples(cases, report["cases"])
    print(json.dumps(report, indent=2))
