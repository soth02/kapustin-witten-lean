"""Verify the charge-two polynomial matrix inequalities using exact integers.

Inputs are the power coefficients shipped with the project. Bernstein matrices
and their positivity are computed here without using the stored proof flags,
Bernstein tables, or pivot lists. Requires only the Python standard library.
"""

from functools import cache, reduce
import json
from math import comb, factorial, gcd
from pathlib import Path
import re


LEAN = Path(__file__).resolve().parent.parent / "lean"


def literal(filename, name):
    source = (LEAN / filename).read_text(encoding="utf-8")
    match = re.search(rf"\bdef {name}\s*:[^:=]+:=[\s]*", source)
    if match is None:
        raise ValueError(f"Missing data for {name} in {filename}")
    value, _ = json.JSONDecoder().raw_decode(source[match.end():])
    return value


def decode(n):
    if not isinstance(n, int) or n < 0:
        raise ValueError("Invalid encoded integer")
    return n // 2 if n % 2 == 0 else -(n // 2) - 1


@cache
def conversion(degree, cells, cell):
    # For z=(cell+t)/cells, convert z^i to the normalized Bernstein
    # basis of degree N. Use the same positive integer scale for every
    # entry and coefficient, namely cells^N * N!.
    scale = factorial(degree)
    return [[cells**(degree-i) * sum(
        comb(i, j) * cell**(i-j) * comb(k, j) * (scale // comb(degree, j))
        for j in range(min(i, k)+1)
    ) for i in range(degree+1)] for k in range(degree+1)]


def check_psd(matrix):
    if any(x != matrix[j][i] for i, row in enumerate(matrix) for j, x in enumerate(row)):
        raise ValueError("Asymmetric Bernstein coefficient")
    while matrix:
        pivot, row = matrix[0][0], matrix[0][1:]
        if pivot < 0 or (pivot == 0 and any(row)):
            raise ValueError("Bernstein coefficient fails positive semidefiniteness")
        tail = [line[1:] for line in matrix[1:]]
        if pivot > 0 and tail:
            tail = [[pivot*x - row[i]*row[j] for j, x in enumerate(line)]
                    for i, line in enumerate(tail)]
            common = reduce(gcd, (abs(x) for line in tail for x in line), 0)
            if common > 1:
                tail = [[x//common for x in line] for line in tail]
        matrix = tail


def certify(raw, degree, cells):
    size = len(raw)
    if not size or any(len(row) != size for row in raw):
        raise ValueError("Polynomial block is not square")
    polynomials = []
    for row in raw:
        for encoded in row:
            if len(encoded) > degree+1:
                raise ValueError("Unexpected polynomial degree")
            polynomials.append(tuple(map(decode, encoded)))
    if any(polynomials[i*size+j] != polynomials[j*size+i]
           for i in range(size) for j in range(size)):
        raise ValueError("Polynomial block is not symmetric")
    unique = set(polynomials)
    for cell in range(cells):
        for weights in conversion(degree, cells, cell):
            values = {p: sum(x*w for x, w in zip(p, weights)) for p in unique}
            entries = [values[p] for p in polynomials]
            check_psd([entries[i:i+size] for i in range(0, size*size, size)])
    return cells*(degree+1)


def tail_blocks():
    full = literal("D016Q.lean", "Q016")
    groups = literal("D016Q.lean", "blk016")
    if sorted(i for group in groups for i in group) != list(range(48)):
        raise ValueError("Tail blocks do not partition the physical coordinates")
    if len(full) != 48 or any(len(row) != 48 for row in full):
        raise ValueError("Unexpected full tail matrix size")
    for group in groups:
        for i in group:
            if any(any(full[i][j]) for j in range(48) if j not in group):
                raise ValueError("Nonzero off-block tail coefficient")
    return [[[full[i][j] for j in group] for i in group] for group in groups]


def main():
    families = [
        ("zero mode", 22, 12, [literal(f"DZBg{g}P.lean", f"P_zbg{g}") for g in range(8)]),
        ("unit modes", 48, 8, [literal(f"D557g{g}P.lean", f"P_g{g}") for g in range(8)]),
        ("absolute mode two", 16, 4, [literal(f"D074n2g{g}.lean", f"Q_n2g{g}") for g in range(8)]),
        ("absolute mode three", 16, 1, [literal(f"D074n3g{g}.lean", f"Q_n3g{g}") for g in range(8)]),
        ("tail base", 16, 1, tail_blocks()),
    ]
    for name, degree, cells, blocks in families:
        if sum(len(block) for block in blocks) != 48:
            raise ValueError(f"Unexpected coordinate count in {name}")
        count = sum(certify(block, degree, cells) for block in blocks)
        print(f"{name}: {len(blocks)} polynomial blocks, {count} exact PSD coefficient matrices")


if __name__ == "__main__":
    main()
