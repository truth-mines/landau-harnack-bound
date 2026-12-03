"""Exact finite checks for the Harnack extension of Wikström's disk certificate."""

import argparse
import ast
import hashlib
import io
import json
import re
import struct
import zipfile
from fractions import Fraction as Q

ARCHIVE_SHA256 = "e2ddbefbdc299389745c2eb7a3b37c09a3bcd3531ac0ac4f4649909b8a266bbf"
PREFIX = "landau-certificate-051/"
TARGET = Q(2041, 4000)
INNER, OUTER = Q(1, 9), Q(7, 3)
DERIVATIVE = Q(999, 1000)
# Old shifted radius, fixed-source-ray surplus, and trial Harnack slope.
ROWS = (
    (Q(".5100305"), Q(".00564"), Q(".023")),
    (Q(".5100521"), Q(".003409"), Q(".0146")),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exp_minus(x):
    """Odd and even Taylor polynomials enclose exp(-x) for x >= 0."""
    require(x >= 0, "negative Taylor argument")
    term = total = Q(1)
    for k in range(1, 65):
        term *= -x / k
        total += term
    return total - term * x / 65, total


def integral_bounds(rate, start, end=None):
    """Enclose the integral of exp(-rate*x), allowing an infinite endpoint."""
    left_lo, left_hi = exp_minus(rate * start)
    right_lo, right_hi = (0, 0) if end is None else exp_minus(rate * end)
    return (left_lo - right_hi) / rate, (left_hi - right_lo) / rate


def check_row(radius, surplus, slope, target=TARGET):
    require(0 < slope < 2, "nonintegrable or nonpositive trial slope")
    capacity = (integral_bounds(2 - slope, INNER, OUTER)[1]
                - integral_bounds(Q(2), INNER, OUTER)[0])
    require(capacity < surplus, "inner integral does not force this slope")
    tail = (integral_bounds(2 - slope, OUTER)[0]
            - integral_bounds(Q(2), OUTER)[1])
    guarantee = radius + DERIVATIVE * tail
    require(guarantee > target, "insufficient shifted disk radius")
    return guarantee


def classify(radius, shift):
    require(0 <= shift <= Q(1, 50), "shift outside derivative certificate")
    if radius > TARGET:
        return 0
    for i, (threshold, surplus, _) in enumerate(ROWS, start=1):
        if radius >= threshold and radius - shift - Q(1, 2) >= surplus:
            return i
    raise ValueError("uncovered coefficient leaf")


def manifest_leaves(node, name="root"):
    if node["kind"] == "leaf":
        require(isinstance(node["shift"], str), "expected a decimal shift string")
        yield name, Q(node["shift"])
    else:
        require(node["kind"] == "split", "unknown tree node")
        yield from manifest_leaves(node["left"], name + "L")
        yield from manifest_leaves(node["right"], name + "R")


def grid_values(payload):
    """Read the binary64 radii as exact dyadics from the pinned NPY format."""
    data = io.BytesIO(payload)
    require(data.read(8) == b"\x93NUMPY\x01\x00", "unexpected NPY format")
    size, = struct.unpack("<H", data.read(2))
    header = ast.literal_eval(data.read(size).decode("ascii").strip())
    require(header["descr"] == "<f8" and len(header["shape"]) == 1, "invalid radial array")
    values = [Q.from_float(r) for r, in struct.iter_unpack("<d", data.read())]
    require(len(values) == header["shape"][0] and len(values) >= 2, "invalid grid length")
    return values


def check_grid(grid):
    require(Q(1, 10) <= grid[0] and grid[-1] <= Q(7, 10), "gain outside the supported annulus")
    require(all(a < b for a, b in zip(grid, grid[1:])), "unordered grid")


def lower_endpoint(ball):
    match = re.fullmatch(r"\[([^\s]+) \+/- ([^\s]+)\]", ball)
    require(match is not None, "invalid Arb enclosure")
    center, error = map(Q, match.groups())
    require(error >= 0, "negative error radius")
    return center - error


def read_archive(filename):
    with open(filename, "rb") as file:
        digest = hashlib.file_digest(file, "sha256").hexdigest()
    require(digest == ARCHIVE_SHA256, "unexpected archive digest")
    with zipfile.ZipFile(filename) as archive:
        manifest = json.loads(archive.read(PREFIX + "landau-cover-split-051-caps.json"))
        entries = [manifest["root"], *manifest["sources"]]
        require(len(entries) == 776, "unexpected source count")
        for entry in entries:
            payload = archive.read(PREFIX + entry["source"])
            require(hashlib.sha256(payload).hexdigest() == entry["source_sha256"], "source mismatch")
            with zipfile.ZipFile(io.BytesIO(payload)) as source:
                check_grid(grid_values(source.read("rr.npy")))
        enclosures = {}
        for i in range(12):
            name = f"split-051-verification/shard051-{i}.json"
            shard = json.loads(archive.read(PREFIX + name))
            require(shard["shard"] == f"{i}/12" and shard["dps"] == 80, "unexpected shard")
            require(not enclosures.keys() & shard["leaves"].keys(), "duplicate leaf")
            enclosures.update(shard["leaves"])
    counts = [0, 0, 0]
    for name, shift in manifest_leaves(manifest["tree"]):
        radius = lower_endpoint(enclosures.pop(name))
        counts[classify(radius, shift)] += 1
    require(not enclosures and counts == [1095, 75, 9], "leaf census mismatch")
    return counts


def negative_controls():
    cases = (
        (check_grid, ([Q(".1"), Q(".700001")],)),
        (check_grid, ([Q(".099999"), Q(".7")],)),
        (check_grid, ([Q(".1"), Q(".6"), Q(".5")],)),
        (classify, (Q(".5100521"), Q(".007"))),
        (classify, (TARGET, Q(".02"))),
        (classify, (Q(".6"), Q(".021"))),
        (lower_endpoint, ("[0.51 +/- -0.01]",)),
        (check_row, (ROWS[1][0], ROWS[1][1], Q(".015"))),
        (check_row, (*ROWS[1], Q(".510251"))),
    )
    for function, args in cases:
        try:
            function(*args)
        except ValueError:
            continue
        raise RuntimeError(f"negative control accepted by {function.__name__}")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", help="path to the original Zenodo ZIP")
    args = parser.parse_args()
    require(DERIVATIVE**2 < 1 - (Q(1, 50) / Q(1, 2))**2, "derivative factor too large")
    for i, row in enumerate(ROWS, start=1):
        bound = check_row(*row)
        print(f"Row {i}: shifted radius > {bound.numerator * 10**12 // bound.denominator}/10^12")
    print(f"{negative_controls()} negative controls passed.")
    if args.archive:
        print("Archive verified: 776 grids. Leaf counts:", *read_archive(args.archive))
    else:
        print("Scalar checks passed. Pass --archive to reproduce the leaf and grid census.")


if __name__ == "__main__":
    main()
