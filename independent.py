#!/usr/bin/env python3
"""Independent exact-rational checker for the claimed bound B_inf > 51025/100000.

Argument under test
-------------------
For a normalized locally univalent Bloch function f (f'(0) = 1 and
(1-|z|^2)|f'(z)| <= 1, so g = log f' has g(0) = g'(0) = 0), on every ray
z = r e^{i phi}, with x = r/(1-r) and ell(r) = exp(-2x)/(1-r)^2,

    h(x) = (log|f'(z)| - log ell(r)) / x

is nonnegative and nondecreasing in x.  An archived cover certifies, for each
leaf, an old disk radius b (an Arb ball; its exact lower endpoint is used) for
a disk centred at distance |e| from the origin.  The radius is built from
per-bin lift-length profiles rho_j >= max(b - |e|, 1/2) whose gains over the
baseline sit on radial grids inside [1/10, 7/10].  With a = x(1/10) = 1/9 and
X = x(7/10) = 7/3, if g0 = b - |e| - 1/2 exceeds

    A(s) = int_a^X exp(-2x) (exp(s x) - 1) dx,

then h(X) > s on every ray.  Every lift then gains at least

    J(s) = exp(-(2-s) X)/(2-s) - exp(-2X)/2

beyond radius 7/10.  Because the shifted distance has rho-derivative at least
sqrt(1 - (e/rho)^2) >= 999/1000 for |e| <= 1/50 and rho >= 1/2, the new
radius is at least b + (999/1000) J(s).

What this script checks
-----------------------
1. Rigorous rational enclosures of A(s) and J(s): a closed form, and an
   independent convexity quadrature (midpoint below, trapezoid above), plus a
   floating-point quadrature in the original radial variable r.
2. The case-row thresholds imply the strict target, in exact rationals.
3. The shifted-distance derivative lemma as an exact algebraic identity on
   exact rational samples, and the 999/1000 constant.
4. Floating-point evidence for the ray lemma (h >= 0, h nondecreasing, U > 0)
   on explicit normalized Bloch functions, and its failure outside the class.
5. With an archive: the pinned SHA-256, the cover tree, the per-leaf Arb
   balls, the per-leaf inequalities in exact rationals, the case-row counts,
   the SHA-256 of every source file and the range of every rr.npy grid.
6. Adversarial negative controls: tampered synthetic archives and wrong
   constants must be rejected, and a clean synthetic archive must pass.

Not checked here: the old per-bin profiles, LP duals and Arb enclosures that
produced each archived leaf radius.  This script reads their stated lower
endpoints and nothing more.

Usage
-----
    python3 -I independent.py ARCHIVE.zip
    python3 -I independent.py --archive ARCHIVE.zip --json-out report.json
    python3 -I independent.py --self-test
    python3 -I independent.py --write-synthetic demo.zip   # layout the reader expects

Exit status is 0 only if every check and every negative control behaves.
"""

from __future__ import annotations

import argparse
import ast
import cmath
import decimal
import hashlib
import io
import json
import math
import os
import random
import re
import struct
import sys
import tempfile
import warnings
import zipfile
from collections import Counter
from dataclasses import dataclass, field, replace
from fractions import Fraction as Q
from typing import Callable, Dict, List, Optional, Tuple

# --------------------------------------------------------------------------
# Constants of the claim
# --------------------------------------------------------------------------

TARGET = Q(51025, 100000)
HALF = Q(1, 2)
R_GRID_LO = Q(1, 10)
R_GRID_HI = Q(7, 10)
SHIFT_MAX = Q(1, 50)
DERIV_FACTOR = Q(999, 1000)

PINNED_SHA256 = "e2ddbefbdc299389745c2eb7a3b37c09a3bcd3531ac0ac4f4649909b8a266bbf"
ROOT_PREFIX = "landau-certificate-051/"
MANIFEST_NAME = "landau-cover-split-051-caps.json"
SHARD_TEMPLATE = "split-051-verification/shard051-{}.json"
N_SHARDS = 12
N_NPZ = 776
N_DIRECT = 1095


@dataclass(frozen=True)
class Row:
    """A case row: leaves with b >= b_min and b - |e| >= be_min use gain s."""

    name: str
    s: Q
    b_min: Q
    be_min: Q
    count: int


ROWS = (
    Row("s=0.023", Q(23, 1000), Q(5100305, 10**7), Q(50564, 10**5), 75),
    Row("s=0.0146", Q(146, 10**4), Q(5100521, 10**7), Q(503409, 10**6), 9),
)


def x_of_r(r: Q) -> Q:
    return r / (1 - r)


A_START = x_of_r(R_GRID_LO)  # 1/9
X_END = x_of_r(R_GRID_HI)  # 7/3

# --------------------------------------------------------------------------
# Exact rational interval arithmetic
# --------------------------------------------------------------------------

PREC = 320  # bits kept after each outward rounding


def round_down(q: Q) -> Q:
    return Q((q.numerator << PREC) // q.denominator, 1 << PREC)


def round_up(q: Q) -> Q:
    return Q(-((-q.numerator << PREC) // q.denominator), 1 << PREC)


def exp_bounds(q: Q) -> Tuple[Q, Q]:
    """Rationals lo <= exp(q) <= hi."""
    q = Q(q)
    if q < 0:
        lo, hi = exp_bounds(-q)
        return round_down(1 / hi), round_up(1 / lo)
    halvings = 0
    while q > HALF:
        q /= 2
        halvings += 1
    total, term, n = Q(1), Q(1), 0
    while n < 8 or term > Q(1, 1 << (PREC + 16)):
        n += 1
        term = term * q / n
        total += term
    # For 0 <= q <= 1/2 every term is positive and the tail after term n is
    # at most twice the next term.
    tail = 2 * term * q / (n + 1)
    lo, hi = round_down(total), round_up(total + tail)
    for _ in range(halvings):
        lo, hi = round_down(lo * lo), round_up(hi * hi)
    return lo, hi


def sqrt_bounds(q: Q) -> Tuple[Q, Q]:
    """Rationals lo <= sqrt(q) <= hi for q >= 0."""
    q = Q(q)
    if q < 0:
        raise ValueError("sqrt of a negative number")
    scaled_lo = (q.numerator << (2 * PREC)) // q.denominator
    scaled_hi = -((-q.numerator << (2 * PREC)) // q.denominator)
    lo = math.isqrt(scaled_lo)
    hi = math.isqrt(scaled_hi)
    if hi * hi < scaled_hi:
        hi += 1
    return Q(lo, 1 << PREC), Q(hi, 1 << PREC)


def show(q: Q, digits: int = 14) -> str:
    """Decimal rendering for reports only; never used in a comparison."""
    with decimal.localcontext() as ctx:
        ctx.prec = digits
        return str(decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator))


# --------------------------------------------------------------------------
# The integrals A(s) and J(s)
# --------------------------------------------------------------------------


def gain_integral_closed(s: Q, a: Q = A_START, x_end: Q = X_END) -> Tuple[Q, Q]:
    """Enclosure of int_a^X exp(-2x)(exp(sx)-1) dx from its antiderivative."""
    c = 2 - s
    e1 = exp_bounds(-c * a)
    e2 = exp_bounds(-c * x_end)
    e3 = exp_bounds(-2 * a)
    e4 = exp_bounds(-2 * x_end)
    lo = (e1[0] - e2[1]) / c - (e3[1] - e4[0]) / 2
    hi = (e1[1] - e2[0]) / c - (e3[0] - e4[1]) / 2
    return lo, hi


def outer_gain_closed(s: Q, x_end: Q = X_END) -> Tuple[Q, Q]:
    """Enclosure of int_X^inf exp(-2x)(exp(sx)-1) dx from its antiderivative."""
    c = 2 - s
    e2 = exp_bounds(-c * x_end)
    e4 = exp_bounds(-2 * x_end)
    return e2[0] / c - e4[1] / 2, e2[1] / c - e4[0] / 2


def convex_exp_integral(c: Q, u: Q, v: Q, cells: int) -> Tuple[Q, Q]:
    """Enclosure of int_u^v exp(-c t) dt for c > 0.

    The integrand is convex, so the midpoint rule is a lower bound and the
    trapezoid rule an upper bound.  Nodes come from a geometric progression
    with outward rounding.
    """
    h = (v - u) / cells
    step_lo, step_hi = exp_bounds(-c * h)
    _, node_hi = exp_bounds(-c * u)
    mid_lo, _ = exp_bounds(-c * (u + h / 2))
    trap_hi = node_hi / 2
    mids = Q(0)
    for i in range(cells):
        mids += mid_lo
        mid_lo = round_down(mid_lo * step_lo)
        node_hi = round_up(node_hi * step_hi)
        trap_hi += node_hi if i < cells - 1 else node_hi / 2
    return round_down(h * mids), round_up(h * trap_hi)


def gain_integral_quadrature(s: Q, a: Q = A_START, x_end: Q = X_END, cells: int = 4096) -> Tuple[Q, Q]:
    first = convex_exp_integral(2 - s, a, x_end, cells)
    second = convex_exp_integral(Q(2), a, x_end, cells)
    return first[0] - second[1], first[1] - second[0]


def outer_gain_quadrature(s: Q, x_end: Q = X_END, span: int = 24, cells: int = 1 << 15) -> Tuple[Q, Q]:
    first = convex_exp_integral(2 - s, x_end, x_end + span, cells)
    second = convex_exp_integral(Q(2), x_end, x_end + span, cells)
    tail1_hi = exp_bounds(-(2 - s) * (x_end + span))[1] / (2 - s)
    tail2_hi = exp_bounds(-2 * (x_end + span))[1] / 2
    return first[0] - second[1] - tail2_hi, first[1] + tail1_hi - second[0]


def simpson(fn: Callable[[float], float], lo: float, hi: float, n: int) -> float:
    if n % 2:
        n += 1
    h = (hi - lo) / n
    total = fn(lo) + fn(hi)
    for i in range(1, n):
        total += (4 if i % 2 else 2) * fn(lo + i * h)
    return total * h / 3


def ell_float(r: float) -> float:
    x = r / (1 - r)
    return math.exp(-2 * x) / (1 - r) ** 2


def radial_gain_float(s: float, r_lo: float, r_hi: float) -> float:
    """Float quadrature of int ell(r)(exp(s x(r)) - 1) dr in the variable r."""

    def integrand(r: float) -> float:
        if r >= 1:
            return 0.0
        x = r / (1 - r)
        if x > 700:
            return 0.0
        return ell_float(r) * math.expm1(s * x)

    return simpson(integrand, r_lo, r_hi, 200000)


@dataclass(frozen=True)
class Gain:
    s: Q
    a_lo: Q
    a_hi: Q
    j_lo: Q
    j_hi: Q


_GAIN_CACHE: Dict[Q, Gain] = {}


def gain_constants(s: Q) -> Gain:
    if s not in _GAIN_CACHE:
        a_lo, a_hi = gain_integral_closed(s)
        j_lo, j_hi = outer_gain_closed(s)
        _GAIN_CACHE[s] = Gain(s, a_lo, a_hi, j_lo, j_hi)
    return _GAIN_CACHE[s]


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------

PASS, FAIL, SKIP, INFO = "PASS", "FAIL", "SKIP", "INFO"


class CheckError(Exception):
    """A defect in the checked data; the message says what and where."""


@dataclass
class Report:
    items: List[Tuple[str, str, str]] = field(default_factory=list)
    quiet: bool = False

    def add(self, name: str, status: str, detail: str) -> None:
        self.items.append((name, status, detail))
        if not self.quiet:
            print(f"  [{status}] {name}: {detail}")

    def check(self, name: str, ok: bool, detail: str) -> bool:
        self.add(name, PASS if ok else FAIL, detail)
        return ok

    def failed(self) -> set:
        return {name for name, status, _ in self.items if status == FAIL}

    def statuses(self, name: str) -> List[str]:
        return [status for n, status, _ in self.items if n == name]

    @property
    def ok(self) -> bool:
        return not self.failed()


# --------------------------------------------------------------------------
# Part 1: exact certificate arithmetic for the rows
# --------------------------------------------------------------------------


def check_exp_enclosures(report: Report) -> None:
    """Compare exp_bounds with the decimal module's correctly rounded exp."""
    points = [Q(0), A_START, X_END, -2 * X_END, -2 * A_START, Q(-13839, 3000), Q(7, 1000), Q(-45)]
    rng = random.Random(20261203)
    # Rounding is to a fixed 2^-PREC grid, so the test stays in the range the
    # certificate uses (|q| <= 60, values far above 2^-PREC).
    points += [Q(rng.randint(-60000, 60000), rng.randint(1000, 9999)) for _ in range(40)]
    worst = Q(0)
    bad = []
    for q in points:
        lo, hi = exp_bounds(q)
        ref = decimal_exp(q)
        slack = ref * Q(1, 10**100)
        if not (lo <= ref + slack and ref - slack <= hi):
            bad.append(q)
        worst = max(worst, (hi - lo) / ref)
    report.check(
        "exp-enclosure",
        not bad and worst < Q(1, 10**60),
        f"{len(points) - len(bad)}/{len(points)} enclosures contain a 110-digit decimal exp; "
        f"worst relative width {float(worst):.1e} (certificate margins are above 1e-7)",
    )


def decimal_exp(q: Q) -> Q:
    with decimal.localcontext() as ctx:
        ctx.prec = 110
        value = (decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator)).exp()
    return Q(value)


def check_gain_constants(report: Report) -> None:
    report.check(
        "grid-endpoints",
        A_START == Q(1, 9) and X_END == Q(7, 3),
        f"a = x(1/10) = {A_START}, X = x(7/10) = {X_END}",
    )
    for row in ROWS:
        g = gain_constants(row.s)
        q_a = gain_integral_quadrature(row.s)
        q_j = outer_gain_quadrature(row.s)
        overlap_a = max(g.a_lo, q_a[0]) <= min(g.a_hi, q_a[1])
        overlap_j = max(g.j_lo, q_j[0]) <= min(g.j_hi, q_j[1])
        report.check(
            f"A({show(row.s, 4)})",
            overlap_a and q_a[1] - q_a[0] < Q(1, 10**6) and g.a_hi - g.a_lo < Q(1, 10**60),
            f"closed form [{show(g.a_lo, 16)}, {show(g.a_hi, 16)}]; convexity quadrature "
            f"[{show(q_a[0], 12)}, {show(q_a[1], 12)}]",
        )
        report.check(
            f"J({show(row.s, 4)})",
            overlap_j and q_j[1] - q_j[0] < Q(1, 10**7) and g.j_hi - g.j_lo < Q(1, 10**60),
            f"closed form [{show(g.j_lo, 16)}, {show(g.j_hi, 16)}]; convexity quadrature "
            f"[{show(q_j[0], 12)}, {show(q_j[1], 12)}]",
        )
        fa = radial_gain_float(float(row.s), 0.1, 0.7)
        fj = radial_gain_float(float(row.s), 0.7, 1.0)
        report.check(
            f"radial-variable({show(row.s, 4)})",
            abs(fa - float(g.a_lo)) < 1e-9 and abs(fj - float(g.j_lo)) < 1e-9,
            f"float Simpson in r over [0.1,0.7] gives {fa:.12g}, over [0.7,1) gives {fj:.12g} "
            "(checks ell dr = exp(-2x) dx and the endpoints)",
        )
        # Row sufficiency in exact rationals.
        g0_min = row.be_min - HALF
        new_min = row.b_min + DERIV_FACTOR * g.j_lo
        report.check(
            f"row {row.name} hypothesis",
            g0_min > g.a_hi,
            f"b-e-1/2 >= {show(g0_min, 10)} > A <= {show(g.a_hi, 14)}; slack {show(g0_min - g.a_hi, 6)}",
        )
        report.check(
            f"row {row.name} target",
            new_min > TARGET,
            f"b + 0.999 J >= {show(new_min, 14)} > {show(TARGET, 6)}; slack {show(new_min - TARGET, 6)}",
        )
        report.check(
            f"row {row.name} shift",
            TARGET - row.be_min <= SHIFT_MAX and row.be_min >= HALF,
            f"a non-direct leaf in this row has |e| <= b - (b-|e|) <= {show(TARGET - row.be_min, 8)} <= 1/50 "
            f"and rho >= b-|e| >= {show(row.be_min, 8)} >= 1/2",
        )


def distance_sq(rho: Q, e: Q, cos_bound: Q) -> Q:
    return rho * rho + e * e - 2 * rho * e * cos_bound


def check_distance_lemma(report: Report) -> None:
    """d/drho sqrt(rho^2+e^2-2 rho e S) >= sqrt(1-(e/rho)^2), exactly."""
    rng = random.Random(7)
    identity_ok = True
    positivity_ok = True
    for _ in range(3000):
        rho = Q(rng.randint(500, 3000), 1000) + Q(rng.randint(0, 999), 10**7)
        e = Q(rng.randint(0, 2000), 10**5)
        cos_bound = Q(rng.randint(-10**6, 10**6), 10**6)
        lhs = (rho - e * cos_bound) ** 2 - (1 - (e / rho) ** 2) * distance_sq(rho, e, cos_bound)
        identity_ok &= lhs == e * e * (cos_bound - e / rho) ** 2
        positivity_ok &= rho - e * cos_bound > 0
        identity_ok &= (rho + e) ** 2 - distance_sq(rho, e, cos_bound) == 2 * rho * e * (1 + cos_bound)
    report.check(
        "distance-derivative identity",
        identity_ok and positivity_ok,
        "(rho-eS)^2 - (1-(e/rho)^2)(rho^2+e^2-2rho e S) = e^2 (S-e/rho)^2 and "
        "(rho+e)^2 - d^2 = 2 rho e (1+S) on 3000 exact samples",
    )
    worst = 1 - (SHIFT_MAX / HALF) ** 2
    report.check(
        "distance-derivative constant",
        worst > DERIV_FACTOR**2,
        f"1-(e/rho)^2 >= {worst} > (999/1000)^2 = {DERIV_FACTOR**2} for |e| <= 1/50, rho >= 1/2",
    )
    j = gain_constants(ROWS[1].s).j_lo
    ok = True
    for _ in range(400):
        rho = HALF + Q(rng.randint(0, 2000), 10**4)
        e = Q(rng.randint(0, 2000), 10**5)
        cos_bound = e / rho if rng.random() < 0.5 else Q(rng.randint(-1000, 1000), 1000)
        ok &= mean_value_gain(rho, e, cos_bound, j) >= DERIV_FACTOR * j
    report.check(
        "distance mean-value samples",
        ok,
        "sqrt(d(rho+J)) - sqrt(d(rho)) >= 0.999 J on 400 exact samples with |e| <= 1/50",
    )


def mean_value_gain(rho: Q, e: Q, cos_bound: Q, j: Q) -> Q:
    new_lo, _ = sqrt_bounds(distance_sq(rho + j, e, cos_bound))
    _, old_hi = sqrt_bounds(distance_sq(rho, e, cos_bound))
    return new_lo - old_hi


# --------------------------------------------------------------------------
# Part 2: floating-point evidence for the ray lemma
# --------------------------------------------------------------------------

LogDerivative = Callable[[complex], complex]


def g_extremal(eta: complex) -> LogDerivative:
    """log f' for f'(z) = exp(-2 eta z/(1 - eta z)) / (1 - eta z)^2."""

    def g(z: complex) -> complex:
        u = eta * z
        return -2 * u / (1 - u) - 2 * cmath.log(1 - u)

    return g


def g_quadratic(c: complex) -> LogDerivative:
    return lambda z: c * z * z


def g_log_square(eta: complex) -> LogDerivative:
    return lambda z: -cmath.log(1 - eta * z * z)


def g_mixture(parts: List[Tuple[float, LogDerivative]]) -> LogDerivative:
    return lambda z: sum(w * g(z) for w, g in parts)


def ray_lemma_defects(g: LogDerivative, rays: List[float]) -> Tuple[float, float, float, float]:
    """Return (Bloch excess, -min h, max drop of h, -min (U - log(1+2Re w)))."""
    bloch = -math.inf
    for i in range(1, 200):
        rho = i / 200
        for k in range(48):
            z = rho * cmath.exp(1j * (2 * math.pi * k / 48 + 0.1))
            bloch = max(bloch, math.log1p(-rho * rho) + g(z).real)
    xs = [10 ** (-3 + 4.6 * i / 299) for i in range(300)]
    min_h, max_drop = math.inf, 0.0
    for phi in rays:
        rot = cmath.exp(1j * phi)
        prev = None
        for x in xs:
            r = x / (1 + x)
            h = (g(r * rot).real + 2 * x - 2 * math.log1p(x)) / x
            min_h = min(min_h, h)
            if prev is not None:
                max_drop = max(max_drop, prev - h)
            prev = h
    rng = random.Random(11)
    u_gap = math.inf
    for _ in range(2000):
        w = complex(rng.uniform(1e-3, 6), rng.uniform(-6, 6))
        phi = rng.uniform(0, 2 * math.pi)
        z = cmath.exp(1j * phi) * w / (1 + w)
        u_val = 2 * math.log(abs(1 + w)) - g(z).real
        u_gap = min(u_gap, u_val - math.log1p(2 * w.real))
    return bloch, -min_h, max_drop, -u_gap


def check_conformal_identities(report: Report) -> None:
    rng = random.Random(5)
    worst = 0.0
    inside = True
    for _ in range(5000):
        w = complex(rng.uniform(0, 8), rng.uniform(-8, 8))
        z = cmath.exp(1j * rng.uniform(0, 7)) * w / (1 + w)
        inside &= abs(z) < 1
        worst = max(worst, abs((1 - abs(z) ** 2) - (1 + 2 * w.real) / abs(1 + w) ** 2))
    x = 2.5
    r = x / (1 + x)
    real_axis = abs(r / (1 - r) - x) < 1e-12 and abs(ell_float(r) - math.exp(-2 * x) * (1 + x) ** 2) < 1e-12
    report.check(
        "half-plane map",
        inside and worst < 1e-12 and real_axis,
        f"z = e^(i phi) w/(1+w) maps Re w > 0 into the disk; 1-|z|^2 = (1+2Re w)/|1+w|^2 "
        f"(max error {worst:.1e}); on real w, |z| = r with x = r/(1-r)",
    )


IN_CLASS: List[Tuple[str, LogDerivative, List[float]]] = [
    ("f(z)=z", lambda z: 0j, [0.0]),
    ("extremal eta=1", g_extremal(1), [0.0]),
    ("extremal eta=e^{2i}", g_extremal(cmath.exp(2j)), [-2.0]),
    ("1/(1-z^2)", g_log_square(1), [0.0]),
    ("exp(0.9 e^{0.7i} z^2)", g_quadratic(0.9 * cmath.exp(0.7j)), []),
    (
        "mixture of extremals and z^2",
        g_mixture(
            [
                (0.4, g_extremal(cmath.exp(0.3j))),
                (0.3, g_extremal(cmath.exp(2.5j))),
                (0.2, g_quadratic(-0.8)),
                (0.1, g_log_square(cmath.exp(1.1j))),
            ]
        ),
        [],
    ),
]

OUT_OF_CLASS: List[Tuple[str, LogDerivative]] = [
    ("g = z/2 (g'(0) != 0)", lambda z: z / 2),
    ("g = 1.25 * extremal (norm > 1)", lambda z: 1.25 * g_extremal(1)(z)),
]


def check_ray_lemma(report: Report) -> None:
    rays = [2 * math.pi * k / 24 for k in range(24)]
    for name, g, extra in IN_CLASS:
        bloch, neg_h, drop, u_neg = ray_lemma_defects(g, rays + extra)
        report.check(
            f"ray lemma [{name}]",
            bloch <= 1e-12 and neg_h <= 1e-9 and drop <= 1e-9 and u_neg <= 1e-9,
            f"max log((1-|z|^2)|f'|) = {bloch:.1e}, min h = {-neg_h:.1e}, "
            f"max decrease of h = {drop:.1e}, min U - log(1+2Re w) = {-u_neg:.1e}",
        )


# --------------------------------------------------------------------------
# Part 3: archive reading
# --------------------------------------------------------------------------

DEC = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?"
DEC_RE = re.compile(r"\s*(" + DEC + r")\s*\Z")
DEC_PARTS = re.compile(r"([+-]?)(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?\Z")
BALL_RE = re.compile(r"\s*\[\s*(" + DEC + r")?\s*(?:\+/-\s*(" + DEC + r"))?\s*\]\s*\Z")
PATH_RE = re.compile(r"root[LR]*\Z")
HEX64_RE = re.compile(r"[0-9a-fA-F]{64}\Z")
FILE_RE = re.compile(r"[^\s]*\.[A-Za-z][A-Za-z0-9]{0,7}\Z")
PATH_FIELDS = ("path", "relative_path", "relpath", "file", "filename", "name")
BALL_FIELDS = ("radius", "disk_radius", "b", "value", "enclosure", "result", "lower")


def parse_decimal(text: object, what: str) -> Q:
    """Exact value of a decimal literal (string, JSON number or integer)."""
    if isinstance(text, bool):
        raise CheckError(f"{what}: boolean where a decimal is expected")
    if isinstance(text, int):
        return Q(text)
    if isinstance(text, Q):
        return text
    if not isinstance(text, str):
        raise CheckError(f"{what}: {type(text).__name__} where a decimal is expected")
    m = DEC_RE.match(text)
    if not m:
        raise CheckError(f"{what}: {text!r} is not a decimal literal")
    sign, whole, frac, exp = DEC_PARTS.match(m.group(1)).groups()
    frac = frac or ""
    value = Q(int((whole or "") + frac or "0")) * Q(10) ** (int(exp or 0) - len(frac))
    return -value if sign == "-" else value


def parse_ball(text: str, what: str) -> Tuple[Q, Q]:
    """Exact [lower, upper] of an Arb ball '[mid +/- rad]' (or an exact decimal)."""
    m = BALL_RE.match(text)
    if m and (m.group(1) or m.group(2)):
        mid = parse_decimal(m.group(1), what) if m.group(1) else Q(0)
        rad = parse_decimal(m.group(2), what) if m.group(2) else Q(0)
    elif DEC_RE.match(text):
        mid, rad = parse_decimal(text, what), Q(0)
    else:
        raise CheckError(f"{what}: {text!r} is not an Arb ball")
    if rad < 0:
        raise CheckError(f"{what}: negative radius in {text!r}")
    return mid - rad, mid + rad


def is_ball_text(value: object) -> bool:
    return isinstance(value, str) and bool(BALL_RE.match(value)) and "[" in value and value.strip() != "[]"


def _unique_keys(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise CheckError(f"duplicate JSON key {key!r}")
        out[key] = value
    return out


def _reject_constant(name):
    raise CheckError(f"non-finite JSON constant {name}")


def load_json(data: bytes, what: str):
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise CheckError(f"{what}: not UTF-8") from exc
    try:
        return json.loads(text, object_pairs_hook=_unique_keys, parse_float=Q, parse_constant=_reject_constant)
    except CheckError as exc:
        raise CheckError(f"{what}: {exc}") from exc
    except ValueError as exc:
        raise CheckError(f"{what}: invalid JSON ({exc})") from exc


def parse_shift(value: object, path: str) -> Tuple[Q, str]:
    """Upper bound for |shift| and its text. Accepts a decimal or [re, im]."""
    if isinstance(value, list):
        if len(value) != 2:
            raise CheckError(f"leaf {path}: shift list must be [re, im]")
        re_part = parse_decimal(value[0], f"leaf {path} shift")
        im_part = parse_decimal(value[1], f"leaf {path} shift")
        return sqrt_bounds(re_part * re_part + im_part * im_part)[1], json.dumps([str(v) for v in value])
    return abs(parse_decimal(value, f"leaf {path} shift")), str(value)


@dataclass
class Tree:
    leaves: Dict[str, Q]  # path -> upper bound of |shift|
    shift_text: Dict[str, str]
    internal: set
    node_keys: Counter
    pointer: str


def find_tree(doc) -> Tuple[str, dict]:
    found = []
    stack = [("", doc)]
    while stack:
        pointer, obj = stack.pop()
        if isinstance(obj, dict):
            if obj.get("kind") in ("split", "leaf"):
                found.append((pointer or "/", obj))
                continue
            for key, value in obj.items():
                stack.append((f"{pointer}/{key}", value))
        elif isinstance(obj, list):
            for i, value in enumerate(obj):
                stack.append((f"{pointer}/{i}", value))
    if len(found) != 1:
        raise CheckError(f"expected one cover tree in the manifest, found {len(found)} at {[p for p, _ in found][:5]}")
    return found[0]


def walk_tree(doc) -> Tree:
    pointer, root = find_tree(doc)
    leaves: Dict[str, Q] = {}
    texts: Dict[str, str] = {}
    internal = set()
    node_keys: Counter = Counter()
    stack = [("root", root)]
    while stack:
        path, node = stack.pop()
        if len(path) > 400:
            raise CheckError(f"tree path {path[:20]}... is implausibly deep")
        if not isinstance(node, dict):
            raise CheckError(f"tree node {path}: not an object")
        node_keys[tuple(sorted(node))] += 1
        if "path" in node and node["path"] not in (path, path[len("root") :]):
            raise CheckError(f"tree node {path}: its path field says {node['path']!r}")
        kind = node.get("kind")
        if kind == "split":
            for side, suffix in (("left", "L"), ("right", "R")):
                if side not in node:
                    raise CheckError(f"split node {path}: missing {side!r}")
                stack.append((path + suffix, node[side]))
            internal.add(path)
        elif kind == "leaf":
            if "left" in node or "right" in node:
                raise CheckError(f"leaf {path}: has children")
            if "shift" not in node:
                raise CheckError(f"leaf {path}: no shift")
            leaves[path], texts[path] = parse_shift(node["shift"], path)
        else:
            raise CheckError(f"tree node {path}: kind {kind!r} is neither 'split' nor 'leaf'")
    return Tree(leaves, texts, internal, node_keys, pointer)


def pick_ball(obj: dict, where: str, leaf_field: Optional[str]) -> Optional[str]:
    if leaf_field is not None:
        value = obj.get(leaf_field)
        if value is None:
            return None
        if not isinstance(value, str):
            raise CheckError(f"{where}: field {leaf_field!r} is not a string")
        return value
    balls = [(k, v) for k, v in obj.items() if is_ball_text(v)]
    if not balls:
        return None
    if len(balls) == 1:
        return balls[0][1]
    for name in BALL_FIELDS:
        for key, value in balls:
            if key == name:
                return value
    raise CheckError(f"{where}: several Arb balls {sorted(k for k, _ in balls)}; pass --leaf-field")


def extract_leaf_results(doc, what: str, leaf_field: Optional[str], into: Dict[str, str], modes: Counter) -> None:
    def add(path: str, text: str, mode: str) -> None:
        modes[mode] += 1
        if path in into and into[path] != text:
            raise CheckError(f"{what}: conflicting results for {path}: {into[path]!r} and {text!r}")
        if path in into:
            modes["duplicate identical result"] += 1
        into[path] = text

    stack = [doc]
    while stack:
        obj = stack.pop()
        if isinstance(obj, dict):
            path_field = obj.get("path")
            if isinstance(path_field, str) and PATH_RE.match(path_field):
                rest = {k: v for k, v in obj.items() if k != "path"}
                text = pick_ball(rest, f"{what} {path_field}", leaf_field)
                if text is None:
                    modes["object with path but no ball (ignored)"] += 1
                else:
                    add(path_field, text, "object with path field")
                continue
            for key, value in obj.items():
                if isinstance(key, str) and PATH_RE.match(key):
                    if isinstance(value, str):
                        add(key, value, "path -> string")
                    elif isinstance(value, dict):
                        text = pick_ball(value, f"{what} {key}", leaf_field)
                        if text is None:
                            modes["path -> object without ball (ignored)"] += 1
                        else:
                            add(key, text, "path -> object")
                    else:
                        raise CheckError(f"{what}: result for {key} is a {type(value).__name__}")
                elif isinstance(value, (dict, list)):
                    stack.append(value)
        elif isinstance(obj, list):
            stack.extend(obj)


def find_file_entries(doc) -> Tuple[List[Tuple[str, str, str]], List[str]]:
    """(pointer, relative path, sha256) for every hashed file the manifest names."""
    entries: List[Tuple[str, str, str]] = []
    loose: List[str] = []
    stack = [("", doc)]
    while stack:
        pointer, obj = stack.pop()
        if isinstance(obj, dict):
            hashes = [(k, v) for k, v in obj.items() if isinstance(v, str) and HEX64_RE.match(v)]
            mapped = [(k, v) for k, v in hashes if FILE_RE.match(k) and not HEX64_RE.match(k)]
            for key, value in mapped:
                entries.append((f"{pointer}/{key}", key, value.lower()))
            own = [(k, v) for k, v in hashes if (k, v) not in mapped]
            if own:
                if len(own) > 1:
                    named = [(k, v) for k, v in own if "sha256" in k.lower()]
                    if len(named) != 1:
                        raise CheckError(f"manifest {pointer or '/'}: several hashes {sorted(k for k, _ in own)}")
                    own = named
                paths = [(k, v) for k, v in obj.items() if isinstance(v, str) and FILE_RE.match(v) and not HEX64_RE.match(v)]
                if len(paths) > 1:
                    preferred = [(k, v) for name in PATH_FIELDS for k, v in paths if k == name]
                    if not preferred:
                        raise CheckError(f"manifest {pointer or '/'}: several file names {sorted(k for k, _ in paths)}")
                    paths = preferred[:1]
                if paths:
                    entries.append((pointer or "/", paths[0][1], own[0][1].lower()))
                else:
                    loose.append(f"{pointer or '/'}:{own[0][0]}")
            for key, value in obj.items():
                if isinstance(value, (dict, list)):
                    stack.append((f"{pointer}/{key}", value))
        elif isinstance(obj, list):
            for i, value in enumerate(obj):
                stack.append((f"{pointer}/{i}", value))
    return entries, loose


def check_relative_path(rel: str) -> None:
    parts = rel.split("/")
    if not rel or rel.startswith("/") or "\\" in rel or any(p in ("", ".", "..") for p in parts):
        raise CheckError(f"unsafe or malformed relative path {rel!r}")


def resolve_member(rel: str, names: set, bases: List[str]) -> str:
    while rel.startswith("./"):
        rel = rel[2:]
    check_relative_path(rel)
    candidates = []
    for base in bases + [""]:
        name = base + rel
        if name not in candidates:
            candidates.append(name)
    present = [c for c in candidates if c in names]
    if not present:
        raise CheckError(f"{rel!r} is not in the archive")
    if len(present) > 1:
        raise CheckError(f"{rel!r} resolves to several members {present}")
    return present[0]


def find_named_member(names: set, prefix: str, rel: str) -> str:
    exact = prefix + rel
    if exact in names:
        return exact
    tail = "/" + rel.split("/")[-1]
    matches = sorted(n for n in names if n.startswith(prefix) and n.endswith(tail))
    if len(matches) != 1:
        raise CheckError(f"{exact} not found ({len(matches)} members end with {tail!r})")
    return matches[0]


def parse_npy_f8_vector(data: bytes, what: str) -> Tuple[float, ...]:
    if len(data) < 10 or data[:6] != b"\x93NUMPY":
        raise CheckError(f"{what}: not an .npy file")
    major = data[6]
    if major == 1:
        (hlen,), start = struct.unpack_from("<H", data, 8), 10
    elif major in (2, 3):
        if len(data) < 12:
            raise CheckError(f"{what}: truncated header")
        (hlen,), start = struct.unpack_from("<I", data, 8), 12
    else:
        raise CheckError(f"{what}: unknown .npy version {major}")
    if hlen > 1 << 16 or start + hlen > len(data):
        raise CheckError(f"{what}: bad header length {hlen}")
    raw = data[start : start + hlen]
    try:
        meta = ast.literal_eval(raw.decode("utf-8" if major == 3 else "latin-1"))
    except (ValueError, SyntaxError, UnicodeDecodeError) as exc:
        raise CheckError(f"{what}: unreadable header") from exc
    if not isinstance(meta, dict) or set(meta) != {"descr", "fortran_order", "shape"}:
        raise CheckError(f"{what}: header keys {sorted(meta) if isinstance(meta, dict) else meta!r}")
    if meta["descr"] != "<f8":
        raise CheckError(f"{what}: dtype {meta['descr']!r}, expected '<f8' (little-endian float64)")
    if meta["fortran_order"] is not False:
        raise CheckError(f"{what}: fortran_order is {meta['fortran_order']!r}")
    shape = meta["shape"]
    if not (isinstance(shape, tuple) and len(shape) == 1 and isinstance(shape[0], int) and shape[0] >= 1):
        raise CheckError(f"{what}: shape {shape!r} is not a nonempty 1-d shape")
    body = data[start + hlen :]
    if len(body) != 8 * shape[0]:
        raise CheckError(f"{what}: {len(body)} data bytes for {shape[0]} float64 values")
    values = struct.unpack(f"<{shape[0]}d", body)
    for v in values:
        if not math.isfinite(v):
            raise CheckError(f"{what}: non-finite value {v!r}")
    return values


@dataclass
class GridStats:
    files: int = 0
    values: int = 0
    lo: Optional[float] = None
    hi: Optional[float] = None
    lo_file: str = ""
    hi_file: str = ""
    unsorted: List[str] = field(default_factory=list)
    out_of_range: List[str] = field(default_factory=list)


def check_npz_grid(blob: bytes, name: str, stats: GridStats) -> None:
    try:
        with zipfile.ZipFile(io.BytesIO(blob)) as inner:
            inner_names = inner.namelist()
            if inner_names.count("rr.npy") != 1:
                raise CheckError(f"{name}: has {inner_names.count('rr.npy')} rr.npy members")
            data = inner.read("rr.npy")
    except (zipfile.BadZipFile, zipfile.LargeZipFile, OSError, EOFError) as exc:
        raise CheckError(f"{name}: not a readable NPZ ({exc})") from exc
    values = parse_npy_f8_vector(data, f"{name}:rr.npy")
    lo, hi = min(values), max(values)
    # Float comparisons between finite doubles are exact; the bounds are
    # compared with 1/10 and 7/10 as exact rationals.
    stats.files += 1
    stats.values += len(values)
    if stats.lo is None or lo < stats.lo:
        stats.lo, stats.lo_file = lo, name
    if stats.hi is None or hi > stats.hi:
        stats.hi, stats.hi_file = hi, name
    if any(b <= a for a, b in zip(values, values[1:])):
        stats.unsorted.append(name)
    if Q(lo) < R_GRID_LO or Q(hi) > R_GRID_HI:
        stats.out_of_range.append(f"{name} [{lo!r}, {hi!r}]")


@dataclass
class Config:
    expected_sha256: Optional[str] = PINNED_SHA256
    prefix: str = ROOT_PREFIX
    manifest: str = MANIFEST_NAME
    shard_template: str = SHARD_TEMPLATE
    n_shards: int = N_SHARDS
    n_npz: int = N_NPZ
    n_direct: int = N_DIRECT
    rows: Tuple[Row, ...] = ROWS
    leaf_field: Optional[str] = None


def file_sha256(path: str) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 23), b""):
            digest.update(chunk)
    return digest.hexdigest()


def evaluate_leaf(b: Q, e: Q, rows: Tuple[Row, ...]) -> Tuple[Optional[str], Q, Optional[Q]]:
    """(case, new lower bound, hypothesis slack g0 - A) or (None, b, None)."""
    if b > TARGET:
        return "direct", b, None
    best: Tuple[Optional[str], Q, Optional[Q]] = (None, b, None)
    for row in rows:
        g = gain_constants(row.s)
        g0 = b - e - HALF
        if e > SHIFT_MAX or b - e < HALF or g0 <= g.a_hi:
            continue
        new = b + DERIV_FACTOR * g.j_lo
        if new > TARGET and (best[0] is None or new > best[1]):
            best = (row.name, new, g0 - g.a_hi)
    return best


def stated_row(b: Q, e: Q, rows: Tuple[Row, ...]) -> str:
    if b > TARGET:
        return "direct"
    for row in rows:
        if b >= row.b_min and b - e >= row.be_min:
            return row.name
    return "none"


def check_archive(path: str, cfg: Config, report: Report) -> dict:
    summary: dict = {}
    actual = file_sha256(path)
    summary["archive_sha256"] = actual
    if cfg.expected_sha256 is None:
        report.add("archive-sha256", SKIP, f"not compared with a pin; archive SHA-256 is {actual}")
    else:
        report.check("archive-sha256", actual == cfg.expected_sha256.lower(), f"{actual} vs pinned {cfg.expected_sha256}")
    try:
        zf = zipfile.ZipFile(path)
    except (zipfile.BadZipFile, OSError) as exc:
        report.check("zip", False, f"cannot open archive: {exc}")
        return summary
    with zf:
        all_names = zf.namelist()
        dupes = sorted(n for n, c in Counter(all_names).items() if c > 1)
        report.check("zip-members", not dupes, f"{len(all_names)} members, duplicate names: {dupes[:5]}")
        names = set(all_names)

        # Manifest and tree.
        try:
            manifest_name = find_named_member(names, cfg.prefix, cfg.manifest)
            manifest = load_json(zf.read(manifest_name), manifest_name)
            report.check("manifest", True, f"read {manifest_name}")
        except CheckError as exc:
            report.check("manifest", False, str(exc))
            return summary
        manifest_dir = manifest_name.rsplit("/", 1)[0] + "/" if "/" in manifest_name else ""
        try:
            tree = walk_tree(manifest)
            report.check(
                "tree",
                True,
                f"tree at {tree.pointer}: {len(tree.internal)} split nodes, {len(tree.leaves)} leaves, "
                f"node key sets {dict((','.join(k), c) for k, c in tree.node_keys.items())}",
            )
        except CheckError as exc:
            report.check("tree", False, str(exc))
            tree = None

        # Leaf results from the shards.
        results: Dict[str, str] = {}
        modes: Counter = Counter()
        shard_ok = True
        for i in range(cfg.n_shards):
            rel = cfg.shard_template.format(i)
            try:
                shard_name = find_named_member(names, cfg.prefix, rel)
                extract_leaf_results(load_json(zf.read(shard_name), shard_name), shard_name, cfg.leaf_field, results, modes)
            except CheckError as exc:
                shard_ok = False
                report.check("shards", False, str(exc))
        extra_shards = sorted(
            n
            for n in names
            if re.search(r"shard051-\d+\.json\Z", n) and not any(n.endswith(cfg.shard_template.format(i)) for i in range(cfg.n_shards))
        )
        if shard_ok:
            report.check("shards", True, f"{cfg.n_shards} shards, {len(results)} results, modes {dict(modes)}")
        if extra_shards:
            report.add("shards", INFO, f"shard-like members outside the {cfg.n_shards} named: {extra_shards[:5]}")

        if tree is not None and shard_ok:
            check_leaves(tree, results, cfg, report, summary)
        else:
            report.check("leaf-bounds", False, "skipped: tree or shards unreadable")

        check_sources(zf, names, manifest, [cfg.prefix, manifest_dir], cfg, report, summary)
    return summary


def check_leaves(tree: Tree, results: Dict[str, str], cfg: Config, report: Report, summary: dict) -> None:
    missing = sorted(set(tree.leaves) - set(results))
    unknown = sorted(set(results) - set(tree.leaves) - tree.internal)
    internal_hits = sorted(set(results) & tree.internal)
    report.check(
        "leaf-results",
        not missing and not unknown,
        f"{len(tree.leaves)} leaves; missing results {len(missing)} {missing[:3]}; "
        f"results for paths not in the tree {len(unknown)} {unknown[:3]}",
    )
    if internal_hits:
        report.add("leaf-results", INFO, f"{len(internal_hits)} results for split nodes are ignored, e.g. {internal_hits[:3]}")
    balls: Dict[str, Tuple[Q, Q]] = {}
    parse_errors = []
    for path in tree.leaves:
        if path in results:
            try:
                balls[path] = parse_ball(results[path], f"result {path}")
            except CheckError as exc:
                parse_errors.append(str(exc))
    report.check("leaf-balls", not parse_errors, f"{len(balls)} balls parsed; errors {parse_errors[:3]}")

    failures = []
    cases: Counter = Counter()
    stated: Counter = Counter()
    min_slack: Optional[Q] = None
    min_hyp: Optional[Q] = None
    worst_leaf = ""
    max_shift = Q(0)
    for path in sorted(balls):
        b = balls[path][0]
        e = tree.leaves[path]
        case, new, hyp = evaluate_leaf(b, e, cfg.rows)
        stated[stated_row(b, e, cfg.rows)] += 1
        if case is None:
            failures.append(f"{path} b>={show(b, 10)} |e|<={show(e, 8)}")
            continue
        cases[case] += 1
        if case != "direct":
            max_shift = max(max_shift, e)
        slack = new - TARGET
        if min_slack is None or slack < min_slack:
            min_slack, worst_leaf = slack, path
        if hyp is not None and (min_hyp is None or hyp < min_hyp):
            min_hyp = hyp
    all_leaves_ok = not failures and not missing and not parse_errors and len(balls) == len(tree.leaves)
    report.check(
        "leaf-bounds",
        all_leaves_ok,
        f"cases {dict(cases)}; failing leaves {len(failures)} {failures[:3]}; "
        f"min new bound - target = {show(min_slack, 8) if min_slack is not None else 'n/a'} at {worst_leaf}; "
        f"min g0 - A = {show(min_hyp, 8) if min_hyp is not None else 'n/a'}; max |e| on gain leaves {show(max_shift, 8)}",
    )
    expected = Counter({"direct": cfg.n_direct, **{row.name: row.count for row in cfg.rows}})
    report.check(
        "case-counts",
        stated == expected,
        f"stated rows {dict(stated)} vs expected {dict(expected)}",
    )
    summary["leaves"] = len(tree.leaves)
    summary["cases"] = dict(cases)
    summary["stated_rows"] = dict(stated)
    summary["min_slack"] = str(min_slack) if min_slack is not None else None
    summary["min_slack_decimal"] = show(min_slack, 12) if min_slack is not None else None
    summary["worst_leaf"] = worst_leaf


def check_sources(zf: zipfile.ZipFile, names: set, manifest, bases: List[str], cfg: Config, report: Report, summary: dict) -> None:
    try:
        entries, loose = find_file_entries(manifest)
    except CheckError as exc:
        report.check("source-list", False, str(exc))
        return
    by_path: Dict[str, str] = {}
    conflicts = []
    for _, rel, sha in entries:
        if rel in by_path and by_path[rel] != sha:
            conflicts.append(rel)
        by_path[rel] = sha
    npz = sorted(rel for rel in by_path if rel.lower().endswith(".npz"))
    top_keys = Counter(ptr.split("/")[1] if ptr.count("/") >= 1 and ptr != "/" else "/" for ptr, _, _ in entries)
    report.check(
        "source-list",
        not conflicts,
        f"{len(entries)} hashed entries ({len(by_path)} distinct paths, by top-level key {dict(top_keys)}); "
        f"conflicting hashes {conflicts[:3]}; hashes without a file name {loose[:3]}",
    )
    report.check("source-count", len(npz) == cfg.n_npz, f"{len(npz)} NPZ files named in the manifest, expected {cfg.n_npz}")
    bad_sha, bad_read = [], []
    stats = GridStats()
    for rel in sorted(by_path):
        try:
            member = resolve_member(rel, names, bases)
            blob = zf.read(member)
        except (CheckError, KeyError, zipfile.BadZipFile, OSError) as exc:
            bad_read.append(str(exc))
            continue
        if hashlib.sha256(blob).hexdigest() != by_path[rel]:
            bad_sha.append(rel)
            continue
        if rel.lower().endswith(".npz"):
            try:
                check_npz_grid(blob, rel, stats)
            except CheckError as exc:
                bad_read.append(str(exc))
    report.check("source-sha256", not bad_sha, f"{len(by_path) - len(bad_sha) - len(bad_read)} files match; mismatches {bad_sha[:3]}")
    report.check(
        "source-grids",
        not bad_read and not stats.out_of_range and stats.files == len(npz) and stats.files > 0,
        f"{stats.files} rr.npy grids, {stats.values} values, range [{stats.lo!r} in {stats.lo_file}, "
        f"{stats.hi!r} in {stats.hi_file}] within [1/10, 7/10]; out of range {stats.out_of_range[:3]}; "
        f"unreadable {bad_read[:3]}",
    )
    if stats.unsorted:
        report.add("source-grids", INFO, f"{len(stats.unsorted)} grids are not strictly increasing, e.g. {stats.unsorted[:3]}")
    summary["npz_files"] = stats.files
    summary["grid_min"] = repr(stats.lo)
    summary["grid_max"] = repr(stats.hi)


# --------------------------------------------------------------------------
# Part 4: negative controls
# --------------------------------------------------------------------------


def npy_bytes(values, descr: str = "<f8", shape=None, trailing: bytes = b"") -> bytes:
    shape = (len(values),) if shape is None else shape
    header = "{'descr': %r, 'fortran_order': False, 'shape': %r, }" % (descr, shape)
    header += " " * (63 - (10 + len(header)) % 64) + "\n"
    code = {"<f8": "<%dd", ">f8": ">%dd", "<f4": "<%df"}[descr]
    body = struct.pack(code % len(values), *values)
    return b"\x93NUMPY\x01\x00" + struct.pack("<H", len(header)) + header.encode("latin-1") + body + trailing


def npz_bytes(members: Dict[str, bytes]) -> bytes:
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        for name, data in members.items():
            z.writestr(name, data)
    return buf.getvalue()


def grid_values(i: int) -> List[float]:
    start = 0.1 + 0.001 * (i % 50)
    return [start + k * (0.6 - 0.001 * (i % 50)) / 15 for k in range(15)] + [0.7]


@dataclass
class Synthetic:
    """A small archive in the layout the claim describes."""

    leaves: Dict[str, Tuple[str, str]]  # path -> (shift text, ball text)
    npz: Dict[str, bytes]
    hash_override: Dict[str, str] = field(default_factory=dict)
    drop_from_manifest: List[str] = field(default_factory=list)
    drop_shards: List[int] = field(default_factory=list)
    extra_results: Dict[int, Dict[str, str]] = field(default_factory=dict)
    extra_members: List[Tuple[str, bytes]] = field(default_factory=list)
    tree_edit: Optional[Callable[[dict], None]] = None
    manifest_text_edit: Optional[Callable[[str], str]] = None
    path_edit: Dict[str, str] = field(default_factory=dict)
    omit_results: List[str] = field(default_factory=list)


def tree_paths(n_leaves: int) -> List[str]:
    paths = ["root"]
    while len(paths) < n_leaves:
        p = paths.pop(0)
        paths += [p + "L", p + "R"]
    return sorted(paths)


def base_synthetic() -> Synthetic:
    paths = tree_paths(N_DIRECT + sum(r.count for r in ROWS))
    leaves: Dict[str, Tuple[str, str]] = {}
    kinds = ["direct"] * N_DIRECT + ["B"] * ROWS[0].count + ["C"] * ROWS[1].count
    for path, kind in zip(paths, kinds):
        if kind == "direct":
            leaves[path] = ("0.01", "[0.5104 +/- 1.0e-6]")
        elif kind == "B":  # b = 0.5100305, b - e = 0.50564
            leaves[path] = ("0.0043905", "[0.5100306 +/- 1e-7]")
        else:  # b = 0.5100521, b - e = 0.503409
            leaves[path] = ("-0.0066431", "[5.100522e-1 +/- 1.0e-7]")
    npz = {"sources/root.npz": npz_bytes({"rr.npy": npy_bytes([0.1, 0.4, 0.7]), "other.npy": npy_bytes([5.0, -3.0])})}
    for i in range(N_NPZ - 1):
        npz[f"sources/grid-{i:04d}.npz"] = npz_bytes({"rr.npy": npy_bytes(grid_values(i))})
    return Synthetic(leaves, npz)


def build_tree(paths: set, leaves: Dict[str, Tuple[str, str]], path: str = "root") -> dict:
    if path in leaves:
        return {"kind": "leaf", "path": path, "shift": leaves[path][0]}
    return {
        "kind": "split",
        "path": path,
        "left": build_tree(paths, leaves, path + "L"),
        "right": build_tree(paths, leaves, path + "R"),
    }


def write_synthetic(syn: Synthetic, out_path: str) -> str:
    tree = build_tree(set(syn.leaves), syn.leaves)
    if syn.tree_edit:
        syn.tree_edit(tree)
    hashes = {rel: hashlib.sha256(blob).hexdigest() for rel, blob in syn.npz.items()}
    hashes.update(syn.hash_override)
    listed = [rel for rel in sorted(syn.npz) if rel not in syn.drop_from_manifest]
    manifest = {
        "description": "synthetic control archive",
        "tree": tree,
        "root": {"path": syn.path_edit.get("sources/root.npz", "sources/root.npz"), "sha256": hashes["sources/root.npz"]},
        "sources": [
            {"path": syn.path_edit.get(rel, rel), "sha256": hashes[rel]} for rel in listed if rel != "sources/root.npz"
        ],
    }
    text = json.dumps(manifest, indent=1)
    if syn.manifest_text_edit:
        text = syn.manifest_text_edit(text)
    with warnings.catch_warnings(), zipfile.ZipFile(out_path, "w", zipfile.ZIP_STORED) as z:
        warnings.simplefilter("ignore")  # one control writes a duplicate member on purpose
        z.writestr(ROOT_PREFIX + MANIFEST_NAME, text)
        for i in range(N_SHARDS):
            if i in syn.drop_shards:
                continue
            chunk = {
                p: ball
                for p, (_, ball) in syn.leaves.items()
                if int(hashlib.sha256(p.encode()).hexdigest(), 16) % N_SHARDS == i and p not in syn.omit_results
            }
            chunk.update(syn.extra_results.get(i, {}))
            doc = {"leaves": chunk} if i % 2 == 0 else chunk
            z.writestr(ROOT_PREFIX + SHARD_TEMPLATE.format(i), json.dumps(doc))
        for rel, blob in syn.npz.items():
            z.writestr(ROOT_PREFIX + rel, blob)
        for name, blob in syn.extra_members:
            z.writestr(name, blob)
    return file_sha256(out_path)


def first_leaf(syn: Synthetic, ball_prefix: str) -> str:
    return next(p for p, (_, ball) in sorted(syn.leaves.items()) if ball.startswith(ball_prefix))


def mutate_leaf(path_prefix: str, shift: str, ball: str) -> Callable[[Synthetic], None]:
    def edit(syn: Synthetic) -> None:
        syn.leaves[first_leaf(syn, path_prefix)] = (shift, ball)

    return edit


def mutate_grid(values=None, **kwargs) -> Callable[[Synthetic], None]:
    def edit(syn: Synthetic) -> None:
        syn.npz["sources/grid-0007.npz"] = npz_bytes({"rr.npy": npy_bytes(values or grid_values(7), **kwargs)})

    return edit


def row_c_hypothesis_fails(syn: Synthetic) -> None:
    # b - |e| - 1/2 equals a rational below A(0.0146): the strict test must fail.
    a_lo = gain_constants(ROWS[1].s).a_lo
    b = Q(5100521, 10**7)
    g0 = Q(math.floor(a_lo * 10**9), 10**9)
    e = b - HALF - g0
    syn.leaves[first_leaf(syn, "[5.100522e-1")] = (show(e, 30), "[5.100522e-1 +/- 1.0e-7]")


def row_c_target_fails(syn: Synthetic) -> None:
    # b + 0.999 J(0.0146) falls just short of the target.
    j_hi = gain_constants(ROWS[1].s).j_hi
    b = Q(math.floor((TARGET - DERIV_FACTOR * j_hi) * 10**10) - 1, 10**10)
    syn.leaves[first_leaf(syn, "[5.100522e-1")] = ("0.005", f"[{show(b, 20)} +/- 0]")


def tamper_npz(syn: Synthetic) -> None:
    good = hashlib.sha256(syn.npz["sources/grid-0003.npz"]).hexdigest()
    syn.npz["sources/grid-0003.npz"] = npz_bytes({"rr.npy": npy_bytes([0.2, 0.75])})
    syn.hash_override["sources/grid-0003.npz"] = good


def drop_split_right(tree: dict) -> None:
    tree["left"].pop("right")


def leaf_without_shift(tree: dict) -> None:
    node = tree
    while node["kind"] == "split":
        node = node["left"]
    node.pop("shift")


def wrong_node_path(tree: dict) -> None:
    tree["right"]["path"] = "rootL"


def duplicate_member(syn: Synthetic) -> None:
    syn.extra_members.append((ROOT_PREFIX + "sources/grid-0001.npz", syn.npz["sources/grid-0001.npz"]))


ARCHIVE_CONTROLS: List[Tuple[str, Callable[[Synthetic], None], str, Optional[str]]] = [
    # (name, mutation, check that must fail, pin override)
    ("archive hash differs from the pin", lambda s: None, "archive-sha256", "0" * 64),
    ("mid above target but lower endpoint below", mutate_leaf("[0.5104", "0.01", "[0.51026 +/- 0.00002]"), "leaf-bounds", None),
    ("lower endpoint equal to target", mutate_leaf("[0.5104", "0.019", "[0.51026 +/- 0.00001]"), "leaf-bounds", None),
    ("negative shift used with its sign", mutate_leaf("[0.5100306", "-0.03", "[0.5100306 +/- 1e-7]"), "leaf-bounds", None),
    ("row s=0.0146 with g0 not above A", row_c_hypothesis_fails, "leaf-bounds", None),
    ("row s=0.0146 with gain short of target", row_c_target_fails, "leaf-bounds", None),
    ("row leaf promoted to direct", mutate_leaf("[0.5100306", "0.0043905", "[0.5104 +/- 1.0e-6]"), "case-counts", None),
    ("negative ball radius", mutate_leaf("[0.5104", "0.01", "[0.5104 +/- -1e-6]"), "leaf-balls", None),
    ("NaN ball", mutate_leaf("[0.5104", "0.01", "[nan +/- 1]"), "leaf-balls", None),
    ("leaf result missing", lambda s: s.omit_results.append(first_leaf(s, "[0.5104")), "leaf-results", None),
    ("result for a path outside the tree", lambda s: s.extra_results.setdefault(3, {}).update({"rootLLLLLLLLLLLLLLLLLLLLLL": "[0.6 +/- 0]"}), "leaf-results", None),
    ("conflicting duplicate result", lambda s: s.extra_results.setdefault(5, {}).update({first_leaf(s, "[0.5104"): "[0.6 +/- 0]"}), "shards", None),
    ("shard file missing", lambda s: s.drop_shards.append(11), "shards", None),
    ("split node without right child", lambda s: setattr(s, "tree_edit", drop_split_right), "tree", None),
    ("leaf without shift", lambda s: setattr(s, "tree_edit", leaf_without_shift), "tree", None),
    ("node path field disagrees", lambda s: setattr(s, "tree_edit", wrong_node_path), "tree", None),
    ("duplicate JSON key in manifest", lambda s: setattr(s, "manifest_text_edit", lambda t: t.replace("{", '{"tree": null, ', 1)), "manifest", None),
    ("grid value just above 7/10", mutate_grid([0.2, 0.5, math.nextafter(0.7, 1.0)]), "source-grids", None),
    ("grid value just below 1/10", mutate_grid([math.nextafter(0.1, 0.0), 0.5]), "source-grids", None),
    ("grid reaching 3/4", mutate_grid([0.2, 0.75]), "source-grids", None),
    ("big-endian grid", mutate_grid(descr=">f8"), "source-grids", None),
    ("float32 grid", mutate_grid(descr="<f4"), "source-grids", None),
    ("two-dimensional grid", mutate_grid([0.2, 0.3, 0.4, 0.5], shape=(2, 2)), "source-grids", None),
    ("NaN in grid", mutate_grid([0.2, float("nan")]), "source-grids", None),
    ("trailing bytes after grid", mutate_grid(trailing=b"\0" * 8), "source-grids", None),
    ("NPZ without rr.npy", lambda s: s.npz.__setitem__("sources/grid-0009.npz", npz_bytes({"r.npy": npy_bytes([0.2])})), "source-grids", None),
    ("NPZ altered after hashing", tamper_npz, "source-sha256", None),
    ("one source left out of the manifest", lambda s: s.drop_from_manifest.append("sources/grid-0004.npz"), "source-count", None),
    ("path traversal in the manifest", lambda s: s.path_edit.__setitem__("sources/grid-0005.npz", "../sources/grid-0005.npz"), "source-grids", None),
    ("duplicate member name in the zip", duplicate_member, "zip-members", None),
]


def run_archive_controls(report: Report) -> None:
    base = base_synthetic()
    with tempfile.TemporaryDirectory() as tmp:
        target = os.path.join(tmp, "control.zip")
        sha = write_synthetic(base, target)
        quiet = Report(quiet=True)
        check_archive(target, replace(Config(), expected_sha256=sha), quiet)
        report.check(
            "control: clean synthetic archive passes",
            quiet.ok and "leaf-bounds" in {n for n, s, _ in quiet.items if s == PASS},
            "all archive checks pass" if quiet.ok else f"unexpected failures {sorted(quiet.failed())}: "
            + "; ".join(d for n, s, d in quiet.items if s == FAIL)[:600],
        )
        for name, mutation, must_fail, pin in ARCHIVE_CONTROLS:
            syn = base_synthetic()
            mutation(syn)
            sha = write_synthetic(syn, target)
            quiet = Report(quiet=True)
            try:
                check_archive(target, replace(Config(), expected_sha256=pin or sha), quiet)
                failed = quiet.failed()
                crash = ""
            except Exception as exc:  # a crash is not a rejection
                failed, crash = set(), f"crashed: {exc!r}"
            report.check(
                f"control: {name}",
                must_fail in failed,
                f"rejected by {sorted(failed)}" if must_fail in failed else f"NOT rejected by {must_fail}; failed {sorted(failed)} {crash}",
            )


def run_analytic_controls(report: Report) -> None:
    # Strictness and the use of upper bounds: g0 equal to a rational below A.
    g = gain_constants(ROWS[1].s)
    report.check(
        "control: g0 equal to lower end of A is rejected",
        not (g.a_lo > g.a_hi),
        "the hypothesis test g0 > A_hi fails when g0 = A_lo",
    )
    # The lower grid limit 1/10 is load-bearing for the s=0.0146 row.
    origin_lo, _ = gain_integral_closed(ROWS[1].s, a=Q(0))
    report.check(
        "control: gain support starting at r=0 breaks row s=0.0146",
        ROWS[1].be_min - HALF <= origin_lo,
        f"A over [0, 7/3] >= {show(origin_lo, 10)} >= b-e-1/2 = {show(ROWS[1].be_min - HALF, 10)}",
    )
    # A grid reaching r = 3/4 moves X and breaks the s=0.0146 row.
    x_wide = x_of_r(Q(3, 4))
    a_wide = gain_integral_closed(ROWS[1].s, x_end=x_wide)[0]
    j_wide = outer_gain_closed(ROWS[1].s, x_end=x_wide)[1]
    broken = ROWS[1].be_min - HALF <= a_wide or ROWS[1].b_min + DERIV_FACTOR * j_wide <= TARGET
    report.check(
        "control: gain support reaching r=3/4 breaks row s=0.0146",
        broken,
        f"X = 3: A >= {show(a_wide, 8)}, J <= {show(j_wide, 8)}",
    )
    # Derivative constant fails for a larger shift.
    big = Q(3, 100)
    report.check(
        "control: shift 3/100 breaks the 0.999 derivative constant",
        not (1 - (big / HALF) ** 2 > DERIV_FACTOR**2),
        f"1-(e/rho)^2 = {1 - (big / HALF) ** 2} <= {DERIV_FACTOR**2}",
    )
    shortfall = mean_value_gain(HALF, Q(1, 10), Q(1, 5), g.j_lo)
    report.check(
        "control: shift 1/10 breaks the mean-value gain",
        shortfall < DERIV_FACTOR * g.j_lo,
        f"gain {show(shortfall / g.j_lo, 6)} J < 0.999 J at rho=1/2, e=1/10, S=e/rho",
    )
    # A broken exp enclosure (Taylor partial sum, no tail) is caught.
    q = X_END
    partial = sum(q**k / math.factorial(k) for k in range(6))
    ref = decimal_exp(q)
    report.check(
        "control: exp enclosure without a tail bound is caught",
        partial < ref,
        f"partial sum {show(partial, 8)} < exp(7/3) = {show(ref, 12)}",
    )
    # The ray-lemma test detects functions outside the class.
    rays = [2 * math.pi * k / 24 for k in range(24)]
    for name, gfun in OUT_OF_CLASS:
        bloch, neg_h, drop, u_neg = ray_lemma_defects(gfun, rays)
        report.check(
            f"control: ray lemma detects {name}",
            bloch > 1e-6 and (neg_h > 1e-6 or drop > 1e-6) and u_neg > 1e-6,
            f"max log((1-|z|^2)|f'|) = {bloch:.2e}, min h = {-neg_h:.2e}, max decrease {drop:.2e}, "
            f"min U - log(1+2Re w) = {-u_neg:.2e}",
        )
    # Harnack monotonicity: positive harmonic functions pass, a non-positive one fails.
    xs = [10 ** (-3 + 5 * i / 199) for i in range(200)]
    positives = {
        "Re sqrt(w)": lambda w: cmath.sqrt(w).real,
        "pi/2 + arg w": lambda w: math.pi / 2 + cmath.phase(w),
        "-log|w/(1+w)|": lambda w: -math.log(abs(w / (1 + w))),
    }
    ok = all(all(u(complex(b)) / b <= u(complex(a)) / a + 1e-12 for a, b in zip(xs, xs[1:])) for u in positives.values())
    report.check("Harnack: U(x)/x nonincreasing for positive harmonic U", ok, ", ".join(positives))
    bad = lambda w: 1 + (w * w).real  # harmonic but not positive on Re w > 0
    increasing = any(bad(complex(b)) / b > bad(complex(a)) / a + 1e-9 for a, b in zip(xs, xs[1:]))
    report.check("control: Harnack test detects non-positive U = 1 + Re w^2", increasing, "U(x)/x increases for x > 1")


# --------------------------------------------------------------------------
# Entry point
# --------------------------------------------------------------------------


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Independent checker for B_inf > 0.51025.")
    parser.add_argument("archive_pos", nargs="?", metavar="ARCHIVE", help="pinned certificate zip")
    parser.add_argument("--archive", help="pinned certificate zip")
    parser.add_argument("--expected-sha256", default=PINNED_SHA256, help="pin for the archive SHA-256")
    parser.add_argument("--skip-archive-sha256", action="store_true", help="do not compare with the pin")
    parser.add_argument("--leaf-field", help="field holding the Arb ball when a shard result is an object")
    parser.add_argument("--self-test", action="store_true", help="run analytic checks and negative controls only")
    parser.add_argument("--no-controls", action="store_true", help="skip the synthetic archive controls")
    parser.add_argument("--json-out", help="write a JSON summary here")
    parser.add_argument("--write-synthetic", metavar="ZIP", help="write the clean synthetic control archive and exit")
    args = parser.parse_args(argv)
    if args.write_synthetic:
        print(f"synthetic archive SHA-256 {write_synthetic(base_synthetic(), args.write_synthetic)}")
        return 0
    archive = args.archive or args.archive_pos
    if args.archive and args.archive_pos and args.archive != args.archive_pos:
        parser.error("give the archive once")
    if not archive and not args.self_test:
        parser.error("give an archive, or --self-test")

    report = Report()
    print("Analytic constants (exact rationals)")
    check_exp_enclosures(report)
    check_gain_constants(report)
    check_distance_lemma(report)
    print("Ray lemma (floating-point evidence)")
    check_conformal_identities(report)
    check_ray_lemma(report)
    print("Negative controls")
    run_analytic_controls(report)
    if not args.no_controls:
        run_archive_controls(report)
    summary: dict = {}
    if archive:
        print(f"Archive {os.path.basename(archive)}")
        cfg = Config(
            expected_sha256=None if args.skip_archive_sha256 else args.expected_sha256,
            leaf_field=args.leaf_field,
        )
        summary = check_archive(archive, cfg, report)

    failed = sorted(report.failed())
    pinned = archive and not args.skip_archive_sha256
    if failed:
        verdict = "FAIL: " + ", ".join(failed)
    elif archive:
        verdict = "PASS (pinned archive)" if pinned else "PASS (archive not compared with the pin)"
    else:
        verdict = "PASS (self-test only; no archive checked)"
    print(f"RESULT: {verdict}")
    if args.json_out:
        with open(args.json_out, "w") as fh:
            json.dump(
                {
                    "result": verdict,
                    "summary": summary,
                    "checks": [{"name": n, "status": s, "detail": d} for n, s, d in report.items],
                },
                fh,
                indent=1,
            )
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
