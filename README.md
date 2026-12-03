# Lower bound of 0.51025 for Landau's constant

Exact-rational verification software for the strict lower bound

$$
L \ge B_\infty > \frac{2041}{4000} = 0.51025,
$$

where $B_\infty$ is the locally univalent Bloch constant and $L$ is Landau's constant.

## Summary of the proof

For any locally univalent holomorphic function $f$ on the unit disk $\mathbb{D}$ satisfying $f(0) = 0$, $f'(0) = 1$, and $(1 - |z|^2)|f'(z)| \le 1$, write $g = \log f'$ with $g(0) = 0$.
For each source angle $\phi$, the function

$$
U_\phi(w) = 2\log|1 + w| - \operatorname{Re} g\!\left(e^{i\phi}\frac{w}{1 + w}\right)
$$

is harmonic and strictly positive on the right half-plane $\operatorname{Re} w > 0$, because $U_\phi(w) \ge \log(1 + 2\operatorname{Re} w) > 0$.
By the half-plane Harnack inequality, $x \mapsto U_\phi(x)/x$ is nonincreasing on $(0, \infty)$.
Setting $x = r / (1 - r)$ and $\ell(r) = e^{-2x} / (1 - r)^2$, the logarithmic excess rate

$$
h_\phi(x) = \frac{\log|f'(r e^{i\phi})| - \log\ell(r)}{x} = 2 - \frac{U_\phi(x)}{x}
$$

is nondecreasing with $h_\phi(0^+) = 0$.

Every one of the $776$ sources in Frank Wikström's certificate archive ([arXiv:2609.23236v1](https://arxiv.org/abs/2609.23236v1), [Zenodo doi:10.5281/zenodo.22849858](https://doi.org/10.5281/zenodo.22849858), MIT License) places its stored radial grid inside $[1/10, 7/10]$ and falls back to $\ell(r)$ on $[7/10, 1)$.
On each of the $1{,}179$ leaf boxes with certified shifted-disk radius $b$ and shift $\varepsilon \in [0, 1/50]$, every straight source ray satisfies $\int_{1/10}^{7/10} (|f'(r e^{i\phi})| - \ell(r))\,dr \ge b - \varepsilon - 1/2$.
Whenever $b - \varepsilon - 1/2 > A(s) = \int_{1/9}^{7/3} e^{-2x}(e^{sx} - 1)\,dx$, monotonicity forces $h_\phi(7/3) > s$ at every angle $\phi$ and adds $J(s) = \int_{7/3}^\infty e^{-2x}(e^{sx} - 1)\,dx$ to every directional profile, raising the shifted-disk radius to at least $b + (999/1000) J(s)$.

### Leaf partition over Wikström's 1,179-leaf cover

| Group | Leaves | $b \ge b_0$ | $b - \varepsilon - \tfrac{1}{2} \ge g_0$ | $s$ | Shifted radius exceeds |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Direct | 1,095 | `0.510271025880` | — | — | `0.510271025880` |
| Row 1 | 75 | `0.5100305` | `0.00564` | `0.023` | `0.510347120851` |
| Row 2 | 9 | `0.5100521` | `0.003409` | `0.0146` | `0.510250608418` |

The minimum across all $1{,}179$ leaves exceeds $0.5102506 > 2041/4000 = 0.51025$, improving Wikström's baseline enclosure $[0.5100305329006052049176652 \pm 4.18 \times 10^{-26}]$ by more than $2.194 \times 10^{-4}$.

## Repository contents

- `verify.py`: Exact-rational verifier using Python 3 standard library only (degree-64/65 alternating Taylor bounds for $e^{-u}$, archive/source SHA-256 verification, IEEE-754 binary64 dyadic grid inspection, 12-shard leaf census, and 9 negative controls).
- `independent.py`: Independently written exact-rational verifier using 320-bit outward-rounded range-reduced exponentials, midpoint/trapezoid convex quadrature cross-checks, shifted-disk identity tests, floating-point ray-lemma diagnostics, and 39 adversarial negative controls (78 total checks on the pinned archive).
- `test_verify.py`: Unit and synthetic-archive integration test suite exercising both verifiers with no external dependencies.
- `.github/workflows/verify.yml`: Continuous integration workflow running the scalar checks, self-tests, and unit tests on every push, with an optional manual trigger to fetch and verify the full 3.06 GiB Zenodo archive.

## Quick start (no external dependencies, Python 3.11+)

Run the scalar exact-rational checks, independent self-test (including 30 synthetic archive tamper controls), and unit tests:

```sh
python3 verify.py
python3 -I independent.py --self-test
python3 -B -m unittest -v test_verify.py
```

## Full verification against Wikström's pinned Zenodo archive

Wikström's 3.06 GiB archive is not redistributed in this repository.
Download `landau-certificate-051-1.0.0.zip` directly from [doi:10.5281/zenodo.22849858](https://doi.org/10.5281/zenodo.22849858) (MIT License) and verify its SHA-256 digest (`e2ddbefbdc299389745c2eb7a3b37c09a3bcd3531ac0ac4f4649909b8a266bbf`):

```sh
curl -fSL -o landau-certificate-051-1.0.0.zip \
  "https://zenodo.org/records/22849858/files/landau-certificate-051-1.0.0.zip?download=1"
python3 verify.py --archive landau-certificate-051-1.0.0.zip
python3 -I independent.py --archive landau-certificate-051-1.0.0.zip
```

Expected highlights on the pinned archive:

- `verify.py`: `Archive verified: 776 grids. Leaf counts: 1095 75 9`
- `independent.py`: `776 rr.npy grids, 17852 values`, range `[0.1, 0.7]` strictly inside `(1/10, 7/10)` as exact binary64 dyadics, `1179 leaves`, `stated rows {'direct': 1095, 's=0.023': 75, 's=0.0146': 9}`, `RESULT: PASS (pinned archive)`.

## Optional 80-digit Arb replay of upstream LP duals

To spot-check Wikström's archived shard enclosures directly from raw linear programming duals, unpack `landau-certificate-051-1.0.0.zip`, install its pinned `requirements.txt` (`python-flint==0.9.0`, `numpy==2.5.1`, `scipy==1.18.0`), and run from the extracted `landau-certificate-051/` directory:

```sh
checker=certificate-051-checker/certify_landau_box_cover.py
manifest=landau-cover-split-051-caps.json
python3 "$checker" aggregate "$manifest" --dps 80 \
  --shard-logs split-051-verification/shard051-*.json
python3 "$checker" verify "$manifest" --dps 80 --shard 44/1179
python3 "$checker" verify "$manifest" --dps 80 --shard 88/1179
python3 "$checker" verify "$manifest" --dps 80 --shard 98/1179
```

These three shards re-verify the weakest leaf of each partition group: leaf 44 (`rootRLRRLLLRRL`, Row 1 / Wikström minimum), leaf 88 (`rootRRRLLRLR`, direct minimum), and leaf 98 (`rootRRRRRLRLL`, Row 2 / post-Harnack bottleneck).
Omit `--shard` to replay all 1,179 leaves from scratch.

## Trust boundary and licensing

- This repository's verification code and documentation are released under the MIT License (see `LICENSE`).
- The upstream linear programming duals, coefficient cover, and archived 80-digit Arb shard logs come from Frank Wikström's MIT-licensed Zenodo deposit (`doi:10.5281/zenodo.22849858`) and preprint (`arXiv:2609.23236v1`).
- This is a computer-assisted exact-rational and Arb interval-arithmetic certificate proof, not a Lean or proof-assistant formalization.
