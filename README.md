# Detection orders under shared binary coarsening — Verification Archive (v1.0.0)

Formal Lean 4.34.1 verification bundle, CSV witnesses, and exact arithmetic checker accompanying:

- **Title:** *Detection orders under shared binary coarsening*
- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen)
- **Version:** `v1.0.0` (17 December 2026)
- **Zenodo DOI:** `https://doi.org/10.5281/zenodo.25319812`
- **GitHub Repository:** `https://github.com/joangorting/ainders-detection-orders`

## Main Machine-Verified Results

- Simultaneous realization of all `s(s+1)` detection-order profiles for every `s >= 1`.
- Exact small alphabet minima: `q_1 = 4`, `q_2 = q_2^= = q_2^{all=} = 10`, `q_3 = 18 < 20 = q_3^= = q_3^{all=}`, `q_4 = 34 < 36 = q_4^= = q_4^{all=}`.
- Universal equal-diagonal lower bound: `q_s^= >= 2^{s+1} + 4` for all `s >= 3` (attained at `s = 3`, false at `s = 2` where `q_2^= = 10`).
- Exact unrestricted second-order constant: `q_s = 2^{s+1} + 2^s / (16 pi s) + O(2^s / s^{3/2})`.
- Exact equal-diagonal second-order constant: `u_s = 2^{s+1} + 3 * 2^s / (4 sqrt(pi s)) + O(2^s / s)` for each of `u_s = q_s^=` and `u_s = q_s^{all=}` (the remainders may differ).
- Arithmetic threshold for full blindness under a fixed nonconstant deterministic map with n >= 2: iff `gcd(k_1, ..., k_r) > 1`, with minimum support `2 (q / g)^n`.

Proved on paper, outside the 35 Lean modules: `q_s >= 2^{s+1} + 4` for all `s >= 9` (in particular `q_9 >= 1028`, `q_10 >= 2052`).

## Archive Layout

- `main.tex`, `references.bib`, `main.pdf`, `PAPER_BUILD_SUMMARY.md`: manuscript sources and reference PDF (31 pages).
- `check_paper.py`: exact arithmetic and deterministic-build checker (Python >= 3.10, standard library only).
- `data/`: 18 verified CSV witness files (`W10_eq`, `W18`, `W20`, `W34`, `W36`, and explicit packing matrices `packing_s5..8` with selectors).
- `lean_bundle/`: 35 Lean 4.34.1 modules (`17` Rocket + `18` DetectionOrders; 4,281 module entries / 4,279 distinct names, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only), `AuditAllRC3.lean`, `verify.sh`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `LICENSE`, `verify_out/RC3_LEAN_CENSUS.txt`.
- `LICENSE`: MIT license for code and Lean formalizations (manuscript text and data tables are CC BY 4.0).
- `SHA256SUMS.txt`: SHA-256 manifest covering every file in the archive.

## Reproduction

```bash
# 1. Verify integrity of all files
shasum -a 256 -c SHA256SUMS.txt

# 2. Run exact arithmetic checks (Python >= 3.10). --build also rebuilds the PDF twice with Tectonic 0.17.0 (see below)
python3 -I -S -B check_paper.py --build

# 3. Verify all 35 Lean 4.34.1 modules (fetch prebuilt Mathlib cache first on a fresh machine)
cd lean_bundle
lake exe cache get
./verify.sh
```

## PDF reproducibility

`main.pdf` was built on the reference platform, macOS on arm64, with Tectonic 0.17.0,
`SOURCE_DATE_EPOCH=1797379200` and `TZ=UTC`. `check_paper.py --build` always requires two isolated
builds to be byte-identical to each other and free of TeX diagnostics.

- On the reference platform both builds must also equal `main.pdf` byte for byte.
- On any other platform a byte difference from `main.pdf` is reported, not hidden. The check then requires
  matching content streams, glyphs, fonts and vertical positions, apart from cross-reference offsets, compression and horizontal positioning, and allows horizontal glyph drift below 0.5 pt.

The comparison uses a restricted reader for the horizontal Tectonic page streams in this archive.
Unrecognized changes to text positioning fail the check. `SHA256SUMS.txt` identifies the released `main.pdf` on every platform.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
