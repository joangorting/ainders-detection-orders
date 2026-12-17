# Detection orders under shared binary coarsening — v1.0.0

**PASS** · 31 pages · 259331 PDF bytes · Tectonic 0.17.0 · 11 pt article with one-inch margins.

## Verification

- TeX and BibTeX reported 0 errors, 0 warnings, 0 undefined citations or references, 0 overfull boxes and 0 underfull boxes.
- All 36 bibliography entries are cited. All 51 labels are referenced, including all 6 numbered tables.
- Python >= 3.10 (`check_paper.py --build`) passed all finite arithmetic checks with the standard library alone:
  - Displayed matrices (`W_10`, `W_6`, `W_5`), printed `W_18` digit array and Table 3 (including the full 48,620-map census), printed `W_20` vectors and all 12 exact laws, `W_10^=`, `W_34`, `W_36`, and all four explicit packing matrices for `5 <= s <= 8` (200 profiles),
  - Recomputed Table 5 bounds for `2 <= s <= 8` and the exclusions at `s = 9, 10` and the real-bound threshold at `s = 11` (`q_11 >= 4100`),
  - Verified equal-diagonal core capacities and moment repair, plus `rho`, `a`, minimal even `L`, and base core capacities (before columns are reserved) on `3 <= s <= 64` and `s = 128, ..., 8192`, and `L < M` and numerical lower brackets at `s = 1024, 2048, 4096, 8192`,
  - Verified all `4^5 = 1024` samples in the `N = 5` finite-sample counterexample,
  - The reference build on macOS arm64 produced the archived PDF. Two isolated Linux x86_64 builds agreed byte for byte with each other. The cross-platform comparison passed with a maximum horizontal shift of approximately 0.35 pt on page 16.
- The frozen RC3 Lean 4.34.1 bundle (byte-identical here) passed `lake --wfail build`, transitive axiom audit (`lean_bundle/AuditAllRC3.lean`), and independent kernel replay via `leanchecker -v --fresh DetectionOrders`. Only `propext`, `Classical.choice`, and `Quot.sound` were permitted (zero `sorry`, zero warnings, zero `native_decide`).
- `lean_bundle/AuditAllRC3.lean` counted **4,281 module entries (4,279 distinct names) in 35 modules** (17 `Rocket` modules and 18 `DetectionOrders` modules).

## Reproduction

```sh
SOURCE_DATE_EPOCH=1797379200 TZ=UTC tectonic --keep-logs main.tex
python3 -I -S -B check_paper.py --build
```

See `README.md` for Lean setup and `SHA256SUMS.txt` for the complete file manifest.

## Key SHA-256 digests

```text
1191185ff3b1479281913dfe7e12a957910229ae9b660454bc666324b9059ce3  main.tex
d453c91c17ead8470a5a872c86e592fceb1d40b5fafb17cd87a6837a7e02e2bc  references.bib
5593b58d3b1a5223658a9c11cd774db3663a1e074243ff9fb30ace0a66cafd4e  main.pdf
4682477e68e4cdbd2da793c2de84781951fb0e2f01c693ca3aa64c06df95e7fc  check_paper.py
199b3982c1f2ec2c9f45752d7aeebaf88de01ad3fddc342ef53bae89855d38f2  lean_bundle/AuditAllRC3.lean
5a119fa45a3324521abf11ee9b00d2d715d9038f1692219bc3e18c0fc2ed7c2c  lean_bundle/DetectionOrders/SecondOrderExact.lean
9370c2b2b046023affdb17044349a968f1cc1b044338399478bfdcc3a76760e4  lean_bundle/DetectionOrders/EqualDiagonalExact.lean
```
