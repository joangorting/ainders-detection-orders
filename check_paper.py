#!/usr/bin/env python3
"""Exact finite checks for Detection orders under shared binary coarsening.

The finite checks use Python >= 3.10, its standard library, main.tex and data/.
With --build, Tectonic rebuilds main.tex and references.bib twice in fresh
temporary directories. The two PDFs must be byte-identical. On the reference
platform (macOS arm64) they must also equal main.pdf byte for byte. Elsewhere a
byte difference is reported and only small horizontal glyph drift is accepted.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import zlib

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
TEX = (ROOT / "main.tex").read_text(encoding="utf-8")
FLAT = re.sub(r"\s+", "", TEX)
CELLS = list(product((-1, 1), repeat=2))
INF = None


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def eq(actual, expected, what):
    if actual != expected:
        raise AssertionError(f"{what}: received {actual!r}, expected {expected!r}")


def printed(*expressions):
    for expr in expressions:
        require(re.sub(r"\s+", "", expr) in FLAT, f"Missing or changed formula {expr!r}")


def raw_matrix(name):
    match = re.search(re.escape(name) + r"\s*=\s*\\begin{pmatrix}(.*?)\\end{pmatrix}", TEX, re.S)
    require(match, f"missing matrix {name}")
    return [[int(x) for x in line.split("&")] for line in match[1].strip().split(r"\\")]


def load_csv_matrix(filename):
    with open(DATA / filename, newline="", encoding="utf-8") as handle:
        W = [[int(x) for x in row] for row in csv.reader(handle) if row]
    q = len(W)
    require(q > 0 and all(len(row) == q for row in W), f"non-square CSV {filename}")
    return W


def load_csv_selectors(filename):
    out = {}
    with open(DATA / filename, newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle):
            e_s = row["e"].strip()
            o_s = row["o"].strip()
            e = INF if e_s == "inf" else int(e_s)
            o = INF if o_s == "inf" else int(o_s)
            bits = tuple(int(c) for c in row["bits"].strip())
            out[(e, o)] = bits
    return out


def admissible(W, s):
    q = len(W)
    for i, row in enumerate(W):
        eq((len(row), sum(row)), (q, 0), f"shape/row sum {i}")
        for j, a in enumerate(row):
            require(isinstance(a, int) and abs(a) <= s and W[j][i] == -a,
                    f"skew/bound at {i},{j}")


def from_upper(entries):
    """Independent upper triangles in the specified letter order."""
    q = len(entries) + 1
    W = [[0] * q for _ in range(q)]
    for i, row in enumerate(entries):
        eq(len(row), q-i-1, "upper triangle")
        for j, v in enumerate(row, start=i+1):
            W[i][j], W[j][i] = v, -v
    return W


def hist(W, f, s=2):
    out = [[0] * (2*s+1) for _ in range(4)]
    for a, row in zip(f, W, strict=True):
        low, high = out[2*a:2*a+2]
        for b, w in zip(f, row):
            (high if b else low)[w+s] += 1
    return out


def total(H):
    return [sum(col) for col in zip(*H)]


def subtract(u, v):
    return [a-b for a, b in zip(u, v, strict=True)]


def order(poly):
    # Coefficients after z -> 1 + t. All sums are over integers.
    for j in range(len(poly)):
        if sum(comb(k, j)*poly[k] for k in range(j, len(poly))):
            return j
    return INF


def profile(H):
    # Clear the denominator 4, then project onto the two parities.
    t = total(H)
    e0, e1 = (order(subtract([4*x for x in H[i]], t)) for i in (0, 3))
    e = min((v for v in (e0, e1) if v is not INF), default=INF)
    return e, order(subtract(H[1], H[2]))


def moments(H, j):
    s = len(H[0]) // 2
    return tuple(sum(count*(i-s)**j for i, count in enumerate(row)) for row in H)


def centered4(H, j):
    v = moments(H, j)
    return tuple(4*a-sum(v) for a in v)


def census(W):
    """All maps including complements. Compare multiplicities with raw powers."""
    q = len(W)
    counts = Counter()
    for chosen in combinations(range(q), q//2):
        f = [0]*q
        for i in chosen:
            f[i] = 1
        H = hist(W, f)
        key = profile(H)
        m = [centered4(H, j) for j in range(5)]
        eq(m[:2], [(0,)*4]*2, "zeroth and linear contrasts")
        e = next((j for j in (2, 4) if any(m[j])), INF)
        o = 3 if any(m[3]) else INF
        eq(key, (e, o), f"order vs moments on {chosen}")
        counts[key] += 1
    eq(sum(counts.values()), comb(q, q//2), "number of balanced maps")
    return counts


def check_labels():
    labels = re.findall(r"\\label{([^}]+)}", TEX)
    refs = re.findall(r"\\(?:eq)?ref{([^}]+)}", TEX)
    eq(len(labels), len(set(labels)), "unique labels")
    eq(set(labels), set(refs), "defined and referenced labels")
    tables = re.findall(r"\\begin{table}(.*?)\\end{table}", TEX, re.S)
    eq(len(tables), TEX.count(r"\begin{tabular}"), "numbered tables")
    for table in tables:
        require(re.search(r"\\caption{.*?}\s*\\label{tab:[^}]+}", table, re.S),
                "missing table caption or label")


def read_table(label, *, header=False):
    """Read the rows of a named numerical table, including any subtotal rows."""
    block, = [t for t in re.findall(r"\\begin{table}(.*?)\\end{table}", TEX, re.S)
              if r"\label{tab:" + label + "}" in t]
    start = r"\toprule" if header else r"\midrule"
    body = block.split(start, 1)[1].split(r"\bottomrule", 1)[0]
    return [[c.strip().strip("$") for c in row.split("&")]
            for row in body.replace(r"\midrule", "").split(r"\\") if row.strip()]


def parse_bits(text, n):
    match = re.fullmatch(r"\\bit\{([01]+)\}", text)
    require(match and len(match[1]) == n, f"selector {text}")
    bits = tuple(map(int, match[1]))
    eq(sum(bits), n//2, "balance")
    return bits


def number(x):
    return INF if x == r"\infty" else int(x)


def vector(x):
    return (0,)*4 if x == "0" else tuple(map(int, x.strip("()").split(",")))


def ten():
    W = raw_matrix("W_{10}")
    eq(W, from_upper([
        [-1, 0, 0, 1, 1, -1, -1, 1, 0],
        [2, -1, 0, 1, 1, -1, -1, -2],
        [0, 0, -1, 2, 0, 0, 1],
        [-2, 0, 0, 1, 0, 0],
        [2, -2, 0, -1, 0],
        [1, 1, 1, 0],
        [1, 0, 0],
        [2, -1],
        [2],
    ]), "W10 entries")
    admissible(W, 2)
    counts = census(W)
    data = read_table("ten")
    keys = []
    for label, e, o, M2, M301, M4 in data:
        f = parse_bits(label, 10)
        H = hist(W, f)
        eq(total(H), [8, 20, 44, 20, 8], "W10 global level counts")
        key = number(e), number(o)
        keys.append(key)
        eq(profile(H), key, label)
        m3 = int(M301)
        target = [(0,)*4, (0,)*4, vector(M2), (0, m3, -m3, 0), vector(M4)]
        eq([centered4(H, j) for j in range(5)], target, f"moments {label}")
        if key == (INF, 3):
            mixed = [3, 3, 11, 7, 1]
            diag = [2, 5, 11, 5, 2]
            eq(H, [diag, mixed, mixed[::-1], diag], "W10 odd witness")
            v = moments(H, 3)
            limit = F(v[1]-v[2], len(W)**2 * factorial(3))
            eq(limit, F(-1, 25), "mixed cubic limit")
            eq(limit, F(2*(-48), 4*100*factorial(3)), "mixed normalization")
    eq(set(keys), set(product((2, 4, INF), (INF, 3))), "W10 coverage")
    result = tuple(counts[k] for k in keys)
    eq(result, (86, 156, 2, 2, 4, 2), "W10 census")
    eq(sum(result), 252, "10 choose 5")
    printed("(8,20,44,20,8)", "(2,5,11,5,2)", "(3,3,11,7,1)", str(result),
            r"\binom{10}{5}=252", r"\frac{2(-48)}{4\cdot100\cdot3!}=-\frac1{25}")
    print("W10  entries, six full moment vectors through degree 4, mixed limit -1/25,", result)
    return len(W)


def sign(i):
    return (-1)**(i & 1)


def hpoly(s, k):
    """Multiply 2s linear factors in ascending coefficient order."""
    if k is INF:
        return [0]*(2*s+1)
    p = [1]
    for j in range(2*s):
        c = -1 if j < k else 1
        p = [a+c*b for a, b in zip([0]+p, p+[0])]
    return p


def verify_witness_csv(name, W_file, sel_file, s, expected_q, expected_hist=None,
                       require_all_eq_diag=False, require_top_eq_diag=False,
                       check_top_unit_opposite=False):
    """Verify an explicit CSV witness matrix and all s(s+1) balanced selectors."""
    W = load_csv_matrix(W_file)
    sels = load_csv_selectors(sel_file)
    eq(len(W), expected_q, f"{name} alphabet size")
    admissible(W, s)
    whole = total(hist(W, [0]*expected_q, s))
    require(all(c % 4 == 0 for c in whole), f"{name} global counts mod 4")
    if expected_hist is not None:
        eq(whole, expected_hist, f"{name} global histogram")
    B = [c // 4 for c in whole]
    H_top = hpoly(s, 2*s)
    expected_profiles = set(product([*range(2, 2*s+1, 2), INF], [*range(3, 2*s, 2), INF]))
    eq(set(sels), expected_profiles, f"{name} profile coverage")
    eq_diag_count = 0
    for key, bits in sels.items():
        eq((len(bits), 2*sum(bits)), (expected_q, expected_q), f"{name} balance {key}")
        H = hist(W, bits, s)
        eq(profile(H), key, f"{name} profile {key}")
        if H[0] == H[3]:
            eq_diag_count += 1
        elif require_all_eq_diag:
            raise AssertionError(f"{name} unequal diagonals at {key}")
        if require_top_eq_diag and key in ((2*s, INF), (2*s, 2*s-1)):
            eq(H[0], H[3], f"{name} top equal diagonals at {key}")
        if check_top_unit_opposite and key[0] == 2*s:
            d0 = subtract(H[0], B)
            d3 = subtract(H[3], B)
            require((d0 == H_top and d3 == [-x for x in H_top]) or
                    (d3 == H_top and d0 == [-x for x in H_top]),
                    f"{name} top cut {key} does not have opposite unit discrepancies")
    return W, sels, whole, eq_diag_count


def rc3_witnesses():
    """Verify W10_eq, W18 (printed + table + 48,620 census), W20 (printed + exact laws),
    W34, W36, and the four explicit packing matrices for s=5..8."""
    # 1. W10_eq: q_2 = q_2^= = q_2^{all=} = 10
    _, _, _, eq10 = verify_witness_csv(
        "W10_eq", "W10_eq.csv", "selectors10_eq.csv",
        s=2, expected_q=10, expected_hist=[12, 24, 28, 24, 12],
        require_all_eq_diag=True,
    )
    printed("(12,24,28,24,12)", r"q_2=q_2^{=}=q_2^{\mathrm{all}=}=10")
    print(f"W10_eq  q=10, 6/6 equal-diagonal profiles ({eq10}/6)")

    # 2. W18: parse printed digit array, match data/W18.csv, check Table 3 and full 48,620 census
    idx18 = TEX.find("W_{18}")
    require(idx18 != -1, "missing W_{18} section")
    m_arr = re.search(r"\\begin\{array\}(.*?)\\end\{array\}", TEX[idx18:], re.S)
    require(m_arr, "missing W_{18} digit array")
    by_row = {int(r): digits for r, digits in re.findall(r"(\d+)&\\bit\{([0-6]+)\}", m_arr[1])}
    eq(set(by_row), set(range(1, 18)), "W18 printed upper rows")
    W18_tex = [[0]*18 for _ in range(18)]
    for i in range(1, 18):
        digits = by_row[i]
        eq(len(digits), 18-i, f"W18 printed row {i} length")
        for k, ch in enumerate(digits):
            val = int(ch) - 3
            W18_tex[i-1][i+k] = val
            W18_tex[i+k][i-1] = -val
    W18, sels18, H18, _ = verify_witness_csv(
        "W18", "W18.csv", "selectors18.csv",
        s=3, expected_q=18, expected_hist=[4, 24, 60, 148, 60, 24, 4],
        check_top_unit_opposite=True,
    )
    eq(W18_tex, W18, "W18 printed array vs data/W18.csv")
    tab18 = read_table("eighteen")
    eq(len(tab18), 12, "Table 3 row count")
    seen18 = set()
    for label, e_s, o_s, A2_s, A4_s, A6_s, D3_s, D5_s in tab18:
        bits = parse_bits(label, 18)
        key = (number(e_s), number(o_s))
        seen18.add(key)
        eq(bits, sels18[key], f"Table 3 bits vs data/selectors18.csv at {key}")
        H = hist(W18, bits, 3)
        eq(profile(H), key, f"Table 3 profile {key}")
        for j, exp_s in ((2, A2_s), (4, A4_s), (6, A6_s)):
            eq(max(abs(v) for v in centered4(H, j)), int(exp_s), f"Table 3 A_{j} at {key}")
        for j, exp_s in ((3, D3_s), (5, D5_s)):
            eq(centered4(H, j)[1], int(exp_s), f"Table 3 D_{j} at {key}")
    eq(seen18, set(sels18), "Table 3 coverage")
    # Fast bitmask census over all comb(18,9) = 48,620 balanced maps for order-6 cuts
    B18 = [c // 4 for c in H18]
    H6 = hpoly(3, 6)
    pos_b = [B18[k] + H6[k] for k in range(7)]
    neg_b = [B18[k] - H6[k] for k in range(7)]
    row_masks = [[0]*7 for _ in range(18)]
    for i in range(18):
        for j in range(18):
            row_masks[i][W18[i][j] + 3] |= 1 << j
    full_mask = (1 << 18) - 1
    order6_count = 0
    order6_opposite_unit = 0
    for chosen in combinations(range(18), 9):
        m1 = 0
        for i in chosen:
            m1 |= 1 << i
        m0 = full_mask ^ m1
        c11 = [0]*7
        for i in chosen:
            rm = row_masks[i]
            for k in range(7):
                c11[k] += (rm[k] & m1).bit_count()
        # Even order >= 6 iff C_11 - B is a scalar multiple of H6 = [1,-6,15,-20,15,-6,1]
        # (and C_00 - B is also a scalar multiple of H6). Since H6[0] = 1, the scalar must be c11[0] - B18[0].
        k1 = c11[0] - B18[0]
        if all(c11[k] - B18[k] == k1 * H6[k] for k in range(1, 7)):
            c00 = [0]*7
            for i in range(18):
                if not (m1 & (1 << i)):
                    rm = row_masks[i]
                    for k in range(7):
                        c00[k] += (rm[k] & m0).bit_count()
            k0 = c00[0] - B18[0]
            if all(c00[k] - B18[k] == k0 * H6[k] for k in range(1, 7)):
                if k1 != 0 or k0 != 0:
                    order6_count += 1
                    if (c11 == pos_b and c00 == neg_b) or (c11 == neg_b and c00 == pos_b):
                        order6_opposite_unit += 1
    eq((order6_count, order6_opposite_unit), (6, 6), "W18 order-6 census (all 48,620 maps)")
    printed("(4,24,60,148,60,24,4)", r"\binom{18}{9}=48{,}620", "q_3=18")
    print(f"W18  printed array == CSV, Table 3 (12 rows), 48,620-map census: 6/6 order-6 cuts opposite unit")

    # 3. W20: reconstruct from printed v, u vectors, verify == data/W20.csv and exact laws
    mv = re.search(r"v&=\(([^)]+)\)", TEX)
    mu = re.search(r"u&=\(([^)]+)\)", TEX)
    require(mv and mu, "missing printed W20 vectors v, u")
    v = [int(x) for x in re.findall(r"-?\d+", mv[1])]
    u = [int(x) for x in re.findall(r"-?\d+", mu[1])]
    eq((len(v), len(u), sum(v), sum(u)), (16, 16, 0, 0), "W20 printed v, u")
    eq([abs(x) for x in v], [abs(x) for x in u], "W20 |v|=|u|")
    eq([abs(x) for x in v[:8]], [abs(x) for x in v[8:]], "W20 half symmetry")
    sq = cube(3, rotation=True)
    E = list(product((0, 1), range(8)))
    OE = [v, u, [-x for x in u], [-x for x in v]]
    W20_tex = [[sq[uu ^ c][vv ^ b] for c, vv in E] + [-row[idx] for row in OE]
               for idx, (b, uu) in enumerate(E)]
    W20_tex.extend(row + [0]*4 for row in OE)
    W20, sels20, H20, eq20 = verify_witness_csv(
        "W20", "W20.csv", "selectors20.csv",
        s=3, expected_q=20, expected_hist=[12, 40, 92, 112, 92, 40, 12],
        require_all_eq_diag=True,
    )
    eq(W20_tex, W20, "W20 reconstructed from printed v, u vs data/W20.csv")
    B20 = [c // 4 for c in H20]
    for (e, o), bits in sels20.items():
        H = hist(W20, bits, 3)
        he, ho = hpoly(3, e), hpoly(3, o)
        sigma = sign((e or 0) // 2)
        # C_{ab} = B + sigma*a*b*H_e + (1/2)*(a-b)*H_o, where bit 0 -> -1, bit 1 -> +1 (or opposite)
        # Note bit (1,0) has a=+1, b=-1 so (1/2)(a-b)=+1, while (0,1) has -1
        for row, (a, b) in zip(H, CELLS):
            rhs = [B20[k] + sigma*a*b*he[k] + ((a-b)//2)*ho[k] for k in range(7)]
            eq(row, rhs, f"W20 exact law at {(e, o)}, cell {(a, b)}")
    printed("(12,40,92,112,92,40,12)", r"q_3^{=}=q_3^{\mathrm{all}=}=20")
    print(f"W20  printed v,u == CSV, 12/12 equal-diagonal exact laws ({eq20}/12)")

    # 4. W34 and W36
    _, _, _, _ = verify_witness_csv(
        "W34", "W34.csv", "selectors34.csv",
        s=4, expected_q=34, expected_hist=[4, 44, 124, 228, 356, 228, 124, 44, 4],
        check_top_unit_opposite=True,
    )
    W36, sels36, H36, eq36 = verify_witness_csv(
        "W36", "W36.csv", "selectors36.csv",
        s=4, expected_q=36, expected_hist=[16, 56, 168, 268, 280, 268, 168, 56, 16],
        require_all_eq_diag=True,
    )
    B36 = [c // 4 for c in H36]
    def zshift_poly(shift, k, p1):
        out = [0]*9
        for a_i in range(k + 1):
            for b_i in range(p1 + 1):
                out[shift + a_i + b_i] += ((-1)**(k - a_i)) * comb(k, a_i) * comb(p1, b_i)
        return out
    J36 = {INF: [0]*9, 7: hpoly(4, 7), 5: [-x for x in zshift_poly(1, 5, 1)], 3: zshift_poly(2, 3, 1)}
    for (e, o), bits in sels36.items():
        H = hist(W36, bits, 4)
        he, jo = hpoly(4, e), J36[o]
        for row, (a_c, b_c) in zip(H, CELLS):
            rhs = [B36[k] + a_c*b_c*he[k] + ((a_c - b_c)//2)*jo[k] for k in range(9)]
            eq(row, rhs, f"W36 exact law at {(e, o)}, cell {(a_c, b_c)}")
    printed("(4,44,124,228,356,228,124,44,4)", "(16,56,168,268,280,268,168,56,16)",
            "q_4=34", r"q_4^{=}=q_4^{\mathrm{all}=}=36")
    print(f"W34/W36  q_4=34 (20/20, 4/4 order-8 opposite unit) and q_4^==36 ({eq36}/20 all equal-diag)")

    # 5. Packing matrices for s=5..8 (200 profiles total)
    packing_sizes = {5: 74, 6: 144, 7: 286, 8: 564}
    total_profiles = 0
    for s, q_exp in packing_sizes.items():
        _, sels_p, _, eq_p = verify_witness_csv(
            f"packing_s{s}", f"packing_s{s}_W.csv", f"packing_s{s}_selectors.csv",
            s=s, expected_q=q_exp, require_all_eq_diag=True,
        )
        total_profiles += len(sels_p)
    eq(total_profiles, 200, "total packing profiles s=5..8")
    print("Packing s=5..8  q=(74, 144, 286, 564), 200/200 profiles verified with ALL equal diagonals")
    return {2: 10, 3: 18, 4: 34, **packing_sizes}, {2: 10, 3: 20, 4: 36, **packing_sizes}


def check_family(s, W, selectors, mode):
    M = 2**s
    admissible(W, s)
    indices = set(product([*range(2, 2*s+1, 2), INF], [*range(3, 2*s, 2), INF]))
    eq(set(selectors), indices, "Cartesian profile list")
    eq(len(indices), s*(s+1), "number of profiles")
    P = hpoly(s, 0)
    whole = total(hist(W, [0]*len(W), s))
    if mode == "four":
        eq(len(W), 4*M, "four copies")
        eq(whole, [16*a for a in P], "binomial normalizer")
    if mode == "three":
        eq(len(W), 3*M, "three copies")
        eq(whole, [8*p+4*r+(M*M if j == s else 0)
                   for j, (p, r) in enumerate(zip(P, hpoly(s, 2)))], "three-copy denominator")
    for (e, o), f in selectors.items():
        eq(2*sum(f), len(W), "balance")
        H = hist(W, f, s)
        eq(profile(H), (e, o), f"{mode}, s={s}, {e},{o}")
        eq(H[0], H[3], "equal diagonals")
        he, ho = hpoly(s, e), hpoly(s, o)
        sigma = sign((e or 0)//2)
        for row, (a, b) in zip(H, CELLS):
            # Compare integer coefficients after clearing H. For four
            # copies this is 4C-H=4 sigma ab H_e+2(a-b) H_o.
            coeff = 2 if mode == "four" else 4
            rhs = [4*sigma*a*b*x+coeff*(a-b)*y for x, y in zip(he, ho)]
            eq(subtract([4*x for x in row], whole), rhs, "selected law")
    f, f_prime = selectors[2*s, INF], selectors[2*s, 2*s-1]
    q = len(W)
    h = sum(a != b for a, b in zip(f, f_prime))
    h = min(h, q-h)
    T, D = comb(2*s, s), (q//2)**2-M*M
    require(q >= 2*M+2 and h*h <= 4*D and T <= q*h <= 2*h*(q-h) <= 4*D,
            "distance bounds")
    require(T*T <= 4*q*q*D and T <= 4*D, "alphabet bounds")


def cube(s, rotation=False):
    """Build the square by pushing forward every primitive pair (U,V)."""
    M = 1 << s
    if rotation:
        masks = [1 << ((i+1) % s) for i in range(s)]
    else:
        masks = [(1 << i)-1 | (1 << (i+1)) for i in range(s-1)]+[1]
    require(all(v and not (v >> i & 1) for i, v in enumerate(masks)), "row supports")
    W = [[None]*M for _ in range(M)]
    for U, V in product(range(M), repeat=2):
        d = U ^ V
        shift = sum(((d & mask).bit_count() % 2) << i for i, mask in enumerate(masks))
        u, v = U ^ shift, V ^ shift
        eq(W[u][v], None, "bijection")
        W[u][v] = V.bit_count()-U.bit_count()
    admissible(W, s)
    if not rotation:
        # Test individual character identities before averaging the four sectors.
        for i in range(1, s+1):
            even = [0]*(2*s+1)
            first = [0]*(2*s+1)
            second = [0]*(2*s+1)
            mask = (1 << i)-1
            for u, v in product(range(M), repeat=2):
                j = W[u][v]+s
                even[j] += sign(((u ^ v) & mask).bit_count())
                first[j] += sign(u >> (i-1))
                second[j] += sign(v >> (i-1))
            eq(even, [sign(i)*a for a in hpoly(s, 2*i)], "even character")
            if i < s:
                eq(first, [sign(i)*a for a in hpoly(s, 2*i+1)], "left character")
                eq(second, [-a for a in first], "right character")
    return W


def even_label(e, b, u):
    mask = (1 << ((e or 0)//2))-1
    return 1-((b+(mask & u).bit_count()) % 2)


def four(s):
    M = 2**s
    W0 = cube(s)
    factors = [(sign(b ^ (b | c)), sign(c ^ (b | c)))
               for b, c in product(range(2), repeat=2)]
    eq(factors, [(1, 1), (-1, 1), (1, -1), (1, 1)], "OR signs")
    eq([F(sum(p), 4) for p in zip(*factors)], [F(1, 2)]*2, "residual means")
    eq(sum(a*b for a, b in factors), 0, "residual product")
    printed(r"(+,+),\quad(-,+),\quad(+,-),\quad(+,+)",
            r"\E_\theta F_L=x^o/8", r"\E_\theta F_R=-x^o/8", r"\E_\theta(F_L F_R)=\sigma x^e/4")
    letters = list(product("EO", (0, 1), range(M)))

    def score(l, r):
        T, b, u = l
        S, c, v = r
        if T == S == "E":
            u, v = u ^ c, v ^ b
        if T == S == "O" and (b or c):
            u, v = M-1-u, M-1-v
        return W0[u][v]

    def label(e, o, T, b, u):
        if T == "E":
            return even_label(e, b, u)
        if o is INF:
            return 1-b
        i = o//2
        return 1-((b+i+(u >> (i-1))) % 2)

    W = [[score(l, r) for r in letters] for l in letters]
    fs = {(e, o): tuple(label(e, o, *l) for l in letters)
          for e in [*range(2, 2*s+1, 2), INF] for o in [*range(3, 2*s, 2), INF]}
    check_family(s, W, fs, "four")
    if s == 2:
        counts = census(W)
        results = []
        for e, o, pair, count, string in read_table("census"):
            key = number(e), number(o)
            eq(number(pair), min((v for v in key if v), default=INF), "pair order")
            eq(parse_bits(string, 16), fs[key], "16-letter ordering")
            eq(counts[key], int(count.replace(",", "")), "16-letter census row")
            results.append(counts[key])
        eq(results, [94, 300, 1280, 11148, 24, 24], "W16 full census")
        eq(sum(results), 12870, "16 choose 8")
        printed(r"\binom{16}{8}=12{,}870")
        print("W16  all 12870 maps, selectors and profiles,", results)


def rectangular(s, cross, labels, mode):
    M = 2**s
    square = cube(s, rotation=mode == "packed")
    m = len(cross)
    for row in cross:
        eq((len(row), sum(row)), (M, 0), "rectangular row")
    eq(total(cross), [0]*M, "rectangular columns")
    E = list(product((0, 1), range(M)))
    W = [[square[u ^ c][v ^ b] for c, v in E]+[-row[u] for row in cross] for b, u in E]
    W.extend(row*2+[0]*m for row in cross)
    fs = {(e, o): [even_label(e, b, u) for b, u in E]+odd
          for e in [*range(2, 2*s+1, 2), INF] for o, odd in labels.items()}
    check_family(s, W, fs, mode)


def three(s):
    M = 2**s
    cross = [[None]*M for _ in range(M)]
    positions = [1, 2, *range(4, 2*s-1, 2)]
    for bits in product(range(2), repeat=2*s):
        u = [sum(bits[:2*i+1]) % 2 for i in range(1, s)]+[bits[-1]]
        v = [bits[0] ^ bits[j] for j in positions]
        a, b = [sum(t << i for i, t in enumerate(w)) for w in (u, v)]
        eq(cross[a][b], None, "three-copy bijection")
        cross[a][b] = sign(bits[0])+sum(sign(j) for j in bits[1:-1])//2
    labels = {(2*i+1 if i < s else INF): [1-((u >> (i-1)) & 1) for u in range(M)]
              for i in range(1, s+1)}
    rectangular(s, cross, labels, "three")


def pack(values, s):
    """Stop at a repeated running sum. Return the prefix to the pool."""
    M = 1 << s
    pool = sorted(values)
    rows, row = [], []
    while pool:
        seen, used, acc = {}, [], 0
        while acc not in seen:
            seen[acc] = len(used)
            v = pool.pop(0 if acc > 0 else -1)
            used.append(v)
            acc += v
            require(1-s <= acc <= s, "partial sum")
        cut = seen[acc]
        piece = used[cut:]
        pool = sorted(pool+used[:cut])
        require(sum(piece) == 0 and 1 <= len(piece) <= 2*s, "primitive length bound")
        if len(row)+len(piece) > M:
            require(len(row) > M-2*s, "prematurely closed row")
            rows.append(row+[0]*(M-len(row)))
            row = []
        row += piece
    if row:
        rows.append(row+[0]*(M-len(row)))
    if s == 2:
        eq((sorted(values), len(rows)), ([-1, -1, 2], 1), "boundary packing")
    else:
        require(len(rows) <= 1+F(len(values), M-2*s), "row count")
    return rows


def packed(s):
    cross = []
    odds = list(range(3, 2*s, 2))
    labels = {o: [] for o in odds+[INF]}
    for o in odds:
        p = hpoly(s, o)
        values = [i-s for i, count in enumerate(p) for _ in range(max(count, 0))]
        eq(sum(values), 0, "positive coefficients encode zero sum")
        for row in pack(values, s):
            neg = [-x for x in row]
            cross.extend([row, neg, row, neg])
            for k, bits in labels.items():
                bits.extend([1, 0, 1, 0] if o == k else [1, 1, 0, 0])
    rectangular(s, cross, labels, "packed")


def costs():
    for s in range(2, 31):
        n = 2*s
        fair = [comb(n, j) for j in range(n+1)]
        odd_mass = 0
        for o in range(3, n, 2):
            h = hpoly(s, o)
            eq(h, [-c for c in reversed(h)], "odd reflection")
            p = sum(max(c, 0) for c in h)
            odd_mass += p
            den = comb(n, o)
            # Directly average sign products given the number j of positive signs.
            U = [F(sum(sign(o-k)*comb(j, k)*comb(n-j, o-k) for k in range(o+1)), den)
                 for j in range(n+1)]
            eq([a*b for a, b in zip(fair, U)], h, "Krawtchouk coefficients")
            eq(sum(u*u*c for u, c in zip(U, fair)), F(4**s, den), "second moment")
            eq(sum(abs(c) for c in h), 2*p, "coefficient norm")
            require((2*p)**2*den <= 16**s, "squared Cauchy bound")
            if o == n-1:
                eq(2*p, comb(n, s), "terminal cost")
                eq(F(4*p, comb(n, s)), 2, "coefficient of central binomial term")
                V_ev = sum(abs(h[s+t]) for t in range(2, s+1, 2))
                V_od = sum(abs(h[s+t]) for t in range(1, s+1, 2))
                T = comb(n, s)
                eq((V_ev, V_od), (T*(2*s-2)//(4*(2*s-1)), T*(2*s)//(4*(2*s-1))),
                   f"V_ev/V_od parity split at s={s}")
        if s >= 3:
            M = 2**s
            extra = 4*(s-1)+F(4*odd_mass, M-2*s)
            require(extra**2*s <= (40*M)**2, "finite check of the formal constant")
    printed(r"\frac{2}{\sqrt{\pi s}}", r"T^2\le4q^2\Delta", r"T\le4\Delta",
            r"2M+2\le q_s\le 3M", r"q_1=4", r"q_2=10",
            r"h^2\le4\Delta", r"p_{2s-1}=T/2", r"\{-1,-1,2\}",
            r"r_o\le1+\frac{p_o}{M-2s}\qquad(s\ge3)",
            r"\frac{M^2}{2\sqrt{\binom{2s}{o}}}",
            r"\frac14\left[1+\frac14\sigmaab\,x^e+\frac18(a-b)x^o\right]",
            r"\frac{4\{\sigmaab\,x^e+(a-b)x^o\}}{8+4x^2+(1-x^2)^s}",
            r"C^{e,o}_{ab}=B+\sigmaabH_e+(a-b)H_o")
    print("All selected laws for four, three and packed constructions s=2..6;",
          "odd coefficient norms, V_ev/V_od and second moments s=2..30")


def second_order_budgets():
    """Verify equal-diagonal 3/4 core capacities & moment repair, plus rho, a,
    minimal even L and base core capacities (before columns are reserved) on
    3<=s<=64 and s=128,...,8192, and L<M and numerical lower brackets at
    s=1024,2048,4096,8192."""
    grid = list(range(3, 65)) + [128, 256, 512, 1024, 2048, 4096, 8192]
    pi_lo = F(314159265358979, 10**14)
    pi_hi = F(314159265358980, 10**14)
    first_pos_rho = None
    for s in grid:
        M = 1 << s
        T = comb(2*s, s)
        V_ev = T*(2*s-2)//(4*(2*s-1))
        # --- Part A: Equal-diagonal 3/4 core capacity & moment repair ---
        target = M*M + V_ev
        n = (isqrt(target - 1) + 2) // 2
        require(4*n*n >= target > 4*(n-1)*(n-1), f"quadrant size n at s={s}")
        P_t, v_t, c_t = [], [], []
        cur = T
        for t in range(1, s+1):
            cur = cur * (s - t + 1) // (s + t)
            P_t.append(cur)
            vt = (cur * t) // s
            require((cur * t) % s == 0, f"exact divisibility v_t at s={s}, t={t}")
            v_t.append(vt)
            # Unrestricted identity P_t = 2*c_t + v_t with c_t = comb(2s-1, s+t)
            ct = (cur - vt) // 2
            require((cur - vt) % 2 == 0 and 2*ct + vt == cur, f"P_t=2c_t+v_t at s={s},t={t}")
            if s <= 64:
                eq(ct, comb(2*s - 1, s + t), f"c_t binomial at s={s}, t={t}")
            c_t.append(ct)
        eq(sum(v_t), T // 2, f"sum v_t == T/2 at s={s}")
        eq(sum(v_t[t-1] for t in range(2, s+1, 2)), V_ev, f"V_ev sum at s={s}")
        if s >= 24:
            b = [vt // (4*n) for vt in v_t]
            d = sum((1 if t % 2 == 0 else -1) * t * b[t-1] for t in range(1, s+1))
            require(abs(d) < s*(s+1)//2, f"|d| bound at s={s}")
            j = max(0, (d + 1) // 2)
            rem1 = 2*j - d
            require(b[1] >= j and b[0] >= rem1, f"moment repair supply at s={s}")
            b[1] -= j
            b[0] -= rem1
            eq(sum((1 if t % 2 == 0 else -1) * t * b[t-1] for t in range(1, s+1)), 0,
               f"repaired moment at s={s}")
        else:
            b = [0]*s
        p = []
        for t in range(1, s+1):
            qmax = P_t[t-1] // n
            pt = qmax if (qmax - b[t-1]) % 2 == 0 else qmax - 1
            require(pt >= 3*b[t-1] and 0 <= P_t[t-1] - n*pt < 2*n, f"p_t bounds at s={s}, t={t}")
            p.append(pt)
        ab_cap = sum(p[t-1] for t in range(1, s+1, 2)) + sum(b[t-1] for t in range(2, s+1, 2))
        in_cap = sum(p[t-1] + b[t-1] for t in range(2, s+1, 2))
        require(ab_cap <= n, f"A-B matching capacity at s={s}")
        require(in_cap % 2 == 0 and in_cap <= n - 1, f"intra-class capacity at s={s}")

        # --- Part B: Unrestricted Stage 2-3 core budgets (L < M, rho, a, capacities) ---
        rho = 8 * (T // (32 * M))
        if rho > 0 and first_pos_rho is None:
            first_pos_rho = s
        a_rec = (3 * rho * rho - 2 * rho) // 2 if rho > 0 else 0
        def min_even_L(rhs):
            if rhs < 0:
                return 2
            root = isqrt(rhs) + 1
            L_val = root + 1
            if L_val % 2:
                L_val += 1
            require(L_val*(L_val - 2) >= rhs and (L_val - 2)*(L_val - 4) < rhs, f"min_even_L at s={s}")
            return L_val
        L2 = min_even_L(M*M - T)
        L3 = min_even_L(M*M - T - 2*a_rec)
        sum_F_u = 4 * sum(c_t[t-1] for t in range(1, s+1, 2))
        sum_C_u = 4 * sum(c_t[t-1] for t in range(2, s+1, 2))
        require(sum_F_u >= a_rec and 2*(sum_F_u - a_rec) <= L3*(L3 - 2), f"Stage 3 F-cap at s={s}")
        require(2*sum_C_u <= L3*(L3 - 2), f"Stage 3 base C-cap at s={s}")
        require(sum_F_u + sum_C_u <= L3*L3, f"Stage 3 cross-cap at s={s}")
        if s >= 1024:
            require(L2 < M and L3 < M, f"sub-M core L < M at s={s}")
            require(T*T * pi_lo * s < 16**s < T*T * pi_hi * (s + F(1, 2)),
                    f"Wallis/Stirling bracket at s={s}")
            q_lb = 2*M + int(M // (16 * pi_hi * s) - (2*M) // (s*s))
            if q_lb % 2:
                q_lb -= 1
            D_lb = (q_lb // 2)**2 - M*M
            require(4 * q_lb * q_lb * D_lb < T * T, f"unrestricted lower bound at s={s}")
        if s == 8192:
            s2_norm = (F(2*L2 - 2*M) + F(T, L2)) * pi_lo * s / M
            s3_norm = (F(2*L3 - 2*M) + F(T, L3)) * pi_lo * s / M
            require(F(24, 100) < s2_norm < F(26, 100), f"Stage 2 1/4 constant at s=8192: {float(s2_norm)}")
            require(F(6, 100) < s3_norm < F(7, 100), f"Stage 3 1/16 constant at s=8192: {float(s3_norm)}")
    eq(first_pos_rho, 8, "first positive rho occurs at s=8")
    printed(r"q_s=2M+\frac{M}{16\pi s}+O\!\left(\frac{M}{s^{3/2}}\right)",
            r"u_s\in\{q_s^{=},q_s^{\mathrm{all}=}\}",
            r"u_s=2M+\frac{3M}{4\sqrt{\pi s}}+O\!\left(\frac{M}{s}\right)",
            r"V_{\mathrm{ev}}=\sum_{t>0\ \mathrm{even}}v_t=\frac{T(2s-2)}{4(2s-1)}",
            r"V_{\mathrm{od}}=\sum_{t>0\ \mathrm{odd}}v_t=\frac{T(2s)}{4(2s-1)}",
            r"E\ge L,\qquad L+r^2\ge D,\qquad E+r^2\ge D+D_J",
            r"\Delta\ge\frac{3T}{4}-\frac{T}{4(2s-1)}-\frac{h^2}{4}",
            r"4(C^f_{ab}-B)=aR_f+bR_f^*+abS_f",
            r"\tfrac12[(f_i+f_j)D_t+(f_i-f_j)J_t]",
            r"to $R_f$ and $f_if_jD_t$ to $S_f$",
            r"c_t=\binom{2s-1}{s+t}",
            r"L^2+T\ge M^2+2L",
            r"t\le s/8",
            r"L^2+T+2a\ge M^2+2L",
            r"T^2/(16M^3)",
            r"\rho=8\lfloor T/(32M)\rfloor",
            r"a=(3\rho^2-2\rho)/2",
            r"q_{11}\ge 4100=2^{12}+4")
    print("Second-order budgets  3/4 core/repair/capacity and Stage 2-3 rho/a/L/base-capacities verified on 3..64 & 128..8192; L<M & lower brackets on 1024..8192")

def alphabet_bounds(unr_upper, eq_upper):
    """Recompute every row and column of Table 5 plus the exact s=11 threshold."""
    header, q_lo, q_hi, qeq_lo, qeq_hi = read_table("bounds", header=True)
    eq([header[0], q_lo[0], q_hi[0], qeq_lo[0], qeq_hi[0]],
       ["s", "q_s$ lower", "q_s$ upper", "q_s^{=}$ lower", "q_s^{=}$ upper"],
       "Table 5 row labels")
    eq(list(map(int, header[1:])), list(range(2, 9)), "Table 5 columns")
    for s, lo_s, hi_s, elo_s, ehi_s in zip(
        range(2, 9), q_lo[1:], q_hi[1:], qeq_lo[1:], qeq_hi[1:], strict=True
    ):
        M = 1 << s
        T = comb(2*s, s)
        # Unrestricted lower bound from q >= 2M+2 and T^2 <= 4 q^2 Delta
        exp_lo = 2*M + 2
        while T*T > 4 * exp_lo * exp_lo * ((exp_lo // 2)**2 - M*M):
            exp_lo += 2
        # Equal-diagonal lower bound from q >= 2M+4 (s>=3) and eq:eqdiag_ineq + distance bounds
        exp_elo = 2*M + 2 if s == 2 else 2*M + 4
        while True:
            D = (exp_elo // 2)**2 - M*M
            ok = False
            if 4*D >= T:
                for h in range(0, exp_elo // 2 + 1, 2):
                    if T <= exp_elo * h and 2 * h * (exp_elo - h) <= 4 * D:
                        if 4*(2*s-1)*D + (2*s-1)*h*h >= (6*s-4)*T:
                            ok = True
                            break
            if ok:
                break
            exp_elo += 2
        eq((int(lo_s), int(hi_s)), (exp_lo, unr_upper[s]), f"unrestricted bounds at s={s}")
        eq((int(elo_s), int(ehi_s)), (exp_elo, eq_upper[s]), f"equal-diagonal bounds at s={s}")
        require(exp_lo <= unr_upper[s] and exp_elo <= eq_upper[s], f"empty interval at s={s}")
    # Size 2M+2: real inequality (s >= 11), integral distance (s = 10), self-pairs (s = 9).
    excluded = {}
    for s in range(5, 15):
        M, T = 1 << s, comb(2*s, s)
        m, q, D = M + 1, 2*M + 2, 2*M + 1
        h = isqrt(4*D) // 2 * 2
        if T*T > 4*q*q*D:
            excluded[s] = "real"
        elif T > q*h:
            excluded[s] = "integral"
        elif q*h < M*M and T > 4*D and m*m + D < 2*M*M:
            r = max(r for r in range(h//2 + 1) if r*r + m - r <= D)
            if T > 2*q*r:
                excluded[s] = "self-pairs"
                eq((s, h, r, 2*q*r, T), (9, 64, 23, 47196, 48620), "self-pair bound at s=9")
    eq(excluded, {9: "self-pairs", 10: "integral", **{s: "real" for s in range(11, 15)}}, "sizes 2M+2 excluded")
    printed(r"r(r-1)\le M=512", r"48620=T\le qh\le1026\cdot46=47196", r"q_9\ge1028", r"$5\le s\le8$ is $q_s=2^{s+1}+2$?")
    # Keep both the integral and the weaker continuous tests.
    M10, q10 = 2**10, 2**11 + 2
    D10 = (q10//2)**2 - M10*M10
    eq((D10, isqrt(4*D10), q10*isqrt(4*D10), comb(20,10)),
       (2049, 90, 184500, 184756), "integral bound at s=10")
    require(comb(20,10) > q10*isqrt(4*D10), "q=2050 excluded")
    printed(r"h^2\le4\Delta=8196", r"184756=T\le qh\le184500", r"q_{10}\ge2052")
    # Check exact threshold where T^2 <= 4 q^2 Delta first forces q_s > 2M+2 (s=11)
    first_forced = None
    for s in range(2, 15):
        M = 1 << s
        T = comb(2*s, s)
        q0 = 2*M + 2
        D0 = (q0 // 2)**2 - M*M
        if T*T > 4 * q0 * q0 * D0:
            first_forced = s
            q11 = q0 + 2
            require(T*T <= 4 * q11 * q11 * ((q11 // 2)**2 - M*M), "q_11 = 4100 check")
            eq(q11, 4100, "q_11 forced lower bound")
            break
    eq(first_forced, 11, "first s forcing q_s > 2M+2")
    print("Table 5  s=2..8  q_s:", *q_lo[1:], "/", *q_hi[1:],
          " | q_s^=:", *qeq_lo[1:], "/", *qeq_hi[1:], " | s=11 threshold q_11>=4100")


def cycle(n, scale=1):
    return [[scale*((j-i) % n == 1)-scale*((i-j) % n == 1)
             for j in range(n)] for i in range(n)]


def boundary_examples():
    W = cycle(4)
    admissible(W, 1)
    eq(hist(W, [0, 0, 1, 1], 1), [[1, 2, 1]]*4, "blind four-cycle")
    H = hist(W, [0, 1, 0, 1], 1)
    for row, (a, b) in zip(H, CELLS):
        eq(row, [p-a*b*k for p, k in zip(hpoly(1, 0), hpoly(1, 2))], "cycle coefficient")
    eq(sum(w != 0 for row in W for w in row), 8, "cycle support")
    W = cycle(10, 2)
    X = [[1 if (j-i) % 10 < 5 else -1 for j in range(10)] for i in range(10)]
    full = [a+b for a, b in zip(W, X)]+[[-v for v in x]+a for a, x in zip(W, zip(*X))]
    admissible(full, 2)
    H = hist(full, [0]*10+[1]*10)
    eq(profile(H), (2, INF), "20-letter profile")
    # Mean weights as polynomials in u=cosh(t), cosh(2t)=2u^2-1.
    polys = []
    for a, b, c, d, e in H:
        eq((a, b), (e, d), "even weight")
        polys.append(tuple(F(x, a+b+c+d+e) for x in (c-2*a, 2*b, 4*a)))
    diag, mix = (F(3, 5), 0, F(2, 5)), (0, 1, 0)
    eq(polys, [diag, mix, mix, diag], "20-letter weight polynomials")
    eq(subtract(diag, mix), [F(3, 5), -1, F(2, 5)], "return factorization")
    for u in [1, F(3, 2)]:
        eq([a+b*u+c*u**2 for a, b, c in polys], [u]*4, "global return")
    printed("(1-abx^2)/4", r"\frac{3+2u^2}{5}", "(u-1)(2u-3)/5", r"\cosh t=3/2")
    print("Four-cycle and 20-letter return to the null at cosh(t)=3/2")


def delta(H, j):
    n = moments(H, 0)
    q2 = sum(n)
    v = moments(H, j)
    return tuple(F(a*q2-b*sum(v), q2*q2) for a, b in zip(v, n))


def chi_example(H, r, target, chi):
    n = moments(H, 0)
    P = [F(k, sum(n)) for k in n]
    for j in range(r):
        eq(delta(H, j), (0,)*len(H), f"lower contrast {j}")
    d = delta(H, r)
    eq(d, target, f"Delta_{r}")
    value = sum(a*a/p for a, p in zip(d, P))/factorial(r)**2
    eq(value, chi, "chi-square limit")
    eq(F(1, 2*r), F(1, 6 if r == 3 else 8), "testing exponent")
    # Direct residual sums of exponentials, squared before normalizing.
    coeff = [F(m, factorial(r)) for m in moments(H, r)]
    eq(sum((a-p*sum(coeff))**2/p for a, p in zip(coeff, P))/sum(n)**2, chi,
       "independent Pearson calculation")


def examples():
    W6, W5 = raw_matrix("W_6"), raw_matrix("W_5")
    eq(W6, from_upper([[0]*5, [2, 0, -1, -1], [2, 1, -1], [0, 2], [0]]), "W6")
    eq(W5, [[(0, 2, 1, -1, -2)[(j-i) % 5] for j in range(5)] for i in range(5)], "W5")
    admissible(W6, 2)
    admissible(W5, 2)
    printed(r"f=\bit{000111}", r"f=\bit{10011}")
    H = hist(W6, [0, 0, 0, 1, 1, 1])
    table = read_table("six")
    eq([row[0] for row in table], ["00", "01", "10", "11", "Total"], "score row labels")
    eq([[int(v) for v in row[1:]] for row in table],
       [row+[sum(row)] for row in H+[total(H)]], "W6 histogram table")
    eq(moments(H, 0), (9,)*4, "W6 masses")
    eq(tuple(F(v, 9) for v in moments(H, 2)), (F(8, 9),)*4, "W6 second moments")
    eq(subtract(H[1], H[2]), hpoly(2, 3), "W6 mixed contrast")
    chi_example(H, 3, (0, F(1, 6), F(-1, 6), 0), F(1, 162))
    pooled = [H[0], total(H[1:3]), H[3]]
    eq([F(v, 36) for v in moments(pooled, 0)], [F(1, 4), F(1, 2), F(1, 4)], "pooled null")
    require(all(v == v[::-1] for v in pooled), "pooled sign blindness")
    chi_example(pooled, 4, (F(1, 6), F(-1, 3), F(1, 6)), F(1, 1296))
    H = hist(W5, [1, 0, 0, 1, 1])
    require(all(v == v[::-1] for v in H), "W5 sign blindness")
    n = moments(H, 0)
    eq(n, (4, 6, 6, 9), "W5 masses")
    eq(moments(H, 2), tuple(2*v for v in n), "W5 second moments")
    eq(sum(moments(H, 2)), 50, "W5 sum of squares")
    eq(tuple(F(u, v) for u, v in zip(moments(H, 4), n)), (8, 6, 6, F(22, 3)), "W5 fourth")
    eq(F(sum(moments(H, 4)), 25), F(34, 5), "W5 global fourth")
    chi_example(H, 4, tuple(F(24*a, 125) for a in (1, -1, -1, 1)), F(1, 900))
    printed(r"\Delta_3=(0,1/6,-1/6,0)", r"\Delta_4^{\rm cnt}=(1/6,-1/3,1/6)",
            r"\Delta_4=\tfrac{24}{125}(1,-1,-1,1)", r"\frac{\chi^2(Q_t,P)}{t^6}=\frac1{162}",
            r"\frac{\chi^2(Q_t^{\rm cnt},P^{\rm cnt})}{t^8}=\frac1{1296}",
            r"\frac{\chi^2(Q_t,P)}{t^8}=\frac1{900}", "8/9", "(1/4,1/2,1/4)",
            "(4,6,6,9)/25", "(8,6,6,22/3)", "34/5",
            "N^{-1/6}", "N^{-1/8}", r"1-\sqrt{NC\rho^{2r}}", r"\frac{4}{1+Nc\rho^{2r}}",
            r"c=\eta^2/8", r"\ge\frac{u^2}{8}")
    print("W6 and W5  entries, histograms, moments, chi-square limits 1/162, 1/1296, 1/900")


def annulus_checks():
    """Test the annulus risk inequalities by direct finite product probabilities.

    With t in (-1,1) this curved example has C=1 and eta=1/16.
    All lower comparisons are squared only when their left side is positive.
    """
    P = (F(1, 3),)*3
    eta = F(1, 16)
    # 1-A is half the squared distance between the square roots.
    affinity_coefficient = F(1, 2)/(1+1)**2
    eq(affinity_coefficient, F(1, 8), "one-cell affinity coefficient")
    c = affinity_coefficient*eta**2
    printed("numerator $3$", r"\frac{4}{1+Nc\rho^{2r}}")
    for r, rho in product(range(1, 6), [F(1, 8), F(1, 3), F(2, 3)]):
        u = eta*rho**r
        references = [(P[0]+z*u, P[1]-z*u, P[2]) for z in [1, -1]]
        for t in (rho, -rho, (1+rho)/2, -(1+rho)/2):
            R = tuple(p+t**r*v for p, v in zip(P, (F(1, 8)+t/16, F(-3, 16), (1-t)/16)))
            eq(sum(R), 1, "curved law")
            require(sum((p-q)**2/p for p, q in zip(P, R)) <= t**(2*r), "chi upper bound")
            require(any(all((p-s)*(q-s) <= 0 for p, s, q in zip(P, S, R))
                        for S in references), "one reference dominates")
            for N in (1, 3, 8):
                null_error = alt_error = tv = 0
                for a in range(N+1):
                    for b in range(N-a+1):
                        def mass(S):
                            return comb(N, a)*comb(N-a, b)*S[0]**a*S[1]**b*S[2]**(N-a-b)
                        p, q = mass(P), mass(R)
                        if any(mass(S) >= p for S in references):
                            null_error += p
                        else:
                            alt_error += q
                        tv += abs(p-q)/2
                budget = 1/(1+N*c*rho**(2*r))
                require(null_error <= 2*budget and alt_error <= budget, "annulus errors")
                require(null_error+alt_error <= 3*budget < 4*budget, "annulus constants")
                if t == rho:
                    require(tv**2 <= N*rho**(2*r), "annulus lower bound")
    print("Annulus  exact multinomial checks of the local test and both bounds")


def blind_table(d, g, n):
    """Sparse extremizer. Encode letter i_j by g*i + j."""
    tab = {}

    def add(word, value):
        require(word not in tab, "overlap of signed placements")
        tab[word] = value

    if n == 2 and d % 2:
        def arc(u, v):
            add((u, v), 1)
            add((v, u), -1)

        for i in range(d):
            a, b = g*i, g*((i+1) % d)
            arc(a, a+1)
            arc(a+1, b)
            arc(b, a)
            for j in range(2, (d-1)//2+1):
                b = g*((i+j) % d)
                arc(a, b)
                arc(b+1, a+1)
    else:
        colors = [i % 2 for i in range(d)]
        if d % 2:
            colors[-1] = 2
        for seq in product(range(d), repeat=n):
            for shift, value in [(0, 1), (1, -1)]:
                axis = colors[(sum(seq)+shift) % d]
                add(tuple(g*i+(k == axis) for k, i in enumerate(seq)), value)
    return tab


def check_blind():
    # One positive and one negative per ordered group block implies
    # independence for every coarser coloring of the groups.
    for d, g, n in product(range(2, 8), (2, 3), range(2, 6)):
        tab = blind_table(d, g, n)
        eq(len(tab), 2*d**n, "minimum support construction")
        lines, content, blocks = Counter(), Counter(), Counter()
        for w, v in tab.items():
            require(all(0 <= j < d*g for j in w), "letter range")
            for k in range(n):
                lines[k, w[:k]+w[k+1:]] += v
            content[tuple(sorted(w))] += v
            blocks[tuple(j//g for j in w), v] += 1
        require(not any(lines.values()) and not any(content.values()), "zero lines and invisibility")
        eq(set(blocks.values()), {1}, "one of each sign per block")
        # A nontrivial coarse labeling with classes of sizes g and (d-1)g.
        ordered, pooled = Counter(), Counter()
        for w, value in tab.items():
            y = tuple(int(j < g) for j in w)
            ordered[y, value] += 1
            pooled[sum(y), value] += 1
        for y in product((0, 1), repeat=n):
            for v in [-1, 1]:
                eq(ordered[y, v], (d-1)**(n-sum(y)), "ordered independence")
                eq(pooled[sum(y), v], comb(n, sum(y))*(d-1)**(n-sum(y)), "pooled independence")
    # Independent exhaustive minimum for all binary splits of small unit squares.
    for q in (2, 3, 4):
        observed = {}
        for cells in product((-1, 0, 1), repeat=(q-1)**2):
            if not any(cells):
                continue
            rows = [list(cells[i:i+q-1]) for i in range(0, len(cells), q-1)]
            W = [row+[-sum(row)] for row in rows]
            W.append([-v for v in total(W)])
            if max(abs(x) for row in W for x in row) > 1:
                continue
            support = sum(x != 0 for row in W for x in row)
            for k in range(1, q):
                H = hist(W, [1]*k+[0]*(q-k), 1)
                for pool in (False, True):
                    C = [H[0], total(H[1:3]), H[-1]] if pool else H
                    if all(q*q*x == sum(r)*t for r in C for x, t in zip(r, total(C))):
                        key = k, pool
                        observed[key] = min(support, observed.get(key, q*q+1))
        expected = {(k, pool): 2*(q//gcd(k, q))**2 for k in range(1, q)
                    if gcd(k, q) > 1 for pool in (True, False)}
        eq(observed, expected, "exhaustive small blind squares")
    printed("2(q/g)^n", "2p^n")
    print("GCD criterion  placements d=2..7, g=2,3, n=2..5 and exhaustive unit squares q=2..4")


def pair_law(e, o, x, delta):
    """Form the original density, then mix a pair with its transpose."""
    even = sign((e or 0)//2)*x**e/4 if e else F(0)
    odd = x**o/8 if o else F(0)
    original = {(a, b): (1+a*b*even+(a-b)*odd)/4 for a, b in CELLS}
    lam = (1-delta)/2
    P = {(a, b): (1-lam)*p+lam*original[b, a] for (a, b), p in original.items()}
    eq(sum(P.values()), 1, "swap mass")
    require(min(P.values()) > 0, "positive pair law")
    eq(sum((v-F(1, 4))**2*4 for v in P.values()), even**2+2*(delta*odd)**2, "Pearson")
    return P


def swap_checks():
    # Avoid radicals: use V*sqrt(2) and double its second moment.
    for e, o, delta, x in product((2, 4, 18, INF), (3, 5, INF),
                                  (F(-1), F(-1, 4), F(0), F(1, 4), F(1)),
                                  (F(-2, 5), F(0), F(1, 3))):
        P = pair_law(e, o, x, delta)
        sigma = sign((e or 0)//2)
        eq(sum(sigma*a*b*p for (a, b), p in P.items()), x**e/4 if e else 0, "mean U")
        eq(sum((a-b)*p for (a, b), p in P.items()), delta*x**o/4 if o else 0, "mean sqrt(2)V")
        if not x:
            eq(sum((a-b)**2*p for (a, b), p in P.items()), 2, "null V variance")
            eq(sum((a-b)*sigma*a*b*p for (a, b), p in P.items()), 0, "orthogonality")
        if not delta:
            eq(P[1, -1], P[-1, 1], "complete pooling")
    eq(F(1, 2)-3*F(1, 8), F(1, 8), "partial-swap transition")
    printed(r"A(\theta)=\frac{x(\theta)^e}{4}", r"B_N(\theta)=\frac{\delta_Nx(\theta)^o}{4\sqrt2}",
            r"b_N:=\max\{A(\rho_N),|B_N(\rho_N)|\}",
            r"\gamma_N^2=\alpha_N^2+\beta_N^2", r"|\delta_N|\asymp N^{-1/8}")


def rounded(x, places):
    """Round positive fractions to decimal, to nearest with ties to even."""
    value = round(x*10**places)
    return f"{value//10**places}.{value%10**places:0{places}d}"


def counterexample():
    N, e, o, delta = 5, 18, 3, F(1, 4)
    eq((1-delta)/2, F(3, 8), "swap probability")
    x0, x1, w = F(1, 8), F(99, 100), F(1, 2**64)
    gap = F(1, 2**56)
    eq((x0**18/4, x0**3/16), (gap, F(1, 2**13)), "boundary dyadics")
    envelope = (1+F(1, 4)+F(1, 16))**5
    require(envelope < 4 and 4*w < gap, "perturbation bound")
    printed(r"N=5", "e=18", "o=3", r"\delta_N=1/4", r"\lambda_N=3/8", "x_0=1/8",
            "x_1=99/100", "w=2^{-64}", r"\tfrac14\left(1-ab\,x^{18}/4+(a-b)x^3/32\right)",
            r"a_x=x^{18}/4", r"b_x=x^3/16", r"\binom5m\binom mJ 2^{-5-m}",
            r"a_{x_0}=2^{-56}", r"b_{x_0}=2^{-13}", r"|L_{x_0}-1|>2^{-56}",
            r"(1+1/4+1/16)^5<4", "4w<2^{-56}")
    Q = F(1, 4**N)
    laws = [pair_law(e, o, x, delta) for x in (x0, -x0, x1, -x1)]
    powers = [F(0)]*5
    totals = [F(0)]*4
    states = Counter()
    rejects = set()
    gain = F(0)
    for word in product(CELLS, repeat=N):
        m = sum(a != b for a, b in word)
        j = word.count((1, -1))
        states[m, j] += 1
        products = [prod(P[y] for y in word) for P in laws]
        totals = [a+b for a, b in zip(totals, products)]
        R0, R1 = (products[0]+products[1])/2, (products[2]+products[3])/2
        for x, R in ((x0, R0), (x1, R1)):
            a, b = x**18/4, x**3/16
            L = (1-a)**(5-m)*sum((1+a+z*b)**j*(1+a-z*b)**(m-j) for z in (-1, 1))/2
            eq(R/Q, L, "collapsed likelihood vs full ordered sample")
            require(0 < L <= envelope, "ratio envelope")
        require(abs(R0/Q-1) > gap, "strict dyadic gap")
        mix = (1-w)*R0+w*R1
        require((R0-Q)*(mix-Q) > 0, "boundary tie or changed optimum")
        gain += min(mix, Q)-min(R0, Q)
        if R0 > Q:
            rejects.add((m, j))
            powers = [u+v for u, v in zip(powers, [Q]+products)]
    eq(totals, [1]*4, "four product masses")
    eq(sum(states.values()), 1024, "number of ordered words")
    eq(len(states), 21, "number of collapsed states")
    for (m, j), count in states.items():
        eq(Q*count, F(comb(5, m)*comb(m, j), 2**(5+m)), "state null mass")
    match = re.search(r"\(m,J\)\\in\\\{(.*?)\\\}", TEX, re.S)
    certificate = [(int(a), int(b)) for a, b in re.findall(r"\((\d),(\d)\)", match[1])]
    eq(sorted(rejects), certificate, "printed rejection set")
    eq(powers[0], F(17, 64), "null rejection rate")
    eq(powers[1], powers[2], "boundary symmetry")
    eq(powers[3], powers[4], "outer symmetry")
    require(powers[1] > powers[0] > powers[3], "strict ordering of powers")
    eq(gain, w*(powers[1]-powers[3]), "strict Bayes risk improvement")
    require(gain > 0, "counterexample")
    digits = [rounded(powers[i], 14) for i in (1, 3)]
    printed(r"\E_Q\phi=17/64", r"\E_{R_0}\phi\simeq"+digits[0], r"\E_{R_1}\phi\simeq"+digits[1])
    print("N=5  1024 samples, no ties or sign flips, powers 17/64,", *digits,
          "and strictly positive risk gain")


def pdf_objects(data):
    """Split a Tectonic PDF into its stream objects, decompressing Flate streams."""
    out, rest, pos = [], [], 0
    for m in re.finditer(rb"(\d+) 0 obj(.*?)stream\r?\n", data, re.S):
        size = int(re.search(rb"/Length (\d+)", m[2])[1])
        raw = data[m.end():m.end()+size]
        rest.append(data[pos:m.start()])
        pos = m.end()+size
        if b"/FlateDecode" in m[2]:
            raw = zlib.decompress(raw)
        out.append((m[1], re.sub(rb"/Length \d+", b"", m[2]), raw))
    return out, b"".join(rest + [data[pos:]])


def horizontal(stream):
    """Normalize this build's horizontal text operands, tracking cumulative drift.

    A restricted reader for the horizontal Tectonic page streams shipped here.
    Fail on unknown text syntax. Identical encoded strings, font selections and
    font objects imply identical glyph advances within each string. Thus only
    the line origin plus the current TJ corrections can differ at a glyph.
    """
    number = rb"-?(?:\d+(?:\.\d+)?|\.\d+)"
    string = rb"(?:<[0-9a-fA-F]+>|\((?:[^()\\]|\\.)*\))"
    token = re.compile(rb" /F\d+ (" + number + rb") Tf"
                       rb"| (" + number + rb") (" + number + rb") Td\["
                       rb"(" + string + rb"(?:" + number + string + rb")*)\]TJ")
    kern = re.compile(string + rb"|(" + number + rb")")
    require(stream.startswith(b" q 1 0 0 1 72 719.99999 cm ") and
            stream.count(b" cm ") == 1, "unexpected page coordinate transform")
    positions = []

    def block(m):
        body, cursor, origin, font = m[1], 0, F(0), None
        out = [b" BT"]
        while cursor < len(body):
            item = token.match(body, cursor)
            require(item is not None, "unexpected Tectonic text syntax")
            cursor = item.end()
            if item[1] is not None:
                font = F(item[1].decode())
                out.append(item[0])
                continue
            require(font is not None, "missing font size")
            origin += F(item[2].decode())
            pos = origin
            out.append(b" X " + item[3] + b" Td[")
            for part in kern.finditer(item[4]):
                if part[1] is None:
                    positions.append(pos)
                    out.append(part[0])
                else:
                    pos -= F(part[1].decode()) * font / 1000
                    out.append(b"K")
            out.append(b"]TJ")
        return b"".join(out) + b" ET"

    normalized = re.sub(rb" BT(.*?) ET", block, stream, flags=re.S)
    require(positions, "no text in changed stream")
    return normalized, positions


def compare_pdf(pdf, reference):
    """Require equal PDFs up to horizontal drift < 0.5 pt. Return the number of changed streams."""
    (new, tail), (old, tail_old) = pdf_objects(pdf), pdf_objects(reference)
    require(len(new) > 30, "PDF parser found too few streams")
    eq([x[:2] for x in new], [x[:2] for x in old], "PDF object dictionaries")
    startxref = rb"startxref\s+\d+"
    require(re.sub(startxref, b"", tail) == re.sub(startxref, b"", tail_old), "PDF objects outside streams")
    changed = 0
    for (number, info, a), (_, _, b) in zip(new, old, strict=True):
        if a == b or b"/XRef" in info:
            continue
        changed += 1
        (ta, sa), (tb, sb) = horizontal(a), horizontal(b)
        require(ta == tb, f"PDF object {number.decode()} differs beyond horizontal spacing")
        drift = max(abs(x-y) for x, y in zip(sa, sb, strict=True))
        require(drift < F(1, 2), f"cumulative horizontal glyph drift {float(drift)} pt")
    return changed


def build():
    """Check two isolated builds against each other and against the supplied PDF."""
    tectonic = shutil.which("tectonic") or Path.home() / ".local/bin/tectonic"
    executable = Path(tectonic).resolve(strict=True)
    reference = (ROOT / "main.pdf").read_bytes()
    digest = sha256(reference).hexdigest()
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797379200", TZ="UTC")
    diagnostic = re.compile(r"^!|(?:^|[\s:])(?:warnings?|errors?|overfull|underfull|undefined)\b", re.I)
    first = None
    for run in (1, 2):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            for name in ("main.tex", "references.bib"):
                shutil.copyfile(ROOT / name, work / name)
            result = subprocess.run([executable, "--keep-logs", "main.tex"],
                                    cwd=work, env=env, capture_output=True, text=True)
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            log = (work / "main.log").read_text(encoding="utf-8")
            bib = (work / "main.blg").read_text(encoding="utf-8")
            messages = "\n".join((log, bib, result.stdout, result.stderr))
            bad = [line for line in messages.splitlines() if diagnostic.search(line)]
            require(not bad, "\n".join(bad))
            pages = int(re.search(r"Output written on .*?\((\d+) pages", log)[1])
            require(26 <= pages <= 32, f"page count {pages}")
            pdf = (work / "main.pdf").read_bytes()
            first = first or pdf
            require(pdf == first, "the two local builds differ")
    host = f"{platform.system()} {platform.machine()}"
    if first == reference:
        print(f"Tectonic  {pages} pages, no diagnostics, both builds byte-identical to main.pdf, "
              f"SHA-256 {digest}")
        return
    local = sha256(first).hexdigest()
    require(host != "Darwin arm64", f"Build SHA-256 {local} differs from main.pdf SHA-256 {digest}")
    changed = compare_pdf(first, reference)
    print(f"Tectonic  {pages} pages, no diagnostics, both builds byte-identical to each other, SHA-256 {local}\n"
          f"NOTE  NOT byte-identical to main.pdf (SHA-256 {digest}) on {host}; "
          f"{changed} page stream(s) differ in horizontal spacing only (< 0.5 pt per glyph)")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="compare two isolated builds with main.pdf")
    args = parser.parse_args()
    eq(TEX.count(r"\begin{pmatrix}"), 4, "all displayed matrices covered (3 integer + 1 symbolic)")
    check_labels()
    ten()
    unr_upper, eq_upper = rc3_witnesses()
    boundary_examples()
    examples()
    annulus_checks()
    for s in range(2, 7):
        four(s)
        three(s)
        packed(s)
    costs()
    second_order_budgets()
    alphabet_bounds(unr_upper, eq_upper)
    check_blind()
    swap_checks()
    counterexample()
    if args.build:
        build()
    print("check_paper.py PASS")


if __name__ == "__main__":
    main()
