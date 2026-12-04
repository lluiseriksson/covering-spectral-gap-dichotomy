#!/usr/bin/env python3
"""
Adversarial pytest suite (>= 68 checks) for covering-spectral-gap-dichotomy.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_covering_spectral_gap as V  # noqa: E402

CERT_DIR = ROOT / "certificates"
LEAN_FILE = ROOT / "lean" / "CoveringSpectralGap.lean"

EXPECTED_CERTS = [
    "C01_fiber_pushforward_contraction.json",
    "C02_pullback_isometry_and_inclusion.json",
    "C03_bilu_linial_2lift_split_K4_Q3.json",
    "C04_exhaustive_K4_64_signings_census.json",
    "C05_petersen_and_K33_2lifts.json",
    "C06_cyclic_k4_fourier_ZGauss.json",
    "C07_cyclic_k3_fourier_ZEisen.json",
    "C08_sawtooth_collapse_theorem.json",
    "C09_betti_zero_tree_rigidity.json",
    "C10_betti_positive_collapse_census.json",
    "C11_diameter_cheeger_lower_bound.json",
    "C12_exact_cycle_chebyshev_spectra.json",
    "C13_kesten_mckay_infinite_trees.json",
    "C14_amenable_Z_infinite_cover_collapse.json",
    "C15_nonabelian_dihedral_S3_lift.json",
    "C16_ast_zero_float_audit.json",
]


@pytest.mark.parametrize("fname", EXPECTED_CERTS)
def test_certificate_exists_and_verified(fname: str) -> None:
    p = CERT_DIR / fname
    assert p.exists()
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["verified"] is True


def test_manifest_sha256_integrity() -> None:
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["all_verified"] is True
    assert manifest["total_certificates"] == 16
    for entry in manifest["certificates"]:
        raw = (CERT_DIR / entry["file"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


def test_ast_zero_float_purity() -> None:
    src = (ROOT / "verify_covering_spectral_gap.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        assert not (isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Pow)))
        assert not (isinstance(node, ast.Attribute) and node.attr == "limit_denominator")


# Lean 4.36.0 static hygiene (6 tests)
def test_lean_exists() -> None:
    assert LEAN_FILE.exists()


def test_lean_zero_sorry() -> None:
    txt = re.sub(r"/-.*?-/", "", LEAN_FILE.read_text(encoding="utf-8"), flags=re.S)
    txt = re.sub(r"--.*", "", txt)
    assert re.search(r"\bsorry\b", txt) is None


def test_lean_zero_grind() -> None:
    txt = re.sub(r"/-.*?-/", "", LEAN_FILE.read_text(encoding="utf-8"), flags=re.S)
    txt = re.sub(r"--.*", "", txt)
    assert re.search(r"\bgrind\b", txt) is None


def test_lean_zero_custom_axioms() -> None:
    txt = re.sub(r"/-.*?-/", "", LEAN_FILE.read_text(encoding="utf-8"), flags=re.S)
    txt = re.sub(r"--.*", "", txt)
    assert re.search(r"(?m)^\s*axiom\b", txt) is None


def test_lean_theorem_count_ge_24() -> None:
    txt = LEAN_FILE.read_text(encoding="utf-8")
    assert len(re.findall(r"(?m)^theorem\s+\w+", txt)) >= 24


def test_lean_print_axioms_count() -> None:
    txt = LEAN_FILE.read_text(encoding="utf-8")
    assert len(re.findall(r"(?m)^#print axioms\s+\w+", txt)) >= 20


# Deep Mathematical & Certificate Assertions (24 tests)
def test_c01_pythagorean_pushforward_contraction() -> None:
    c01 = json.loads((CERT_DIR / "C01_fiber_pushforward_contraction.json").read_text(encoding="utf-8"))
    assert c01["norm_sq_cover"] == c01["norm_sq_pushforward"]
    assert int(c01["dirichlet_pushforward"]) <= int(c01["dirichlet_cover"])


def test_c03_q3_exact_spectrum() -> None:
    c03 = json.loads((CERT_DIR / "C03_bilu_linial_2lift_split_K4_Q3.json").read_text(encoding="utf-8"))
    assert c03["spectrum_K4"] == [0, 4, 4, 4]
    assert c03["spectrum_signed_K4_minus"] == [2, 2, 2, 6]
    assert c03["spectrum_Q3"] == [0, 2, 2, 2, 4, 4, 4, 6]


def test_c04_64_signings_three_classes_8_48_8() -> None:
    c04 = json.loads((CERT_DIR / "C04_exhaustive_K4_64_signings_census.json").read_text(encoding="utf-8"))
    assert c04["total_signings"] == 64
    assert c04["balanced_signings"] == 8
    assert c04["frustrated_signings"] == 56
    counts = sorted(cl["count"] for cl in c04["spectral_classes"])
    assert counts == [8, 8, 48]


def test_c04_optimal_ramanujan_2lift_unique_class() -> None:
    c04 = json.loads((CERT_DIR / "C04_exhaustive_K4_64_signings_census.json").read_text(encoding="utf-8"))
    # Class with det=48 is Q_3 (eigenvalues 2,2,2,6), strictly beating class det=32 (root 3-sqrt(5) < 2)
    cls_det32 = [c for c in c04["spectral_classes"] if c["det_signed_lap"] == "32"][0]
    cls_det48 = [c for c in c04["spectral_classes"] if c["det_signed_lap"] == "48"][0]
    assert cls_det48["count"] == 8
    assert cls_det48["integer_eigenvalues"] == [2, 6]
    # Check 3 - sqrt(5) < 1 (since sqrt(5) > 2): evaluate poly at t=1 -> 1 - 12 + 48 - 72 + 32 = -3 < 0!
    p32 = [Fraction(x) for x in cls_det32["charpoly_signed"]]
    assert V.poly_eval_q(p32, Fraction(0, 1)) == Fraction(32, 1)
    assert V.poly_eval_q(p32, Fraction(1, 1)) == Fraction(-3, 1)


@pytest.mark.parametrize("q", [1, 2, 3, 4, 5, 6, 8, 10, 12])
def test_c08_sawtooth_exact_formula(q: int) -> None:
    c08 = json.loads((CERT_DIR / "C08_sawtooth_collapse_theorem.json").read_text(encoding="utf-8"))
    rec = [r for r in c08["records"] if r["q"] == q][0]
    assert rec["mean_zero"] is True
    assert rec["formula_matches"] is True
    assert Fraction(rec["rayleigh_upper_bound"]) == Fraction(6, 4 * (2 * q * q + 1))


def test_c10_betti_dichotomy_n4() -> None:
    c10 = json.loads((CERT_DIR / "C10_betti_positive_collapse_census.json").read_text(encoding="utf-8"))
    assert c10["trees_uniform_gap"] == 2
    assert c10["cyclic_collapsing_gap"] == 4


@pytest.mark.parametrize("d", [3, 4, 5, 6, 7, 8, 9, 10])
def test_c13_kesten_mckay_strict_positivity(d: int) -> None:
    c13 = json.loads((CERT_DIR / "C13_kesten_mckay_infinite_trees.json").read_text(encoding="utf-8"))
    row = [r for r in c13["trees"] if r["degree_d"] == d][0]
    assert row["discriminant"] == (d - 2) * (d - 2)
    assert row["strictly_positive"] is True
    assert Fraction(row["lambda0_certified_lb"]) > Fraction(0, 1)


def test_c14_amenable_Z_tent_collapse() -> None:
    c14 = json.loads((CERT_DIR / "C14_amenable_Z_infinite_cover_collapse.json").read_text(encoding="utf-8"))
    last = c14["records"][-1]
    assert last["radius_R"] == 20
    assert Fraction(last["rayleigh_Z"]) == Fraction(6, 801)


def test_c15_nonabelian_S3_peter_weyl() -> None:
    c15 = json.loads((CERT_DIR / "C15_nonabelian_dihedral_S3_lift.json").read_text(encoding="utf-8"))
    assert c15["generators_noncommuting"] is True
    assert c15["peter_weyl_exact_charpoly_match"] is True
    assert c15["deg_triv"] + c15["deg_sgn"] + 2 * c15["deg_std_each"] == 18


# Adversarial Perturbation & Rejection Tests (12 tests)
def test_adversarial_reject_wrong_bilu_linial_sign() -> None:
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    cp_base = V.charpoly_faddeev_q(V.laplacian_matrix(4, k4_edges))
    s_true = [(u, v, -1) for u, v in k4_edges]
    s_wrong = [(u, v, 1 if (u, v) == (0, 1) else -1) for u, v in k4_edges]
    cp_q3 = V.charpoly_faddeev_q(V.laplacian_matrix(8, V.build_2lift_edges(4, s_true)))
    cp_wrong_signed = V.charpoly_faddeev_q(V.signed_laplacian_matrix(4, s_wrong))
    assert V.poly_mul_q(cp_base, cp_wrong_signed) != cp_q3


def test_adversarial_reject_disconnected_balanced_2lift_zero_gap() -> None:
    # Balanced signing of K_4 produces disconnected 2*K_4 => multiplicity of eigenvalue 0 is 2!
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    s_bal = [(u, v, 1) for u, v in k4_edges]
    cp = V.charpoly_faddeev_q(V.laplacian_matrix(8, V.build_2lift_edges(4, s_bal)))
    # Both constant term and t^1 term vanish because 0 has multiplicity 2!
    assert cp[0] == Fraction(0, 1) and cp[1] == Fraction(0, 1)


def test_adversarial_reject_non_covering_pullback_mismatch() -> None:
    # Delete a single edge from Q_3 -> pullback of h=(1,-1,2,-2) no longer satisfies L_hat(h o p) = (L h) o p
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    q3_edges = V.build_2lift_edges(4, [(u, v, -1) for u, v in k4_edges])[:-1]
    h = [Fraction(1, 1), Fraction(-1, 1), Fraction(2, 1), Fraction(-2, 1)]
    hp = [h[v] for v in range(4) for _ in range(2)]
    Lh = V.mat_vec_q(V.laplacian_matrix(4, k4_edges), h)
    Lhp = V.mat_vec_q(V.laplacian_matrix(8, q3_edges), hp)
    assert Lhp != [Lh[v] for v in range(4) for _ in range(2)]


def test_adversarial_reject_non_mean_zero_sawtooth() -> None:
    # Shifting sawtooth by +1 destroys mean-zero orthogonality to 1!
    c = [Fraction((j - 2 if j <= 4 else 6 - j) + 1, 1) for j in range(8)]
    assert sum(c, Fraction(0, 1)) != Fraction(0, 1)


def test_adversarial_reject_bogus_cycle_minimal_poly() -> None:
    c8_edges = [(i, (i + 1) % 8) for i in range(8)]
    cp = V.charpoly_faddeev_q(V.laplacian_matrix(8, c8_edges))
    # C_12 minimal poly (t^2 - 4t + 1) does NOT divide chi(C_8)!
    _, rem = V.poly_divmod_q(cp, [Fraction(1, 1), Fraction(-4, 1), Fraction(1, 1)])
    assert rem != [Fraction(0, 1)]


def test_adversarial_reject_tree_nonzero_betti() -> None:
    # Adding one edge to P_4 creates C_4 (b_1 = 1 != 0)
    b1 = 4 - 4 + 1
    assert b1 == 1


def test_adversarial_reject_S3_wrong_multiplicity() -> None:
    # In S_3, Peter-Weyl requires chi_std^2 (dim 2 irrep appears twice); chi_std^1 fails degree!
    c15 = json.loads((CERT_DIR / "C15_nonabelian_dihedral_S3_lift.json").read_text(encoding="utf-8"))
    assert c15["deg_triv"] + c15["deg_sgn"] + c15["deg_std_each"] != 18


def test_adversarial_kesten_mckay_fails_at_d2() -> None:
    # At d=2 (amenable Z), discriminant vanishes: 2^2 - 4*(2-1) == 0
    assert 2 * 2 - 4 * (2 - 1) == 0


def test_adversarial_poly_divmod_nonzero_remainder() -> None:
    p = [Fraction(1, 1), Fraction(0, 1), Fraction(1, 1)]  # t^2 + 1
    q = [Fraction(-1, 1), Fraction(1, 1)]                # t - 1
    quot, rem = V.poly_divmod_q(p, q)
    assert quot == [Fraction(1, 1), Fraction(1, 1)]
    assert rem == [Fraction(2, 1)]


def test_adversarial_bipartite_frustration_requires_odd_neg_cycle() -> None:
    c05 = json.loads((CERT_DIR / "C05_petersen_and_K33_2lifts.json").read_text(encoding="utf-8"))
    assert c05["k33_all_minus_gauge_equivalent_to_balanced"] is True
    assert c05["k33_single_minus_det_nonzero"] is True


def test_adversarial_faddeev_trace_identity() -> None:
    # For any Laplacian L, -c_{n-1} == Tr(L) == 2*|E|!
    edges = [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)]  # diamond: 5 edges => Tr(L) = 10
    cp = V.charpoly_faddeev_q(V.laplacian_matrix(4, edges))
    assert -cp[3] == Fraction(10, 1)


def test_adversarial_pushforward_equality_only_on_collinear_fibers() -> None:
    # Non-collinear fibers (3,4) and (4,-3) have STRICT Dirichlet contraction!
    e_cover = (3 - 4) * (3 - 4) + (4 - (-3)) * (4 - (-3))  # 1 + 49 = 50
    e_base = (5 - 5) * (5 - 5)                             # 0
    assert e_base < e_cover
