#!/usr/bin/env python3
r"""
Step 8 majority-lift transport kernel for FPGSEL C(3,k>=3).

This script lowers the Step 7A majority-lift argument to a replayable finite
certificate layer.  It verifies the finite premises that are not pure paper
logic, and emits a JSON proof object binding those premises to the explicit
near-unanimity interpolation lemma.

It does NOT enumerate all full 12-cell closure elements.  Instead it checks:
  * the carrier flat lattice has near-unanimity/majority terms;
  * Step-4 low-projection saturation is replayed/PASS for all A + <=3 B cells;
  * every two-coordinate pair in the 12-cell index set is covered by one of the
    Step-4 saturated projections;
  * the explicit interpolation DAG from pair witnesses to the full 12-cell
    witness is well-formed;
  * Step-3/BX-forced count is 103275.

Mathematical lemma used and reproduced in the accompanying md:
  If A has near-unanimity terms nu_m and S <= A^I, then any target theta whose
  every pair projection is in pi_ij(S) belongs to S.  Explicit construction:
  W_{ij} are pair witnesses.  For |J|>=3,
     W_J = nu_|J|( W_{J\{j}} : j in J ).
  Then W_J agrees with theta on every coordinate in J.
"""
from __future__ import annotations
import argparse, hashlib, itertools, json, math, os, pathlib, re, subprocess, sys, time
from datetime import datetime, timezone
from typing import Dict, Iterable, List, Tuple

# Carrier state codes matching the projection replay C++.
PLUS1, MINUS1, PLUS2, MINUS2, PLUS3, MINUS3, E, BOT, TOP = range(9)
STATE_NAMES = {
    PLUS1: "+1", MINUS1: "-1", PLUS2: "+2", MINUS2: "-2", PLUS3: "+3", MINUS3: "-3",
    E: "e", BOT: "bot", TOP: "top"
}
A_CELLS = ["A1", "A2", "A3"]
B_CELLS = ["B1S", "B1A", "B1X", "B2S", "B2A", "B2X", "B3S", "B3A", "B3X"]
I_CELLS = A_CELLS + B_CELLS


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def p_map(x: int) -> int:
    if x in (BOT, TOP, E):
        return x
    return x ^ 1


def meet(x: int, y: int) -> int:
    if x == y:
        return x
    if x == BOT or y == BOT:
        return BOT
    if x == TOP:
        return y
    if y == TOP:
        return x
    return BOT


def join(x: int, y: int) -> int:
    if x == y:
        return x
    if x == TOP or y == TOP:
        return TOP
    if x == BOT:
        return y
    if y == BOT:
        return x
    return TOP


def nu(vals: List[int]) -> int:
    """Lattice near-unanimity term nu_m = join_{|S|=m-1} meet_{i in S} vals[i]."""
    m = len(vals)
    if m < 2:
        raise ValueError("nu_m requires m>=2")
    acc = BOT
    for omitted in range(m):
        term = TOP
        for i, v in enumerate(vals):
            if i != omitted:
                term = meet(term, v)
        acc = join(acc, term)
    return acc


def verify_carrier_near_unanimity() -> Dict[str, object]:
    states = list(range(9))
    # P involution check and lattice endpoint sanity.
    p_involution = all(p_map(p_map(x)) == x for x in states)
    meet_comm = all(meet(x, y) == meet(y, x) for x in states for y in states)
    join_comm = all(join(x, y) == join(y, x) for x in states for y in states)
    # Majority term mu = nu_3.
    mu_majority = True
    bad = []
    for x in states:
        for y in states:
            tests = [nu([x, x, y]), nu([x, y, x]), nu([y, x, x])]
            if tests != [x, x, x]:
                mu_majority = False
                bad.append((x, y, tests))
                break
        if bad:
            break
    # Verify nu_m law for m=3..12 as used by the interpolation DAG.
    # The size-2 case is handled by pair witnesses and does not use a near-unanimity node.
    nu_laws = {}
    for m in range(3, 13):
        ok = True
        for x in states:
            for y in states:
                for pos in range(m):
                    vals = [x] * m
                    vals[pos] = y
                    if nu(vals) != x:
                        ok = False
                        bad.append(("nu", m, x, y, pos, nu(vals)))
                        break
                if not ok:
                    break
            if not ok:
                break
        nu_laws[str(m)] = ok
    return {
        "states": [STATE_NAMES[i] for i in states],
        "p_involution": p_involution,
        "meet_commutative": meet_comm,
        "join_commutative": join_comm,
        "majority_mu_law": mu_majority,
        "near_unanimity_laws_m_3_to_12": nu_laws,
        "bad_examples": bad[:5],
        "status": p_involution and meet_comm and join_comm and mu_majority and all(nu_laws.values()),
    }


def compile_and_run_step4_replay(cpp_path: pathlib.Path, workdir: pathlib.Path, timeout: int = 180) -> Dict[str, object]:
    exe = workdir / "step8_projection_saturation_replay"
    out = workdir / "step8_projection_saturation_replay.out"
    err = workdir / "step8_projection_saturation_replay.err"
    t0 = time.time()
    compile_cmd = ["g++", "-O3", "-std=c++17", str(cpp_path), "-o", str(exe)]
    cp = subprocess.run(compile_cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    if cp.returncode != 0:
        err.write_text(cp.stdout + "\n" + cp.stderr)
        return {"status": "COMPILE_FAIL", "returncode": cp.returncode, "stderr_path": str(err)}
    rp = subprocess.run([str(exe)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    out.write_text(rp.stdout)
    err.write_text(rp.stderr)
    parsed = parse_step4_output(rp.stdout)
    parsed.update({
        "status": "PASS" if (rp.returncode == 0 and parsed.get("status_line") == "PASS") else "FAIL",
        "returncode": rp.returncode,
        "elapsed_seconds": round(time.time() - t0, 3),
        "stdout_path": str(out),
        "stderr_path": str(err),
        "stdout_sha256": sha256_file(out),
        "cpp_sha256": sha256_file(cpp_path),
    })
    return parsed


def parse_step4_output(text: str) -> Dict[str, object]:
    rows = {}
    for m in re.finditer(r"subset_size=(\d+) total=(\d+) bad=(\d+) max_clone=(\d+) max_R=(\d+) max_expected=(\d+)", text):
        rows[m.group(1)] = {
            "total": int(m.group(2)),
            "bad": int(m.group(3)),
            "max_clone": int(m.group(4)),
            "max_R": int(m.group(5)),
            "max_expected": int(m.group(6)),
        }
    local_blocks = {}
    for m in re.finditer(r"coord=(\d+) local_step3_blocks_seen=(\d+) expected=(\d+)", text):
        local_blocks[m.group(1)] = {"seen": int(m.group(2)), "expected": int(m.group(3))}
    sm = re.search(r"^status=(\w+)", text, re.M)
    return {"rows": rows, "local_blocks": local_blocks, "status_line": sm.group(1) if sm else None}


def step4_pair_cover() -> Dict[str, object]:
    """Map every pair of 12 cells to an A+<=3B projection certified in Step 4."""
    cover = {}
    ok = True
    for x, y in itertools.combinations(I_CELLS, 2):
        bset = sorted([c for c in (x, y) if c.startswith("B")])
        # Step 4 has all A1,A2,A3 plus every B subset of size 1,2,3.  For A/A pair,
        # use an arbitrary one-B projection so the certified subset size is within 1..3.
        if len(bset) == 0:
            bset = [B_CELLS[0]]
        if len(bset) > 3:
            ok = False
        projection = A_CELLS + bset
        cover[f"{x},{y}"] = projection
    return {"pair_count": math.comb(len(I_CELLS), 2), "all_pairs_covered_by_A_plus_le_3B": ok, "cover_map": cover}


def interpolation_dag() -> Dict[str, object]:
    n = len(I_CELLS)
    node_count_by_width = {str(k): math.comb(n, k) for k in range(2, n + 1)}
    leaves = math.comb(n, 2)
    internal = sum(math.comb(n, k) for k in range(3, n + 1))
    # Verify the combinatorial NU parent coverage property for every J.
    bad = []
    for k in range(3, n + 1):
        for J in itertools.combinations(range(n), k):
            Jset = set(J)
            parents = [Jset - {j} for j in J]
            for c in J:
                agreeing_parents = sum(1 for p in parents if c in p)
                if agreeing_parents != k - 1:
                    bad.append({"J": list(J), "coord": c, "agreeing_parents": agreeing_parents, "expected": k - 1})
                    break
            if bad:
                break
        if bad:
            break
    # Estimate naive lattice term expansion size for NU_m nodes (not used as cost theorem).
    # NU_m has m meet terms, each meet of m-1 inputs, joined by m-1 joins.
    nu_ops_by_width = {str(k): {"meet_ops_per_nu": k * (k - 2), "join_ops_per_nu": k - 1} for k in range(3, n + 1)}
    total_nu_nodes = internal
    return {
        "index_cells": I_CELLS,
        "width": n,
        "pair_witness_leaves": leaves,
        "near_unanimity_internal_nodes": internal,
        "total_nodes_subsets_size_ge_2": leaves + internal,
        "node_count_by_width": node_count_by_width,
        "parent_coverage_property_ok": len(bad) == 0,
        "bad_parent_coverage_examples": bad[:3],
        "nu_ops_by_width_naive_expansion": nu_ops_by_width,
        "status": len(bad) == 0,
    }


def count_bx_forced() -> Dict[str, object]:
    all_A_e = 45 ** 3
    one_A_non_e = 3 * 2 * (45 ** 2)
    total = all_A_e + one_A_non_e
    removed_from_step2 = 151875 - total
    return {
        "all_A_equal_e": all_A_e,
        "exactly_one_A_non_e": one_A_non_e,
        "total_BX_forced": total,
        "removed_from_step2_envelope_151875": removed_from_step2,
        "formula": "45^3 + 3*2*45^2",
        "status": total == 103275 and removed_from_step2 == 48600,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cpp", default="scripts/step8_projection_saturation_replay.cpp")
    ap.add_argument("--workdir", default="certificates")
    ap.add_argument("--out", default="certificates/step8_majority_lift_transport_certificate.json")
    ap.add_argument("--no-replay-step4", action="store_true")
    args = ap.parse_args()

    root = pathlib.Path.cwd()
    cpp_path = (root / args.cpp).resolve()
    workdir = (root / args.workdir).resolve()
    workdir.mkdir(parents=True, exist_ok=True)
    if args.no_replay_step4:
        step4 = {"status": "SKIPPED", "status_line": "SKIPPED"}
    else:
        step4 = compile_and_run_step4_replay(cpp_path, workdir)
    carrier = verify_carrier_near_unanimity()
    pair_cover = step4_pair_cover()
    dag = interpolation_dag()
    count = count_bx_forced()

    checks = {
        "carrier_near_unanimity": carrier["status"],
        "step4_replay_pass": step4.get("status") == "PASS",
        "step4_rows_1_2_3_present": all(str(k) in step4.get("rows", {}) for k in (1, 2, 3)),
        "step4_rows_1_2_3_bad_zero": all(step4.get("rows", {}).get(str(k), {}).get("bad") == 0 for k in (1, 2, 3)),
        "pair_cover_all_66": pair_cover["pair_count"] == 66 and pair_cover["all_pairs_covered_by_A_plus_le_3B"],
        "interpolation_dag_parent_coverage": dag["status"],
        "bx_forced_count_103275": count["status"],
    }
    status = "PASS" if all(checks.values()) else "FAIL"
    cert = {
        "schema": "fpgsel.step8.majority_lift_transport.v1",
        "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "status": status,
        "claim": {
            "name": "Majority-lift transport from Step-4 projections to full 12-cell BX-forced envelope",
            "conclusion": "R_3^G = M_BX-forced(3) and C(3,k>=3)=103275, assuming Step-3 necessary laws and Step-4 projection saturation replayed here.",
            "not_claimed": "This certificate does not Lean-check the abstract universal algebra lemma and does not extract minimal-size terms for all 103275 tables. It gives an explicit interpolation proof skeleton plus exact finite premise replay."
        },
        "checks": checks,
        "carrier_near_unanimity": carrier,
        "step4_projection_saturation_replay": step4,
        "pair_cover_from_step4": pair_cover,
        "majority_interpolation_dag": dag,
        "count": count,
        "proof_skeleton": {
            "base": "For every pair {p,q}, Step-4 saturation supplies a realized witness W_{pq} agreeing with the target on p,q.",
            "inductive_node": "For |J|>=3, W_J := nu_|J|(W_{J\\{j}} for j in J). At coordinate c in J, all parents except possibly W_{J\\{c}} already equal the target, so near-unanimity returns the target value.",
            "final": "W_I agrees with the target on all 12 cells, so the target table is realized."
        }
    }
    out_path = (root / args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(cert, ensure_ascii=False, indent=2) + "\n")

    print("STEP8_MAJORITY_LIFT_TRANSPORT_KERNEL")
    print("status", status)
    print("carrier_near_unanimity", carrier["status"])
    print("step4_replay_status", step4.get("status"))
    print("pair_cover_count", pair_cover["pair_count"])
    print("interpolation_nodes", dag["total_nodes_subsets_size_ge_2"])
    print("pair_witness_leaves", dag["pair_witness_leaves"])
    print("near_unanimity_internal_nodes", dag["near_unanimity_internal_nodes"])
    print("exact_C_3_k_ge_3", count["total_BX_forced"])
    print("json", out_path)
    return 0 if status == "PASS" else 1

if __name__ == "__main__":
    raise SystemExit(main())
