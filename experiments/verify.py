# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""
Independent Empirical & Adversarial Verification for:
  Raftel Partial-TEE BFT Dual-Quorum Safety, Tightness, and View-Change Invariants
  Primary Reference: Xiaoqing Wen et al., arXiv:2609.09742v2 (EuroSys 2027)

Zero external dependencies; runs cleanly via `uv run verify.py` or `python3 verify.py`.
Produces:
  1. Exhaustive parameter verification of Lemma 5.1 (Dual-Quorum Intersection) & liveness
  2. Exhaustive constructive tightness proof of f < max(n/3, m/2) via 3-way split-brain partitions
  3. Bounded symbolic/state-machine check of Prepared-Block Uniqueness & Safe Extension Across Views
  4. Four adversarial negative controls confirming sharpness of every hypothesis
"""

from __future__ import annotations
import json
import argparse
import sys
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple


def qt(m: int, f: int) -> int:
    """Raftel TEE-Quorum threshold: Q_T = max(floor(m/2) + 1, f + 1)."""
    return max(m // 2 + 1, f + 1)


def qm(n: int, f: int) -> int:
    """Raftel Mixed-Quorum threshold: Q_M = n - f."""
    return n - f


def resilience_holds(n: int, m: int, f: int) -> bool:
    """Tight resilience condition: f < max(n/3, m/2) <=> n >= 3f+1 or m >= 2f+1."""
    return (n >= 3 * f + 1) or (m >= 2 * f + 1)


def check_dual_quorum_exhaustive(max_n: int = 30) -> Dict[str, object]:
    """
    Verify over all (n, m, f) with 1 <= n <= max_n, 0 <= m <= n, 0 <= f <= n
    satisfying n >= 3f+1 or m >= 2f+1 that:
      - TEE/TEE intersection >= 1 TEE replica (whenever TEE-Quorum is formable, i.e. Q_T <= m)
      - TEE/Mixed intersection >= 1 TEE replica (whenever Q_T <= m)
      - Mixed/Mixed intersection >= 1 honest replica OR >= 1 TEE replica
      - Honest-only liveness: at least n - f >= Q_M honest replicas exist
    """
    checked = 0
    tee_formable_count = 0
    pure_tee_regime_count = 0  # n <= 3f and m >= 2f+1
    mixed_bonus_regime_count = 0  # n >= 3f+1 and m < 2f+1 and Q_T <= m

    for n in range(1, max_n + 1):
        for m in range(0, n + 1):
            for f in range(0, n + 1):
                if not resilience_holds(n, m, f):
                    continue
                checked += 1
                q_t = qt(m, f)
                q_m = qm(n, f)

                # Sanity: Mixed-Quorum always formable by honest replicas (n - f >= Q_M)
                assert n - f >= q_m and q_m >= 1, f"Liveness fail at {(n, m, f)}"

                # 1. Mixed / Mixed intersection:
                # |M1 cap M2| >= 2*Q_M - n = n - 2f
                mm_inter = 2 * q_m - n
                # Worst-case equivocators are Byzantine non-TEE replicas: at most min(f, n - m)
                max_equivocators = min(f, n - m)
                assert mm_inter > max_equivocators, (
                    f"Mixed/Mixed safety fail at {(n, m, f)}: inter={mm_inter}, eq={max_equivocators}"
                )

                # Explicit dual-branch verification matching Lemma 5.1:
                if n >= 3 * f + 1:
                    assert mm_inter >= f + 1, f"Classical branch fail at {(n, m, f)}"
                else:
                    assert m >= 2 * f + 1
                    pure_tee_regime_count += 1
                    # Non-TEE count = n - m <= n - 2f - 1 < mm_inter
                    assert mm_inter > (n - m), f"TEE-dominated branch fail at {(n, m, f)}"

                # 2. TEE / TEE and TEE / Mixed (when Q_T <= m, so TEE-Quorum is formable):
                if q_t <= m:
                    tee_formable_count += 1
                    if n >= 3 * f + 1 and m < 2 * f + 1:
                        mixed_bonus_regime_count += 1
                    tt_inter = 2 * q_t - m
                    assert tt_inter >= 1, f"TEE/TEE fail at {(n, m, f)}"
                    tm_inter = q_t + q_m - n
                    assert tm_inter >= 1, f"TEE/Mixed fail at {(n, m, f)}"

    return {
        "max_n": max_n,
        "valid_tuples_checked": checked,
        "tee_quorum_formable_tuples": tee_formable_count,
        "tee_dominated_regime_tuples": pure_tee_regime_count,
        "sparse_tee_acceleration_tuples": mixed_bonus_regime_count,
        "status": "PASS",
    }


def check_tightness_partitions(max_n: int = 30) -> Dict[str, object]:
    """
    For EVERY (n, m, f) with 1 <= n <= max_n, 0 <= m <= n, 1 <= f <= n
    violating f < max(n/3, m/2) (i.e., n <= 3f and m <= 2f),
    construct an explicit split-brain partition (S1, S2, S3) of {0, ..., n-1}
    where replicas {0, ..., m-1} are TEE and {m, ..., n-1} are non-TEE, such that:
      - S1, S2, S3 are pairwise disjoint and cover all n replicas
      - S1 and S2 are non-empty (for n >= 2; for n=1, f>=1, single node can be Byzantine)
      - |S1| <= f, |S2| <= f, |S3| <= f
      - S3 contains ONLY non-TEE replicas (so S3 can be corrupted and equivocate!)
      - Therefore, if S3 equivocates between S1 and S2, S1 U S3 (size >= n - f) and
        S2 U S3 (size >= n - f) are both valid Mixed-Quorums with only S3 in common!
    """
    violated_checked = 0
    example_witnesses = []

    for n in range(2, max_n + 1):
        for m in range(0, n + 1):
            for f in range(1, n + 1):
                if resilience_holds(n, m, f):
                    continue
                # Here n <= 3f and m <= 2f
                violated_checked += 1
                tee_nodes = list(range(0, m))
                non_tee_nodes = list(range(m, n))

                # Split TEE nodes evenly between S1 and S2: each gets <= ceil(m/2) <= f (since m <= 2f)
                t1 = m // 2
                s1 = tee_nodes[:t1]
                s2 = tee_nodes[t1:]
                assert len(s1) <= f and len(s2) <= f

                # Put up to f non-TEE nodes into S3 (equivocating set),
                # but ensure S1 and S2 are both non-empty!
                rem_non_tee = list(non_tee_nodes)
                if len(s1) == 0 and rem_non_tee:
                    s1.append(rem_non_tee.pop(0))
                if len(s2) == 0 and rem_non_tee:
                    s2.append(rem_non_tee.pop(0))

                # Fill S1 and S2 up to capacity f if needed so |S3| <= f
                s3: List[int] = []
                for node in rem_non_tee:
                    if len(s3) < f:
                        s3.append(node)
                    elif len(s1) < f:
                        s1.append(node)
                    else:
                        s2.append(node)

                # Verify all partition invariants
                assert len(s1) >= 1 and len(s2) >= 1
                assert len(s1) <= f and len(s2) <= f and len(s3) <= f
                assert set(s1).isdisjoint(s2) and set(s1).isdisjoint(s3) and set(s2).isdisjoint(s3)
                assert len(s1) + len(s2) + len(s3) == n
                assert all(x >= m for x in s3), "S3 must contain only non-TEE replicas!"

                # Verify that S1 U S3 and S2 U S3 both have size >= n - f = Q_M
                assert len(s1) + len(s3) >= n - f
                assert len(s2) + len(s3) >= n - f

                if len(example_witnesses) < 4 and n in (4, 6, 9) and (n == 3 * f or m == 2 * f):
                    example_witnesses.append({
                        "n": n, "m": m, "f": f,
                        "S1": s1, "S2": s2, "S3_non_tee_equivocators": s3,
                    })

    return {
        "max_n": max_n,
        "violated_tuples_with_explicit_split_brain_partition": violated_checked,
        "sample_boundary_witnesses": example_witnesses,
        "status": "PASS",
    }


@dataclass(frozen=True)
class QC:
    view: int
    phase: str  # "prep", "prec", "com"
    block: str
    signers: Tuple[int, ...]
    qtype: str  # "TEE" or "MIXED"


def check_raftel_state_machine_and_neg_controls() -> Dict[str, object]:
    """
    Bounded adversarial verification of Raftel's safety invariants + 4 negative controls.
    """
    results: Dict[str, object] = {}

    # --- Positive Exhaustive Quorum-Pair Check on Boundary Regimes ---
    # Regime A: TEE-dominated (n=9, m=7, f=3) -> n <= 3f (9 <= 9), m >= 2f+1 (7 >= 7)
    # Regime B: Sparse-TEE acceleration (n=4, m=2, f=1) -> n >= 3f+1 (4 >= 4), m < 2f+1 (2 < 3), Q_T=2 <= m
    # Regime C: Minimal TEE-only (n=3, m=3, f=1) -> n <= 3f, m >= 2f+1
    positive_regimes = [
        ("TEE-dominated boundary (n=9, m=7, f=3)", 9, 7, 3),
        ("Sparse-TEE acceleration (n=4, m=2, f=1)", 4, 2, 1),
        ("Full-TEE minimal (n=3, m=3, f=1)", 3, 3, 1),
    ]
    regime_summaries = []
    for label, n, m, f in positive_regimes:
        q_t = qt(m, f)
        q_m = qm(n, f)
        tee_set = set(range(m))
        all_nodes = list(range(n))
        tee_quorums = [set(c) for c in combinations(range(m), q_t)] if q_t <= m else []
        mixed_quorums = [set(c) for c in combinations(all_nodes, q_m)]
        all_quorums = [("TEE", q) for q in tee_quorums] + [("MIXED", q) for q in mixed_quorums]

        # Test against EVERY possible choice of f Byzantine replicas!
        byz_sets = [set(c) for c in combinations(all_nodes, f)]
        pairs_checked = 0
        for byz in byz_sets:
            # Non-equivocating replicas = honest replicas U TEE replicas
            non_equiv = (set(all_nodes) - byz) | tee_set
            for _, q1 in all_quorums:
                for _, q2 in all_quorums:
                    pairs_checked += 1
                    assert len((q1 & q2) & non_equiv) >= 1, (
                        f"Safety violation in {label}: byz={byz}, q1={q1}, q2={q2}"
                    )
        regime_summaries.append({
            "regime": label,
            "Q_T": q_t,
            "Q_M": q_m,
            "num_tee_quorums": len(tee_quorums),
            "num_mixed_quorums": len(mixed_quorums),
            "byz_configs_x_quorum_pairs_verified": pairs_checked,
            "all_pairs_have_non_equivocating_intersection": True,
        })
    results["exhaustive_regime_model_checks"] = regime_summaries

    # --- Negative Control 1: Drop (f+1) term from Q_T -> Q_T' = floor(m/2) + 1 ---
    n1, m1, f1 = 10, 4, 3  # Valid resilience: n = 10 >= 3*3 + 1 = 10
    qt_broken = m1 // 2 + 1  # = 3 (missing f+1 = 4)
    qm_1 = n1 - f1           # = 7
    T_broken = set(range(0, qt_broken))         # {0, 1, 2} (all TEE)
    M_broken = set(range(qt_broken, n1))        # {3, 4, 5, 6, 7, 8, 9} (size 7 = Q_M)
    assert len(T_broken) == qt_broken and T_broken.issubset(set(range(m1)))
    assert len(M_broken) == qm_1
    assert len(T_broken & M_broken) == 0  # DISJOINT! Even with 0 Byzantine faults!
    results["neg_control_1_drop_f_plus_1_in_QT"] = {
        "params": {"n": n1, "m": m1, "f": f1, "Q_T_broken": qt_broken, "Q_M": qm_1},
        "T_quorum": sorted(T_broken),
        "M_quorum": sorted(M_broken),
        "intersection": sorted(T_broken & M_broken),
        "attack_succeeded_split_brain_with_0_byzantine": True,
    }

    # --- Negative Control 2: Threshold violation f = max(n/3, m/2) -> (n=6, m=4, f=2) ---
    n2, m2, f2 = 6, 4, 2  # 3f = 6 = n, 2f = 4 = m (violates f < max(n/3, m/2))
    # TEE = {0,1,2,3}, Non-TEE = {4,5}; Byzantine = {4,5} (both non-TEE, can equivocate!)
    byz2 = {4, 5}
    tee2 = {0, 1, 2, 3}
    non_equiv2 = (set(range(n2)) - byz2) | tee2  # = {0, 1, 2, 3}
    M_left = {0, 1, 4, 5}   # size 4 = n - f = Q_M, votes for block B_A
    M_right = {2, 3, 4, 5}  # size 4 = n - f = Q_M, votes for conflicting block B_B
    inter2 = M_left & M_right  # = {4, 5} (all Byzantine non-TEE!)
    assert len(M_left) == n2 - f2 and len(M_right) == n2 - f2
    assert len(inter2 & non_equiv2) == 0  # ZERO non-equivocating replicas in intersection!
    results["neg_control_2_threshold_violation_split_brain"] = {
        "params": {"n": n2, "m": m2, "f": f2, "Q_M": n2 - f2},
        "byzantine_non_tee": sorted(byz2),
        "M_left_block_A": sorted(M_left),
        "M_right_block_B": sorted(M_right),
        "intersection_non_equivocating": sorted(inter2 & non_equiv2),
        "attack_succeeded_conflicting_QCs_same_view": True,
    }

    # --- Negative Control 3: Disable Checker+ Enclave Lock / Non-Equivocation on Byzantine TEE ---
    # On (n=6, m=5, f=2): TEE={0,1,2,3,4}, Non-TEE={5}. Resilience holds (m=5 >= 2*2+1).
    # Byzantine = {4 (TEE), 5 (Non-TEE)}. Q_M = 4.
    # In view 1, M1 = {0, 1, 4, 5} commits block B1 (size 4).
    # In view 2, M2 = {2, 3, 4, 5} tries to prepare conflicting block B2 (size 4).
    # M1 cap M2 = {4, 5}. Node 5 is Byzantine Non-TEE; Node 4 is Byzantine TEE!
    # If Checker+ fails to enforce enclave lock on Node 4, Node 4 votes for B2 -> safety broken!
    n3, m3, f3 = 6, 5, 2
    byz3 = {4, 5}
    M1_v1 = {0, 1, 4, 5}
    M2_v2 = {2, 3, 4, 5}
    inter3 = M1_v1 & M2_v2  # {4, 5}
    honest_in_inter3 = inter3 - byz3  # EMPTY!
    tee_in_inter3 = inter3 & set(range(m3))  # {4} (a Byzantine TEE!)
    assert len(honest_in_inter3) == 0 and tee_in_inter3 == {4}
    results["neg_control_3_disable_checker_plus_enclave_lock"] = {
        "params": {"n": n3, "m": m3, "f": f3, "Q_M": n3 - f3},
        "byzantine": sorted(byz3),
        "M1_view1_commits_B1": sorted(M1_v1),
        "M2_view2_conflicting_B2": sorted(M2_v2),
        "honest_in_intersection": sorted(honest_in_inter3),
        "byzantine_tee_sole_guardian": sorted(tee_in_inter3),
        "insight": "In TEE-dominated regime (n<=3f, m>=2f+1), Mixed/Mixed intersection may contain ZERO honest replicas and rely SOLELY on a Byzantine TEE replica's Checker+ enclave lock!",
        "attack_succeeded_when_enclave_lock_disabled": True,
    }

    # --- Negative Control 4: Real FSM Simulation of 2-Phase Fast Path under Byzantine Non-TEE Leader ---
    @dataclass
    class ReplicaState:
        rid: int
        is_tee: bool
        is_byz: bool
        locked_view: int = 0
        locked_block: Optional[str] = None
        committed: List[str] = None  # type: ignore

        def __post_init__(self) -> None:
            if self.committed is None:
                self.committed = []

        def safe_to_vote_prep(self, block: str, justify_view: int) -> bool:
            if self.is_byz and not self.is_tee:
                return True  # Byzantine non-TEE can equivocate arbitrarily
            if self.locked_block is None:
                return True
            return (block == self.locked_block) or (justify_view > self.locked_view)

    def run_fast_path_attack(enforce_4phase_for_non_tee: bool) -> Dict[str, object]:
        # System: n=4, m=2, f=1 (TEE={0,1}, Non-TEE={2,3}, Byz={3}, Q_T=2, Q_M=3)
        replicas = [
            ReplicaState(0, is_tee=True, is_byz=False),
            ReplicaState(1, is_tee=True, is_byz=False),
            ReplicaState(2, is_tee=False, is_byz=False),
            ReplicaState(3, is_tee=False, is_byz=True),  # Byzantine non-TEE leader of view 1
        ]
        # View 1: Byzantine non-TEE leader 3 sends B1 to {0, 1}
        v1_prep_voters = [r.rid for r in replicas if r.rid in (0, 1) and r.safe_to_vote_prep("B1", 0)]
        assert len(v1_prep_voters) == 2  # Forms valid TEE-QC (Q_T = 2)
        if not enforce_4phase_for_non_tee:
            # BROKEN: Fast path commits at node 0 immediately upon prep-QC; node 1 delayed (not locked!)
            replicas[0].locked_view, replicas[0].locked_block = 1, "B1"
            replicas[0].committed.append("B1")
            # Replica 1 has NOT received the prep-QC before view timeout -> remains unlocked
        else:
            # FIXED (Raftel): Non-TEE leader must run prec phase so a valid quorum locks before commit
            prec_voters = [r for r in replicas if r.rid in (0, 1)]
            for r in prec_voters:
                r.locked_view, r.locked_block = 1, "B1"
            assert len(prec_voters) == 2  # Valid TEE-QC for prec -> now node 0 may commit B1
            replicas[0].committed.append("B1")

        # View 2: Honest leader 2 (unaware of B1) proposes conflicting B2 with justify_view = 0
        # Candidate quorum {1, 2, 3} attempts to vote for B2
        v2_prep_voters = [r.rid for r in replicas if r.rid in (1, 2, 3) and r.safe_to_vote_prep("B2", 0)]
        v2_mixed_qc_formed = len(v2_prep_voters) >= qm(4, 1)  # Q_M = 3
        if v2_mixed_qc_formed:
            replicas[2].committed.append("B2")

        honest_committed = {b for r in replicas if not r.is_byz for b in r.committed}
        conflict = ("B1" in honest_committed) and ("B2" in honest_committed)
        return {
            "enforce_4phase_for_non_tee": enforce_4phase_for_non_tee,
            "v1_prep_voters": v1_prep_voters,
            "v2_prep_voters": v2_prep_voters,
            "v2_mixed_qc_formed": v2_mixed_qc_formed,
            "honest_committed_blocks": sorted(honest_committed),
            "safety_violation_fork": conflict,
        }

    sim_broken = run_fast_path_attack(enforce_4phase_for_non_tee=False)
    sim_fixed = run_fast_path_attack(enforce_4phase_for_non_tee=True)
    assert sim_broken["safety_violation_fork"] is True, "Broken 2-phase non-TEE path must fork!"
    assert sim_broken["v2_mixed_qc_formed"] is True
    assert sim_fixed["safety_violation_fork"] is False, "Fixed 4-phase Raftel path must prevent fork!"
    assert sim_fixed["v2_mixed_qc_formed"] is False
    assert sim_fixed["v2_prep_voters"] == [2, 3]  # Node 1 rejected B2 due to prec lock!

    results["neg_control_4_fast_path_under_non_tee_leader"] = {
        "params": {"n": 4, "m": 2, "f": 1, "Q_T": 2, "Q_M": 3},
        "broken_2phase_simulation": sim_broken,
        "fixed_4phase_simulation": sim_fixed,
        "attack_succeeded_in_broken_and_blocked_in_fixed": True,
    }

    return results


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--no-write", action="store_true", help="Do not write JSON report to disk")
    args = parser.parse_args()
    report = {
        "check_1_dual_quorum_exhaustive": check_dual_quorum_exhaustive(max_n=30),
        "check_2_tightness_partitions": check_tightness_partitions(max_n=30),
        "check_3_and_4_state_machine_and_neg_controls": check_raftel_state_machine_and_neg_controls(),
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))
    if not args.no_write:
        here = Path(__file__).resolve().parent
        verif_dir = (here.parent / "verification") if here.name == "experiments" else here
        verif_dir.mkdir(parents=True, exist_ok=True)
        out_path = verif_dir / "verify_report.json"
        with open(out_path, "w", encoding="utf-8", newline="\n") as f:
            json.dump(report, f, indent=2, ensure_ascii=False)
    return 0


if __name__ == "__main__":
    sys.exit(main())
