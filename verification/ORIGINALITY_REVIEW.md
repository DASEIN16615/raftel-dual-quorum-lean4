# Originality & Adversarial Review (Track E — Formal Verification)

## 1. Track Positioning
This work targets **Track E (Formal Methods / Mechanized Protocol Verification)** rather than claiming a new consensus algorithm. Its primary subject is the partial-TEE BFT consensus protocol **Raftel**, introduced by Xiaoqing Wen et al. in *Breaking Fault Lines: Unifying TEE-Assisted BFT Consensus in Partially Trusted Worlds* ([arXiv:2609.09742v2](https://arxiv.org/abs/2609.09742), accepted to EuroSys 2027).

## 2. Literature Comparison & Gap Confirmed
- **Prior work**: Classical BFT bounds ($n \ge 3f+1$, Lamport et al. 1982), homogeneous TEE-assisted BFT ($n \ge 2f+1$, Clement et al. 2012; Damysus, Decouchant et al., EuroSys 2022), and HotStuff (Yin et al., PODC 2019).
- **Primary paper ([arXiv:2609.09742v2](https://arxiv.org/abs/2609.09742))**: Unifies partial-TEE deployments under the sharp threshold $f < \max\{n/3, m/2\}$ and dual-quorum rules $Q_T = \max\{\lfloor m/2 \rfloor + 1, f+1\}$, $Q_M = n - f$. Our full-text inspection of v2 confirms the paper provides only informal proofs/sketches and **no machine-checked formalization** (no Lean, Coq, Isabelle, or TLA+ artifact).
- **Recent 3-month novelty check (Sep–Dec 2026)**: Web and arXiv searches confirm no published Lean 4 formalization of Raftel's dual-quorum theory exists as of December 2026.

## 3. Concrete Technical Contributions Beyond Paper Transcription
1. **Zero-Dependency Pure Lean 4.14.0 Mechanization**: First machine-checked proof of Lemma 5.1, Theorem 5.2, and the converse tightness partition for all $(n, m, f) \in \mathbb{N}^3$ using only Lean 4 core (no Mathlib), enabling sub-5-second reproducible auditing.
2. **Closed-Form Constructive Tightness Cut-Point**: For the impossibility direction ($n \le 3f \land m \le 2f$), we replace the paper's prose intuition with an explicit closed-form interval partition $b = \max(\max(m, 2), n - f)$, $a = \lfloor b/2 \rfloor$, $S_1 = [0, a)$, $S_2 = [a, b)$, $S_3 = [b, n)$ that Lean checks universally without case explosion.
3. **Formalized Enclave-Lock Necessity Discovery (`enclave_lock_necessity_witness`)**: Our adversarial model check and Lean witness at $(n, m, f) = (6, 5, 2)$ prove that in the TEE-dominated regime ($n \le 3f, m \ge 2f+1$), two valid Mixed-Quorums can intersect in **zero honest replicas**, leaving a **Byzantine TEE replica** as the sole safety guardian across views. This makes explicit a subtle requirement only implicit in the paper: `Checker+` must enforce not just same-view non-equivocation, but also enclave-resident cross-view lock persistence even under a Byzantine host.
4. **Formalized Sharpness of $f+1$ in $Q_T$ (`qt_sharpness_counterexample`)**: Proves at $(n, m, f) = (10, 4, 3)$ that omitting $f+1$ from $Q_T$ breaks TEE/Mixed intersection even with **zero** Byzantine faults.

## 4. Limitations & Honest Self-Audit
- The safety theorem (`raftel_safety`) verifies the abstract execution model (`Execution`), not the concrete Intel SGX / network implementation or Chained-Raftel pipelined fast-commit extension.
- Liveness after GST under a partially synchronous pacemaker is out of scope for the current Lean kernel proof.
