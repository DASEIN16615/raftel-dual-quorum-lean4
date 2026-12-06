# Mechanized Verification of Raftel Partial-TEE BFT Dual-Quorum Consensus

Pure **Lean 4 (`v4.14.0`)** formalization (zero Mathlib dependencies) and independent **Python** adversarial verification of the heterogeneous-trust BFT protocol **Raftel** ([`arXiv:2609.09742v2`](https://arxiv.org/abs/2609.09742), EuroSys 2027).

> **Status**: Preprint & mechanized protocol verification artifact (**Pending independent human peer review**). Clean-room `lake build` (`-DwarningAsError=true`), `Audit.lean` (**13/13** standard-axiom theorems), `verify.py`, `pdflatex` (4 pages, 0 Overfull hbox), and `SHA256SUMS` all pass locally.

## Repository Structure

- `formalization/` — Lean `v4.14.0` modules (`Raftel/Quorum.lean`, `Raftel/Tightness.lean`, `Raftel/Safety.lean`, `Raftel.lean`, `Audit.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`).
- `experiments/` — Standalone PEP 723 verifier (`verify.py`, checking 3,755 valid tuples and 6,658 tightness partitions for $n \le 30$, 1,189,732 Byzantine/quorum configurations, and 4 adversarial negative controls).
- `verification/` — Trust-boundary audit (`FORMAL_VERIFICATION.md`), Track E originality review (`ORIGINALITY_REVIEW.md`), verified JSON summary (`verify_report.json`), and kernel log (`lean_audit.log`).
- `paper/` — LaTeX manuscript (`source.tex`) and compiled PDF (`manuscript.pdf`).
- `.github/workflows/verify.yml` — Clean-room Ubuntu CI verifying `SHA256SUMS`, forbidden-token scan, Lean build, exact 13-theorem standard-axiom allowlist, and Python verifier.

## Quick Reproduction

```bash
# 1. Verify file checksums
sha256sum -c SHA256SUMS

# 2. Run Python verification & 4 negative controls
cd experiments
uv run verify.py --no-write

# 3. Compile Lean 4 library & run axiom audit (v4.14.0, zero Mathlib)
cd ../formalization
lake build
lake env lean -DwarningAsError=true Audit.lean
```

## AI Research & Accountability Disclosure

See `AI_RESEARCH_DISCLOSURE.md` and `CITATION.cff`. No AI system is listed as an author; Chengyuan Liu coordinated verification boundaries and release packaging.
