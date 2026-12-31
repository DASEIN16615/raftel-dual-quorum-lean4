# AI Research & Verification Disclosure

This artifact was developed through a human-coordinated, multi-agent formal verification workflow:

1. **Human Coordinator**: Chengyuan Liu (Capital Normal University, Beijing, China; `civilization.builder42@gmail.com`) — defined verification scope, enforced explicit trust-boundary disclosures (abstract execution interface vs. concrete SGX/network implementation), executed clean-room local builds, and manages release packaging.
2. **AI-Assisted Formalization & Testing**: AI agents aligned the primary specification (`arXiv:2609.09742v2`), authored the pure Lean 4 Core modules (`formalization/Raftel/*.lean`, 13 audited theorems under standard axioms only) and exhaustive finite-state negative controls (`experiments/verify.py`), and drafted the manuscript (`paper/source.tex`).
3. **Adversarial Verification**: All artifacts pass clean-room `lake build` (`-DwarningAsError=true`), `Audit.lean`, `uv run verify.py --no-write`, and `pdflatex` builds.
