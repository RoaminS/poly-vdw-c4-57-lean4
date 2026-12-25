# Trusted Computing Base, Provenance & Verification Notes

## Audited Statement

- **Target declaration:** `Arxiv2611_14913.optimal_coefficient_eq_57`
  (`IsLeast {C : ℝ | IsLinearCoefficient C} 57`), exported under the canonical unescaped Palomar
  namespace `Arxiv2611_14913`.
- **Shared definitions:** `Forces`, `W`, and `IsLinearCoefficient` match upstream
  `google-deepmind/formal-conjectures`
  (`FormalConjectures/Arxiv/2611.14913/PolynomialVanDerWaerden.lean`, Git object
  `996ee90cf9de9a888b016ad1418a9a16f3ce57f5`, Apache-2.0) verbatim. Upstream's open placeholder
  `optimal_coefficient.answer := sorry` is instantiated to the concrete numeral `57`.
- **Lean toolchain:** `leanprover/lean4:v4.36.0`, Mathlib pinned to commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in `lake-manifest.json`.
- **Trusted axioms:** Only Lean 4's three standard axioms `[propext, Classical.choice, Quot.sound]`
  (recorded in [`audit/lean_audit_result.json`](audit/lean_audit_result.json) and
  [`audit/cold_build_and_comparator.log`](audit/cold_build_and_comparator.log)).
- **Forbidden constructs:** Zero `sorry` outside `Challenge.lean` (which intentionally contains the
  single Palomar challenge stub), zero `admit`, zero `native_decide`, zero custom `axiom`
  declarations, zero proof warnings across all 107 non-Challenge Lean modules.

## Mathematical Attribution & Non-Priority Disclosure

- **Original problem & height-65 projection:** Ishan Kumthekar, William Gasarch, William Regli,
  and Ian Whitehouse ([arXiv:2611.14913](https://arxiv.org/abs/2611.14913), *Exact Values and
  Bounds for Four Color Quadratic Polynomial van der Waerden Numbers*, Theorem 4.3).
- **Prior mathematical resolution ($C_4 = 57$):** Charles O'Neill, Max Kirkby, and Astra
  ([*The optimal constant for four-colour quadratic van der Waerden numbers*, 25 November 2026](https://charlesponeill.com/maths-releases/quadratic-differences/))
  previously established both the exact common coefficient $C_4 = 57$ and the stronger asymmetric
  bound $W(ed^2 + fd; 4) \le 57|e| + 39|f| + 1$ via coarse-grid projection and periodic block
  propagation.
- **Role of this repository:** This repository adapts O'Neill–Kirkby–Astra's coarse-grid and
  periodic block-propagation strategy into a self-contained Lean 4 (`v4.36.0`) formalization of the
  common coefficient $C_4 = 57$ (`optimal_coefficient_eq_57`) using independently recomputed
  decision-tree certificates (`10` trees encoded as base-`16,384` natural-number streams checked by
  kernel conversion via `rfl`) and a two-regime split at $E = 2F$. **No mathematical priority** for
  the value `57` is claimed, and the stronger asymmetric `39` coefficient on `F` is **not**
  formalized here.

## Provenance: Human & Automated Roles

- **Romain Kocupyr (human):** designed and configured the autonomous research and verification
  pipeline (`math-research-pipeline-rsi-sim-v4.4`), selected the upstream `formal-conjectures`
  target, supervised execution, audited the resulting build logs, and initiated submission; did not
  manually construct the decision trees, proof arguments, or Lean 4 code.
- **Google Gemini 4 Neon (xhigh, in Antigravity):** scanned `google-deepmind/formal-conjectures`,
  scaffolded the sealed workspace, baseline Python verifier, and specialist research prompt (including
  sign-symmetry reduction and parametric-graph / SAT framing), independently audited the certified
  Lean artifacts, and packaged the repository metadata.
- **OpenAI GPT-6.3 Astra (high, in Codex):** located O'Neill–Kirkby–Astra's 25 November 2026
  preprint, designed the two-regime split at $E = 2F$, computed the 10 decision-tree certificates
  independently, wrote [`docs/PROOF_v1.md`](docs/PROOF_v1.md), authored all 107 non-Challenge
  Lean 4 proof modules (`PolyVdW/*.lean`, `PolyVdW.lean`, `Solution.lean`) and the standalone Python
  verifier (`deliverable/verify_v1.py`), executed remote Lean compilation/audit via
  `lean-colab-mcp`, and ran two read-only automated review sessions
  ([`docs/REVIEW_v1.md`](docs/REVIEW_v1.md)).
- **Attribution uncertainty:** The boundary between O'Neill–Kirkby–Astra's mathematical framework,
  prompt-seeded heuristics, and autonomous model engineering cannot be sharply partitioned, and
  whether any independent Lean 4 formalization of $C_4 = 57$ exists elsewhere is unknown.

## Kernel Verification vs. Supplementary Verifier

- All 10 adjacency tables (`ofAudit`) and all 10 decision-tree refutations (`splitNode` / `checkRun`
  over 14-bit streams) are verified inside Lean 4's kernel by definitional conversion (`rfl`), with
  no external solver, SAT oracle, or `native_decide` in the trusted computing base.
- The standalone Python verifier `deliverable/verify_v1.py` replays the 57-letter lower-bound word,
  all 10 binary trees (`j1.bin`–`j8.bin`, `far.bin`, `near.bin`), 4,096 strip-window arithmetic
  checks, and 8 guarded mutations; it is purely supplementary and supplies no axioms to Lean.

## Colab Sandbox Reserve & Review Disclosure

- **Bubblewrap (`bwrap`) reserve:** In the Google Colab build VM used prior to submission
  ([`audit/cold_build_and_comparator.log`](audit/cold_build_and_comparator.log)), `bwrap` was
  unavailable, so `lake comparator` was run with `--inadvisably-no-sandbox`, where Lean's default
  kernel reported `Lean default kernel accepts the solution / Your solution is okay!`. Full
  Bubblewrap-isolated comparator verification is performed independently by Palomar Registry CI upon
  submission.
- **Review disclosure:** [`docs/REVIEW_v1.md`](docs/REVIEW_v1.md) records an internal read-only
  review conducted by two automated AI reviewer sessions directed by Romain Kocupyr; no external
  human peer review has taken place prior to submission.
