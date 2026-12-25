# Formal Proof of the Optimal Four-Color Quadratic Polynomial van der Waerden Coefficient ($C_4 = 57$) in Lean 4

Machine-checked **Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`)** formalization proving that the optimal linear coefficient for all four-colour quadratic polynomial van der Waerden numbers $W(e d^2 + f d; 4)$ is exactly **`57`**:

```lean
theorem optimal_coefficient_eq_57 :
    IsLeast {C : ℝ | IsLinearCoefficient C} 57
```

The three shared definitions `Forces`, `W`, and `IsLinearCoefficient` are reproduced verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2611.14913/PolynomialVanDerWaerden.lean) (Git object `996ee90cf9de9a888b016ad1418a9a16f3ce57f5`, marked `research open` in upstream as of `2026-12-25`), exported under the canonical unescaped Palomar namespace `Arxiv2611_14913`, instantiating upstream's open answer placeholder `optimal_coefficient.answer` to `57`.

## Mathematical Attribution, Scope & Literature Status

- **Original problem (`arXiv:2611.14913`):** Kumthekar, Gasarch, Regli, and Whitehouse ([arXiv:2611.14913](https://arxiv.org/abs/2611.14913), Theorem 4.3) established $C_4 \in [57, 64]$ via projection onto a height-65 rectangle ($64E + 10F$).
- **Prior mathematical resolution ($C_4 = 57$):** [O'Neill, Kirkby, and Astra (25 November 2026)](https://charlesponeill.com/maths-releases/quadratic-differences/) previously proved $C_4 = 57$ (together with a stronger asymmetric coefficient $39$ on $F$) using coarse-grid projection and periodic block propagation.
- **Scope & non-claims:** This repository **adapts** O'Neill–Kirkby–Astra's coarse-grid and periodic block-propagation framework into a self-contained Lean 4 formalization of the common coefficient $C_4 = 57$ using independently recomputed decision-tree certificates (`10` trees) and a two-regime split at $E = 2F$. **No mathematical priority** for the value $57$ is claimed, the stronger asymmetric coefficient $39$ on $F$ is **not** formalized here, and whether any independent Lean 4 formalization exists elsewhere is **unknown**.

## Proof Overview

1. **Lower bound ($57 \le C$, `PolyVdW/Lower.lean`):** For $(e, f) = (1, 0)$, an explicit 57-letter four-colouring on $\{0, \ldots, 56\}$ avoids all non-zero square differences $d^2$ ($1 \le d \le 7$), forcing $W(d^2; 4) \ge 58$ and hence $C \ge 57$.
2. **Sign symmetry & reduction (`PolyVdW/Finish.lean`):** Replacing $d$ by $-d$ or swapping endpoints reduces `IsLinearCoefficient 57` to avoiding non-zero differences $Ed^2 + Fd$ on $[0, 57(E + F)]$ for integers $E, F \ge 0$ with $E + F > 0$.
3. **Eight singular ratios (`PolyVdW/J1*`–`J8*`):** When $F = jE$ ($1 \le j \le 8$), the 1D subgrid $\{Ei\}$ ($0 \le i < 115$ for $j = 1$, $0 \le i < 110$ for $2 \le j \le 8$) lies inside $[0, 57(E + F)]$ and is refuted by eight kernel-checked decision trees `j1`–`j8`.
4. **Far regime ($E \le 2F$, `PolyVdW/FarEdges.lean`, `PolyVdW/FarTree.lean`, `PolyVdW/FarPart0`–`38.lean`):** Mapping $(u, v) \mapsto Fu + Ev$ embeds the 358 even-parity points of $[0, 10] \times [0, 64]$ inside $[0, 57(E + F)]$ ($10F + 64E \le 57(E + F)$); a single kernel-checked decision tree (`far`) refutes all proper four-colourings.
5. **Near regime ($E > 2F$, `PolyVdW/NearEdges.lean`, `PolyVdW/NearTree.lean`, `PolyVdW/NearPart0`–`25.lean`, `PolyVdW/Strip.lean`, `PolyVdW/Block.lean`):** The 406 even-parity points of $[0, 13] \times [0, 57]$ lie inside $[0, 57(E + F)]$; the kernel-checked decision tree `near` forces one of 180 explicit 15-point periodic blocks (up to colour permutation). Strong induction on the coarse strip (`PolyVdW/Strip.lean`) propagates the periodic colour pattern across the window $[z - 2E, z + 38E + 4F] \subset [0, 57(E + F)]$, and a minimal primitive solution of $(4E + 2F)a + 8Eb = 0$ yields two same-label, distinct-phase points (`PolyVdW/Block.lean`), deriving a contradiction for every $(E, F)$ with $E > 2F \ge 0$.

Full mathematical details appear in [`docs/PROOF_v1.md`](docs/PROOF_v1.md).

## Provenance: Human & Automated Contributions

- **Human contribution (Romain Kocupyr):** designed and configured the autonomous research and verification pipeline (`math-research-pipeline-rsi-sim-v4.4`), selected the upstream `formal-conjectures` target, supervised execution, audited the build and comparator logs, and initiated submission. Romain Kocupyr did **not** manually compute the decision trees or hand-write the Lean 4 proof code.
- **Automated agent — Google Gemini 4 Neon (xhigh, in Antigravity):** scanned `google-deepmind/formal-conjectures`, built the sealed workspace, baseline verifier, and specialist research prompt (including sign-symmetry reduction and parametric-graph / SAT framing), independently audited the certified Lean artifacts, and packaged the repository metadata.
- **Automated agent — OpenAI GPT-6.3 Astra (high, in Codex):** located O'Neill–Kirkby–Astra's 25 November 2026 preprint, designed the two-regime split at $E = 2F$, independently recomputed the 10 decision-tree certificates, wrote [`docs/PROOF_v1.md`](docs/PROOF_v1.md), authored all 107 non-Challenge Lean 4 proof modules and `deliverable/verify_v1.py`, executed the remote Lean 4.36.0 build/audit via `lean-colab-mcp`, and ran two read-only automated review sessions ([`docs/REVIEW_v1.md`](docs/REVIEW_v1.md)).
- **Attribution uncertainty:** The boundary between O'Neill–Kirkby–Astra's prior mathematical framework, prompt-seeded heuristics, and autonomous model engineering cannot be sharply partitioned, and whether any independent Lean 4 formalization exists elsewhere is unknown.

## Proof Architecture (`108` P1 Module Files · `27,196` Lines)

- **`Challenge.lean`:** Verbatim upstream definitions (`Forces`, `W`, `IsLinearCoefficient`) and the single intentional `sorry` placeholder for `Arxiv2611_14913.optimal_coefficient_eq_57` (Palomar comparator audit surface).
- **`PolyVdW/Model.lean` & `PolyVdW/NonVacuity.lean`:** Verbatim definitions and a sanity check (`four_linear`).
- **`PolyVdW/Geometry.lean`, `Adjacency.lean`, `Data.lean`, `Engine.lean`, `Check.lean`, `Sound.lean`:** Bitmask colouring engine, `ofAudit` adjacency certification, `splitNode` / `checkRun` soundness for 14-bit base-`16,384` tree streams (verified strictly by kernel conversion `rfl`).
- **`PolyVdW/Lower.lean`:** 57-letter witness word proving $57 \le C$.
- **`PolyVdW/Strip.lean` & `PolyVdW/Block.lean`:** Universal periodic block propagation and contradiction for all $E > 2F \ge 0$.
- **`PolyVdW/{J1..J8,Far,Near}{Edges,Tree,Part*}.lean` (`93` files):** Certified adjacency tables and split decision-tree streams (`39` `FarPart`, `26` `NearPart`, `8` `J*Part` modules; max single file `PolyVdW/FarTree.lean` at `9,391` lines).
- **`PolyVdW/Finish.lean`, `PolyVdW.lean`, `Solution.lean`:** Assembles `upper` and `lb` into `Arxiv2611_14913.optimal_coefficient_eq_57`.

## Verification & Audit Summary

- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5` (`lake-manifest.json`).
- **Cold Full Build & Audit ([`audit/lean_audit_result.json`](audit/lean_audit_result.json)):** `lake_build_rc = 0`, `audit_check_rc = 0`, `comparator_rc = 0` (`18,467` Lake jobs, cold compile `< 499 s`, total remote `1,842.42 s`, `warm_cache_hit = false`), `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` custom axioms, `0` proof warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`.
- **Trusted Computing Base & Reserves:** See [`TRUST.md`](TRUST.md) (including the Colab `bwrap` reserve pending Bubblewrap-isolated Palomar Registry CI replay, and disclosure of the internal read-only AI review in [`docs/REVIEW_v1.md`](docs/REVIEW_v1.md)).

### 1. Formal Lean 4 Verification
```bash
lake build Challenge Solution
# Requires the Palomar comparator CLI:
lake comparator --config comparator.json
```

### 2. Supplementary Outside-Lean Certificate Verifier (Python 3 stdlib only)
```bash
python3 -I -B deliverable/verify_v1.py
```
Independently replays the 57-letter lower-bound word, all 10 binary decision trees (`j1.bin`–`j8.bin`, `far.bin`, `near.bin`, 3,074,290 nodes total including 2,371 block leaves), 4,096 strip-window arithmetic cases, and 8 guarded mutations. Formal proof verification of `optimal_coefficient_eq_57` is performed exclusively by **Lean 4 and Comparator** (Section 1 above).

## License & Attribution

Licensed under **Apache-2.0** (`LICENSE`). Upstream attribution for `google-deepmind/formal-conjectures`, Kumthekar et al., O'Neill–Kirkby–Astra, and Mathlib4 is recorded in [`THIRD_PARTY_LICENSES.md`](THIRD_PARTY_LICENSES.md). Contact details are available via GitHub Issues on this repository.
