# Supplementary Certificate Verifier (Four-Colour Quadratic Polynomial van der Waerden, C_4 = 57)

Run from the repository root with Python 3.10 or newer (standard library only):

```sh
python3 -I -B deliverable/verify_v1.py
```

The `deliverable/` directory is self-contained and can also be copied standalone to another parent directory. Python's `-O` flag is rejected because runtime assertions form part of the checks.

The ten `.bin` files (`j1.bin`–`j8.bin`, `far.bin`, `near.bin`) are raw binary decision trees (little-endian unsigned 16-bit prefix traversals), not executables. The script reconstructs each constraint graph and replays every branch under unused-colour symmetry breaking. For `near.bin`, leaves terminate either on a colour conflict or on one of the 180 certified 15-point periodic blocks; the infinite propagation argument excluding every such block for all $(E, F)$ with $E > 2F \ge 0$ is documented in [`docs/PROOF_v1.md`](../docs/PROOF_v1.md) and formalized in `PolyVdW/Strip.lean` and `PolyVdW/Block.lean`.

This standalone Python verifier checks the 57-letter lower-bound word, all 10 binary trees, 4,096 strip-window arithmetic cases, and 8 guarded mutations. It is strictly supplementary and contributes no axioms to Lean; formal verification of `Arxiv2611_14913.optimal_coefficient_eq_57` is performed exclusively by Lean 4 and `lake comparator`.

**Attribution:** The coarse-grid projection and periodic block-propagation framework is adapted from [O'Neill, Kirkby, and Astra (25 November 2026)](https://charlesponeill.com/maths-releases/quadratic-differences/); the question and height-65 projection come from [Kumthekar, Gasarch, Regli, and Whitehouse (arXiv:2611.14913)](https://arxiv.org/abs/2611.14913). The ten decision trees in this repository were recomputed independently for this Lean 4 formalization.
