# Third-Party Licenses & Attribution

## `google-deepmind/formal-conjectures` (Apache-2.0)

- **Upstream source:** `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2611.14913/PolynomialVanDerWaerden.lean` (Git object `996ee90cf9de9a888b016ad1418a9a16f3ce57f5`)
- **License:** Apache License 2.0 (Copyright 2025–2026 The Formal Conjectures Authors)
- **Usage in this repository:** The definitions `Forces`, `W`, and `IsLinearCoefficient` are reproduced verbatim in `Challenge.lean` and `PolyVdW/Model.lean`. The theorem `Arxiv2611_14913.optimal_coefficient_eq_57` instantiates the upstream open answer placeholder to `57` and is proved in `Solution.lean` / `PolyVdW`.

## Mathematical Attribution

- **Ishan Kumthekar, William Gasarch, William Regli, and Ian Whitehouse** ([arXiv:2611.14913](https://arxiv.org/abs/2611.14913), *Exact Values and Bounds for Four Color Quadratic Polynomial van der Waerden Numbers*): formulated the problem and proved the $64E + 10F$ projection bound (Theorem 4.3).
- **Charles O'Neill, Max Kirkby, and Astra** ([*The optimal constant for four-colour quadratic van der Waerden numbers*, 25 November 2026](https://charlesponeill.com/maths-releases/quadratic-differences/)): established the mathematical value $C_4 = 57$ (and the stronger asymmetric bound $W(ed^2 + fd; 4) \le 57|e| + 39|f| + 1$) via coarse-grid projection and periodic block propagation; this repository adapts that proof strategy into Lean 4 with independently recomputed certificates, claiming no mathematical priority for `57`.

## Mathlib4 (Apache-2.0)

- **Upstream source:** `https://github.com/leanprover-community/mathlib4` (pinned to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in `lake-manifest.json`)
- **License:** Apache License 2.0
