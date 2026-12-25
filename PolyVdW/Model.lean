module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace Arxiv2611_14913

/-- Verbatim from `FormalConjectures/Arxiv/2611.14913/PolynomialVanDerWaerden.lean`. -/
def Forces (P : ℤ → ℤ) (r N : ℕ) : Prop :=
  ∀ c : Fin N → Fin r, ∃ u v : Fin N, u ≠ v ∧ c u = c v ∧ ∃ d : ℤ, (v : ℤ) - u = P d

/-- Verbatim from `FormalConjectures/Arxiv/2611.14913/PolynomialVanDerWaerden.lean`. -/
noncomputable def W (P : ℤ → ℤ) (r : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : Forces P r N), (N : ℕ∞)

/-- Verbatim from `FormalConjectures/Arxiv/2611.14913/PolynomialVanDerWaerden.lean`. -/
def IsLinearCoefficient (C : ℝ) : Prop :=
  ∀ e f : ℤ, e ≠ 0 ∨ f ≠ 0 →
    ∃ N : ℕ, Forces (fun d => e * d ^ 2 + f * d) 4 N ∧ (N : ℝ) ≤ C * (|(e : ℝ)| + |(f : ℝ)|) + 1

end Arxiv2611_14913
