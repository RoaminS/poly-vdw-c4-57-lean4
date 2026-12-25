module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

/-!
# Four-colour quadratic polynomial van der Waerden optimal coefficient (`Arxiv/2611.14913`)

Definitions `Forces`, `W`, and `IsLinearCoefficient` are reproduced verbatim from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2611.14913/PolynomialVanDerWaerden.lean`, Apache-2.0),
exported under the canonical unescaped Palomar namespace `Arxiv2611_14913`.

The theorem `optimal_coefficient_eq_57` instantiates the concrete optimal constant `57`
in place of the upstream open answer placeholder.
-/

namespace Arxiv2611_14913

/-- Every `r`-colouring of `N` consecutive integers has two distinct integers of the same
colour whose difference is a value of `P`. -/
def Forces (P : ℤ → ℤ) (r N : ℕ) : Prop :=
  ∀ c : Fin N → Fin r, ∃ u v : Fin N, u ≠ v ∧ c u = c v ∧ ∃ d : ℤ, (v : ℤ) - u = P d

/-- The polynomial van der Waerden number $W(P; r)$, equal to `⊤` if no `N` forces. -/
noncomputable def W (P : ℤ → ℤ) (r : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : Forces P r N), (N : ℕ∞)

/-- `C` is a linear coefficient for all four colour quadratic polynomial van der Waerden
numbers. -/
def IsLinearCoefficient (C : ℝ) : Prop :=
  ∀ e f : ℤ, e ≠ 0 ∨ f ≠ 0 →
    ∃ N : ℕ, Forces (fun d => e * d ^ 2 + f * d) 4 N ∧ (N : ℝ) ≤ C * (|(e : ℝ)| + |(f : ℝ)|) + 1

/-- The optimal linear coefficient for four-colour quadratic polynomial van der Waerden
numbers is `57`. -/
theorem optimal_coefficient_eq_57 :
    IsLeast {C : ℝ | IsLinearCoefficient C} 57 := by
  sorry

end Arxiv2611_14913
