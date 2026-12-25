module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW

@[expose] public section
namespace Arxiv2611_14913

/-- The optimal four-colour coefficient. The strip argument follows
O'Neill, Kirkby and Astra, with full-block decision certificates. -/
theorem optimal_coefficient_eq_57 :
    IsLeast {C : ℝ | IsLinearCoefficient C} 57 :=
  ⟨upper nearTree0 farTree0, fun _ h => lb h⟩

end Arxiv2611_14913
