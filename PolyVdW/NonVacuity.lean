module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Model

@[expose] public section
namespace Arxiv2611_14913

theorem four_linear : Forces (fun d => 0 * d ^ 2 + 1 * d) 4 5 := by
  intro c
  obtain ⟨u,v,hne,he⟩ : ∃ u v, u ≠ v ∧ c u = c v := by
    by_contra! h
    have hi : Function.Injective c := fun x y e => Classical.byContradiction fun hn => h x y hn e
    have := Fintype.card_le_of_injective c hi
    simp at this
  exact ⟨u,v,hne,he,(v : ℤ) - u, by simp⟩

end Arxiv2611_14913
