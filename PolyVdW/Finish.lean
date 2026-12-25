module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Block
public import PolyVdW.NearEdges
public import PolyVdW.FarEdges
public import PolyVdW.J1Edges
public import PolyVdW.J1Tree
public import PolyVdW.J2Edges
public import PolyVdW.J2Tree
public import PolyVdW.J3Edges
public import PolyVdW.J3Tree
public import PolyVdW.J4Edges
public import PolyVdW.J4Tree
public import PolyVdW.J5Edges
public import PolyVdW.J5Tree
public import PolyVdW.J6Edges
public import PolyVdW.J6Tree
public import PolyVdW.J7Edges
public import PolyVdW.J7Tree
public import PolyVdW.J8Edges
public import PolyVdW.J8Tree

@[expose] public section
namespace Arxiv2611_14913

set_option maxHeartbeats 3000000

theorem impossible (nearC : Closed nearG trap 0 0 0 0) (farC : Closed farG noneTest 0 0 0 0)
    {E F : ℤ} {w : ℤ → Fin 4} (ha : Avoid E F w)
    (he : 0 ≤ E) (hf : 0 ≤ F) (hp : 0 < E+F) : False := by
  by_cases hn : ∀ j : ℤ, 1 ≤ j → j ≤ 8 → F ≠ j*E
  · by_cases sm : E ≤ 2*F
    · apply farC
      refine ⟨fun i => w (F*ux false i+E*vy false i), ?_, by simp [Fits]⟩
      intro σ
      exact ⟨rect ha he hf hp hn false (fun _ => sm) _ farEdges σ, fun _ _ _ _ _ _ => rfl⟩
    · apply nearC
      refine ⟨fun i => w (F*ux true i+E*vy true i), ?_, by simp [Fits]⟩
      intro σ
      exact ⟨rect ha he hf hp hn true (by simp) _ nearEdges σ, nearTrap ha hf (by omega) σ⟩
  · push Not at hn
    obtain ⟨k,hk,h8,eq⟩ := hn
    have ep : 0 < E := by
      by_contra! h
      have ez : E = 0 := by omega
      simp [ez] at eq
      omega
    interval_cases k
    · exact lineCase ha ep 1 (by decide) eq _ j1Edges j1Tree0
    · exact lineCase ha ep 2 (by decide) eq _ j2Edges j2Tree0
    · exact lineCase ha ep 3 (by decide) eq _ j3Edges j3Tree0
    · exact lineCase ha ep 4 (by decide) eq _ j4Edges j4Tree0
    · exact lineCase ha ep 5 (by decide) eq _ j5Edges j5Tree0
    · exact lineCase ha ep 6 (by decide) eq _ j6Edges j6Tree0
    · exact lineCase ha ep 7 (by decide) eq _ j7Edges j7Tree0
    · exact lineCase ha ep 8 (by decide) eq _ j8Edges j8Tree0

theorem upper (nearC : Closed nearG trap 0 0 0 0) (farC : Closed farG noneTest 0 0 0 0) :
    IsLinearCoefficient 57 := by
  intro e f nz
  let L : ℤ := 57*(|e|+|f|)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L.toNat+1, ?_, ?_⟩
  · intro c
    let w : ℤ → Fin 4 := fun z => if h : z.toNat < L.toNat+1 then c ⟨z.toNat,h⟩ else 0
    by_contra neg
    have aux (x y d : ℤ) (lx : 0 ≤ x) (hx : x ≤ L) (ly : 0 ≤ y) (hy : y ≤ L)
        (ne : x ≠ y) (eq : y-x = e*d^2+f*d) : w x ≠ w y := by
      intro same
      have bx : x.toNat < L.toNat+1 := by omega
      have by' : y.toNat < L.toNat+1 := by omega
      apply neg
      refine ⟨⟨x.toNat,bx⟩,⟨y.toNat,by'⟩,?_,?_,d,?_⟩
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · simpa only [w, bx, by', dite_true] using same
      · dsimp; omega
    have pos : 0 < |e|+|f| := by
      rcases nz with h|h
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg f)
      · exact add_pos_of_nonneg_of_pos (abs_nonneg e) (abs_pos.mpr h)
    apply impossible nearC farC (w := w) _ (abs_nonneg e) (abs_nonneg f) pos
    intro x y d lx hx ly hy ne eq
    rcases le_total 0 e with e0|e0 <;> rcases le_total 0 f with f0|f0
    · rw [abs_of_nonneg e0,abs_of_nonneg f0] at eq
      exact aux x y d lx hx ly hy ne eq
    · rw [abs_of_nonneg e0,abs_of_nonpos f0] at eq
      exact aux x y (-d) lx hx ly hy ne (by linear_combination eq)
    · rw [abs_of_nonpos e0,abs_of_nonneg f0] at eq
      exact (aux y x (-d) ly hy lx hx ne.symm (by linear_combination -eq)).symm
    · rw [abs_of_nonpos e0,abs_of_nonpos f0] at eq
      exact (aux y x d ly hy lx hx ne.symm (by linear_combination -eq)).symm
  · have eq : (↑L.toNat : ℝ) = (L : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hl
    rw [Nat.cast_add,eq]
    simp [L]

end Arxiv2611_14913
