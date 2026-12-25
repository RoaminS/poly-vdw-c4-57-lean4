module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Adjacency

@[expose] public section
namespace Arxiv2611_14913

set_option maxHeartbeats 2000000

def Avoid (E F : ℤ) (w : ℤ → Fin 4) :=
  ∀ x y d : ℤ, 0 ≤ x → x ≤ 57*(E+F) → 0 ≤ y → y ≤ 57*(E+F) →
    x ≠ y → y-x = E*d^2+F*d → w x ≠ w y

theorem gridDiff {E F : ℤ} {w : ℤ → Fin 4} (ha : Avoid E F w)
    (he : 0 ≤ E) (_hf : 0 ≤ F) (hp : 0 < E+F)
    (hn : ∀ j : ℤ, 1 ≤ j → j ≤ 8 → F ≠ j*E)
    (x y d : ℤ) (hx : 0 ≤ x) (hX : x ≤ 57*(E+F))
    (hy : 0 ≤ y) (hY : y ≤ 57*(E+F)) (hd : d ≠ 0) (hl : -8 ≤ d) (hu : d ≤ 8)
    (eq : y-x = E*d^2+F*d ∨ x-y = E*(-d)^2+F*(-d)) : w x ≠ w y := by
  have aux (k : ℤ) (hk : k ≠ 0) (lk : -8 ≤ k) : E*k^2+F*k ≠ 0 := by
    rw [show E*k^2+F*k = k*(k*E+F) by ring]
    apply mul_ne_zero hk
    intro h
    by_cases hpos : 0 < k
    · nlinarith
    · apply hn (-k) (by omega) (by omega)
      linarith
  rcases eq with eq|eq
  · exact ha x y d hx hX hy hY (by intro h; apply aux d hd hl; omega) eq
  · exact Ne.symm (ha y x (-d) hy hY hx hX (by
      intro h; apply aux (-d) (by omega) (by omega); omega) eq)

theorem rect {E F : ℤ} {w : ℤ → Fin 4} (ha : Avoid E F w)
    (he : 0 ≤ E) (hf : 0 ≤ F) (hp : 0 < E+F)
    (hn : ∀ j : ℤ, 1 ≤ j → j ≤ 8 → F ≠ j*E)
    (b : Bool) (hs : b = false → E ≤ 2*F)
    (g : ℕ → ℕ) (edges : Edges g (gridRel b)) (π : Equiv.Perm (Fin 4))
    (i j : ℕ) (h : (g i).testBit j) :
    π (w (F*ux b i+E*vy b i)) ≠ π (w (F*ux b j+E*vy b j)) := by
  have rel := edges i j h
  simp only [gridRel, decide_eq_true_eq] at rel
  obtain ⟨xi,xI,yi,yI,xj,xJ,yj,yJ,ne,lo,hi,eq⟩ := rel
  have bd (x y : ℤ) (x0 : 0 ≤ x) (x1 : x ≤ if b then 13 else 10)
      (y0 : 0 ≤ y) (y1 : y ≤ if b then 57 else 64) :
      0 ≤ F*x+E*y ∧ F*x+E*y ≤ 57*(E+F) := by
    constructor
    · positivity
    · cases b <;> simp at x1 y1 hs <;> nlinarith [mul_le_mul_of_nonneg_left x1 hf,
        mul_le_mul_of_nonneg_left y1 he]
  obtain ⟨ai,bi⟩ := bd _ _ xi xI yi yI
  obtain ⟨aj,bj⟩ := bd _ _ xj xJ yj yJ
  apply π.injective.ne
  apply gridDiff ha he hf hp hn _ _ (ux b j-ux b i) ai bi aj bj (by omega) lo hi
  · rcases eq with eq|eq
    · left; linear_combination E * eq
    · right; linear_combination E * eq

theorem lineCase {E F : ℤ} {w : ℤ → Fin 4} (ha : Avoid E F w)
    (he : 0 < E) (k : ℤ) (hk : 1 ≤ k) (hf : F = k*E)
    (g : ℕ → ℕ) (edges : Edges g (lineRel k)) (cert : Closed g noneTest 0 0 0 0) :
    False := by
  apply cert
  refine ⟨fun i => w (E*i), ?_, by simp [Fits]⟩
  intro π
  refine ⟨?_, fun _ _ _ _ _ _ => rfl⟩
  intro i j h
  have rel := edges i j h
  simp only [lineRel,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at rel
  obtain ⟨⟨hi,hj,ne⟩,r,_,e⟩ := rel
  have bd (i : ℕ) (l : i ≤ 114) : E*i ≤ 57*(E+F) := by
    have hl : (i : ℤ) ≤ 114 := by omega
    nlinarith
  have en : E*(i:ℤ) ≠ E*j := by
    exact mul_right_injective₀ he.ne' |>.ne (by omega)
  apply π.injective.ne
  rcases e with e|e
  · apply ha _ _ ((r:ℤ)-24) (by positivity) (bd _ hi) (by positivity) (bd _ hj) en
    rw [hf]
    linear_combination E * e
  · apply Ne.symm
    apply ha _ _ ((r:ℤ)-24) (by positivity) (bd _ hj) (by positivity) (bd _ hi) en.symm
    rw [hf]
    linear_combination E * e

end Arxiv2611_14913
