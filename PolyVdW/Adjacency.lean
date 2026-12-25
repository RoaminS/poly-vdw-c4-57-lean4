module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Data

@[expose] public section
namespace Arxiv2611_14913

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rowsMask (xs : List ℕ) := xs.foldr (fun i a => a ||| (1 <<< i)) 0

theorem memMask {xs : List ℕ} {j : ℕ} (h : (rowsMask xs).testBit j) : j ∈ xs := by
  induction xs with
  | nil => simp [rowsMask] at h
  | cons i xs ih =>
    change (rowsMask xs ||| (1 <<< i)).testBit j = true at h
    simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ (ih h)
    · subst j; simp

def audit (n : ℕ) (g : ℕ → ℕ) (rel : ℕ → ℕ → Bool) (xs : List (List ℕ)) :=
  (List.range n).all fun i =>
    let row := xs.getD i []
    (g i == rowsMask row) && row.all (rel i)

def Edges (g : ℕ → ℕ) (rel : ℕ → ℕ → Bool) := ∀ i j, (g i).testBit j → rel i j = true

theorem ofAudit {n table : ℕ} (hn : 0 < n) {rel : ℕ → ℕ → Bool} (xs : List (List ℕ))
    (ok : audit n (packed n table) rel xs = true) : Edges (packed n table) rel := by
  intro i j h
  by_cases hi : i < n
  · have hh := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    obtain ⟨eq,hrow⟩ := Bool.and_eq_true_iff.mp hh
    rw [beq_iff_eq.mp eq] at h
    exact List.all_eq_true.mp hrow j (memMask h)
  · have he : Nat.ble i (n-1) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have : i ≤ n-1 := Nat.le_of_ble_eq_true e
      omega
    simp [packed, he] at h

def ux (near : Bool) (i : ℕ) : ℤ :=
  if near then ↑(i/29) else ↑(i/65*2+(i%65)/33)

def vy (near : Bool) (i : ℕ) : ℤ :=
  if near then ↑(2*(i%29)+i/29%2) else ↑(2*(i%65%33)+(i%65)/33)

def gridRel (near : Bool) (i j : ℕ) : Bool :=
  let x := ux near i
  let y := vy near i
  let X := ux near j
  let Y := vy near j
  let w : ℤ := if near then 13 else 10
  let h : ℤ := if near then 57 else 64
  decide (0 ≤ x ∧ x ≤ w ∧ 0 ≤ y ∧ y ≤ h ∧ 0 ≤ X ∧ X ≤ w ∧ 0 ≤ Y ∧ Y ≤ h ∧
    X ≠ x ∧ -8 ≤ X-x ∧ X-x ≤ 8 ∧ (Y-y = (X-x)^2 ∨ y-Y = (X-x)^2))

def lineRel (k : ℤ) (i j : ℕ) : Bool :=
  decide (i ≤ 114 ∧ j ≤ 114 ∧ i ≠ j) &&
    (List.range 49).any fun r =>
      let d := (r : ℤ)-24
      decide ((j : ℤ)-i = d^2+k*d ∨ (i : ℤ)-j = d^2+k*d)

end Arxiv2611_14913
