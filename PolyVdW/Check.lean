module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Sound

@[expose] public section
namespace Arxiv2611_14913

def packed (n table i : ℕ) : ℕ :=
  bif Nat.ble i (n-1) then Nat.land (Nat.shiftRight table (Nat.mul i 512))
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0

def noneTest : Test := fun _ _ _ _ _ => false

def phase (x y : ℤ) : Fin 4 :=
  ⟨(2*(x%2)+(y-x)/2%2).toNat, by omega⟩

def pi4 (r : ℕ) (i : Fin 4) : Fin 4 := ⟨(r / (4 ^ i.val)) % 4, by omega⟩

def marks (a b c d : ℕ) (i : ℕ) (j : Fin 4) : Bool :=
  if j = 0 then a.testBit i else if j = 1 then b.testBit i else
    if j = 2 then c.testBit i else d.testBit i

def box (u v p : ℕ) (π : Fin 4 → Fin 4) (a b c d : ℕ) : Bool :=
  (List.range 3).all fun x => (List.range 10).all fun y =>
    (x+y)%2 != p || marks a b c d ((u+2*x)*29+(v+4*y)/2) (π (phase x y))

def trap : Test := fun t a b c d =>
  let k := t / 24
  let u := k / 18
  let v := 2+2*(k/2%9)+u%2
  let π := pi4 ([228,180,216,120,156,108,225,177,201,57,141,45,210,114,198,54,78,30,147,99,135,39,75,27].getD (t%24) 0)
  decide (u ≤ 9) && decide (∀ i j, π i = π j → i = j) && box u v (k%2) π a b c d

theorem byRun {g : ℕ → ℕ} {tr : Test} {a b c d : ℕ} (k t : ℕ)
    (e : run g tr k a b c d t = 1) : Closed g tr a b c d :=
  checkRun k t (by rw [e]; decide)

theorem blocked {x : ℕ} (h : (x == 0) = false) : x ≠ 0 := by simpa using h

end Arxiv2611_14913
