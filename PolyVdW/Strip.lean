module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Geometry

@[expose] public section
namespace Arxiv2611_14913

set_option maxHeartbeats 3000000

def posn (E F z x y : ℤ) := z+2*F*x+4*E*y

theorem primitive (K M : ℤ) (hm : 0 < M) :
    ∃ a b : ℤ, 0 < a ∧ K*a + M*b = 0 ∧ (a%2 ≠ 0 ∨ b%2 ≠ 0) := by
  classical
  let P (n : ℕ) := 0 < n ∧ ∃ b : ℤ, K*n + M*b = 0
  have hex : ∃ n, P n := ⟨M.toNat,by omega,-K,by rw [Int.toNat_of_nonneg hm.le]; ring⟩
  obtain ⟨ha,b,hb⟩ := Nat.find_spec hex
  refine ⟨↑(Nat.find hex),b,by omega,hb,?_⟩
  by_contra! h
  have aa : (Nat.find hex : ℤ) = 2*↑(Nat.find hex / 2) := by omega
  have bb : b = 2*(b/2) := by omega
  apply Nat.find_min hex (m := Nat.find hex / 2) (by omega)
  refine ⟨by omega,b/2,?_⟩
  rw [aa,bb] at hb
  linarith

theorem missing (x y : ℤ) (π : Fin 4 → Fin 4) (hi : Function.Injective π)
    (r : Fin 4)
    (a : r ≠ π (phase (x-1) (y-1)))
    (b : r ≠ π (phase (x-3) (y-9)))
    (c : r ≠ π (phase (x-2) (y-4))) : r = π (phase x y) := by
  obtain ⟨t,rfl⟩ := (Finite.injective_iff_surjective.mp hi) r
  apply congrArg π
  replace a := mt (congrArg π) a
  replace b := mt (congrArg π) b
  replace c := mt (congrArg π) c
  simp only [phase,Fin.ext_iff] at a b c ⊢
  omega

theorem propagate {E F z : ℤ} {w : ℤ → Fin 4} (ha : Avoid E F w)
    (hf : 0 ≤ F) (he : 2*F < E) (lz : 2*E ≤ z) (hz : z+38*E+4*F ≤ 57*(E+F))
    (p : ℤ) (π : Fin 4 → Fin 4) (hi : Function.Injective π)
    (start : ∀ x y : ℤ, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 9 → (x+y)%2 = p →
      w (posn E F z x y) = π (phase x y))
    (x y : ℤ) (hx : 0 ≤ x) (hp : (x+y)%2 = p)
    (lo : z-2*E ≤ posn E F z x y) (up : posn E F z x y ≤ z+38*E+4*F) :
    w (posn E F z x y) = π (phase x y) := by
  generalize hn : x.toNat = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases small : x ≤ 2
    · apply start x y hx small _ _ hp
      · unfold posn at lo
        by_contra! hy
        have : y ≤ -1 := by omega
        nlinarith
      · unfold posn at up
        by_contra! hy
        have : 10 ≤ y := by omega
        nlinarith
    have left (a b k : ℤ) (xa : 0 ≤ a) (ax : a < x) (pa : (a+b)%2 = p)
        (eh : posn E F z x y - posn E F z a b = E*k^2+F*k)
        (lt : posn E F z a b < posn E F z x y)
        (al : z-2*E ≤ posn E F z a b) :
        w (posn E F z x y) ≠ π (phase a b) := by
      rw [← ih a.toNat (by omega) a b xa pa al (by omega) rfl]
      exact (ha _ _ k (by omega) (by omega) (by omega) (by omega) lt.ne eh).symm
    have right (a b k : ℤ) (xa : 0 ≤ a) (ax : a < x) (pa : (a+b)%2 = p)
        (eh : posn E F z a b - posn E F z x y = E*k^2+F*k)
        (lt : posn E F z x y < posn E F z a b)
        (ah : posn E F z a b ≤ z+38*E+4*F) :
        w (posn E F z x y) ≠ π (phase a b) := by
      rw [← ih a.toNat (by omega) a b xa pa (by omega) ah rfl]
      exact ha _ _ k (by omega) (by omega) (by omega) (by omega) lt.ne eh
    apply missing x y π hi
    · by_cases h : z-2*E ≤ posn E F z (x-1) (y-1)
      · exact left _ _ 2 (by omega) (by omega) (by omega) (by unfold posn; ring)
          (by unfold posn; linarith) h
      · have e : phase (x-1) (y-1) = phase (x-3) (y+9) := by
          simp only [phase,Fin.ext_iff]; omega
        rw [e]
        exact right _ _ (-6) (by omega) (by omega) (by omega) (by unfold posn; ring)
          (by unfold posn; linarith) (by unfold posn at h ⊢; linarith)
    · by_cases h : z-2*E ≤ posn E F z (x-3) (y-9)
      · exact left _ _ 6 (by omega) (by omega) (by omega) (by unfold posn; ring)
          (by unfold posn; linarith) h
      · have e : phase (x-3) (y-9) = phase (x-1) (y+1) := by
          simp only [phase,Fin.ext_iff]; omega
        rw [e]
        exact right _ _ (-2) (by omega) (by omega) (by omega) (by unfold posn; ring)
          (by unfold posn; linarith) (by unfold posn at h ⊢; linarith)
    · by_cases h : z-2*E ≤ posn E F z (x-2) (y-4)
      · exact left _ _ 4 (by omega) (by omega) (by omega) (by unfold posn; ring)
          (by unfold posn; linarith) h
      · have e : phase (x-2) (y-4) = phase (x-2) (y+4) := by
          simp only [phase,Fin.ext_iff]; omega
        rw [e]
        exact right _ _ (-4) (by omega) (by omega) (by omega) (by unfold posn; ring)
          (by unfold posn; linarith) (by unfold posn at h ⊢; linarith)
end Arxiv2611_14913
