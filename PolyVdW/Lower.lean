module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Model

@[expose] public section
namespace Arxiv2611_14913

set_option maxHeartbeats 2000000

def witness (i : ℕ) : Fin 4 := [3,0,2,1,0,3,0,2,3,0,1,0,2,3,0,1,0,1,3,2,1,0,1,3,2,1,2,1,0,2,1,2,1,0,2,3,2,3,0,2,3,2,3,0,1,3,2,3,0,1,3,0,3,2,1,3,0].getD i 0

theorem witness_ok : ∀ i : Fin 57, ∀ d : Fin 8, 0 < d.val → i.val + d.val^2 < 57 →
    witness i.val ≠ witness (i.val + d.val^2) := by decide

theorem lb {C : ℝ} (h : IsLinearCoefficient C) : 57 ≤ C := by
  obtain ⟨N,hn,hN⟩ := h 1 0 (by decide)
  have size : 58 ≤ N := by
    by_contra! hsmall
    obtain ⟨u,v,ne,e,d,ed⟩ := hn (fun i => witness i.val)
    simp only [one_mul,zero_mul,add_zero] at ed
    have du : (u : ℕ) ≠ (v : ℕ) := fun eq => ne (Fin.ext eq)
    have nz : d ≠ 0 := by intro hd; subst d; norm_num at ed; omega
    have d1 : -7 ≤ d := by nlinarith [show (v:ℤ) < 57 by omega,show 0 ≤ (u:ℤ) by omega]
    have d2 : d ≤ 7 := by nlinarith [show (v:ℤ) < 57 by omega,show 0 ≤ (u:ℤ) by omega]
    have eq : v.val = u.val + d.natAbs^2 := by
      have hh : (v:ℤ) = (u:ℤ)+ (↑d.natAbs : ℤ)^2 := by
        rw [Int.natCast_natAbs,sq_abs]
        omega
      exact_mod_cast hh
    change witness u.val = witness v.val at e
    rw [eq] at e
    exact witness_ok ⟨u.val,by omega⟩ ⟨d.natAbs,by omega⟩ (by simp; omega)
      (by dsimp; omega) e
  norm_num at hN
  have hh : (58:ℝ) ≤ N := by exact_mod_cast size
  linarith

end Arxiv2611_14913
