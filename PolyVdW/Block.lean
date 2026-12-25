module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Strip

@[expose] public section
namespace Arxiv2611_14913

set_option maxHeartbeats 3000000

theorem noBlock {E F z : ℤ} {w : ℤ → Fin 4} (ha : Avoid E F w)
    (hf : 0 ≤ F) (he : 2*F < E) (lz : 2*E ≤ z) (hz : z+38*E+4*F ≤ 57*(E+F))
    (p : ℤ) (hp : 0 ≤ p) (hP : p ≤ 1) (π : Fin 4 → Fin 4) (hi : Function.Injective π)
    (start : ∀ x y : ℤ, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 9 → (x+y)%2 = p →
      w (posn E F z x y) = π (phase x y)) : False := by
  obtain ⟨a,b,ha',eq,ne⟩ := primitive (4*E+2*F) (8*E) (by omega)
  have heq : posn E F z a (p+a+2*b) = posn E F z 0 p := by
    unfold posn
    linear_combination eq
  have bd : z-2*E ≤ posn E F z 0 p ∧ posn E F z 0 p ≤ z+38*E+4*F := by
    unfold posn
    constructor <;> nlinarith
  have h := propagate ha hf he lz hz p π hi start a (p+a+2*b) ha'.le (by omega)
    (heq.symm ▸ bd.1) (heq.symm ▸ bd.2)
  rw [heq,start 0 p le_rfl (by decide) hp (by omega) (by omega)] at h
  have e := congrArg Fin.val (hi h)
  simp only [phase] at e
  omega

theorem mark_ok {a b c d : ℕ} {w : Paint} (fit : Fits w a b c d) (i : ℕ) (j : Fin 4)
    (h : marks a b c d i j) : w i = j := by
  obtain ⟨ha,hb,hc,hd⟩ := fit
  fin_cases j <;> simp [marks] at h
  · exact ha i h
  · exact hb i h
  · exact hc i h
  · exact hd i h

theorem nearTrap {E F : ℤ} {w : ℤ → Fin 4} (ha : Avoid E F w)
    (hf : 0 ≤ F) (he : 2*F < E) (σ : Equiv.Perm (Fin 4))
    (t a b c d : ℕ)
    (fit : Fits (fun i => σ (w (F*ux true i + E*vy true i))) a b c d) :
    trap t a b c d = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  unfold trap at hit
  generalize t/24 = k at hit
  dsimp only at hit
  generalize pi4 _ = π at hit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨hu,hinj⟩,hb⟩ := hit
  let u := k/18
  let v := 2+2*(k/2%9)+u%2
  let z : ℤ := F*u+E*v
  have hu' : u ≤ 9 := hu
  have hv : 2 ≤ v ∧ v ≤ 19 ∧ v%2 = u%2 := by unfold v; omega
  have hz : 2*E ≤ z := by unfold z; nlinarith
  have hZ : z+38*E+4*F ≤ 57*(E+F) := by
    unfold z
    have huZ : (u : ℤ) ≤ 9 := by omega
    have hvZ : (v : ℤ) ≤ 19 := by omega
    nlinarith
  apply noBlock ha hf he hz hZ (↑(k%2)) (by omega) (by omega) (σ.symm ∘ π)
    (σ.symm.injective.comp (show Function.Injective π from fun _ _ e => hinj _ _ e))
  intro x y hx xh hy yh hp
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hy
  have row := List.all_eq_true.mp hb i (List.mem_range.mpr (by omega))
  have col := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
  have par : (i+j)%2 = k%2 := by omega
  simp only [par,bne_self_eq_false,Bool.false_or] at col
  let l := (u+2*i)*29+(v+4*j)/2
  have hl := mark_ok fit l (π (phase i j)) col
  have hx' : l/29 = u+2*i := by unfold l; omega
  have hy' : l%29 = (v+4*j)/2 := by unfold l; omega
  have lx : ux true l = (u:ℤ)+2*i := by simp only [ux,ite_true,hx']; omega
  have ly : vy true l = (v:ℤ)+4*j := by simp only [vy,ite_true,hx',hy']; omega
  change σ (w (F*ux true l+E*vy true l)) = _ at hl
  rw [lx,ly] at hl
  have lab : posn E F z i j = F*((u:ℤ)+2*i)+E*((v:ℤ)+4*j) := by unfold posn z; ring
  rw [lab]
  exact (σ.eq_symm_apply.mpr hl)

end Arxiv2611_14913
