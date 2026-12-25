module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Engine

@[expose] public section
namespace Arxiv2611_14913

def Fits (w : Paint) (a b c d : ℕ) : Prop :=
  (∀ i, a.testBit i → w i = 0) ∧ (∀ i, b.testBit i → w i = 1) ∧
  (∀ i, c.testBit i → w i = 2) ∧ (∀ i, d.testBit i → w i = 3)

def Good (g : ℕ → ℕ) (tr : Test) (w : Paint) : Prop :=
  (∀ i j, (g i).testBit j → w i ≠ w j) ∧
  ∀ t a b c d, Fits w a b c d → tr t a b c d = false

def Possible (g : ℕ → ℕ) (tr : Test) (a b c d : ℕ) : Prop :=
  ∃ w, (∀ π : Equiv.Perm (Fin 4), Good g tr (π ∘ w)) ∧ Fits w a b c d

variable {g : ℕ → ℕ} {tr : Test} {a b c d : ℕ}

theorem extendFit {w : Paint} {s i : ℕ} {r : Fin 4}
    (h : ∀ j, s.testBit j → w j = r) (hi : w i = r) :
    ∀ j, (s ||| (1 <<< i)).testBit j → w j = r := by
  intro j hj
  simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow] at hj
  rcases hj with hj|hj
  · exact h j hj
  · subst j; exact hi

theorem clearBit {w : Paint} {s i : ℕ} {r : Fin 4}
    (h : ∀ j, s.testBit j → w j = r) (hi : w i = r)
    (hg : ∀ j, (g i).testBit j → w i ≠ w j) : s &&& g i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases hs : s.testBit j
  · simp
  · have hn : (g i).testBit j ≠ true := fun hh => hg j hh (hi.trans (h j hs).symm)
    simp [Bool.eq_false_iff.mpr hn]

def Closed (g : ℕ → ℕ) (tr : Test) (a b c d : ℕ) := ¬Possible g tr a b c d

theorem splitNode (i : ℕ)
    (h0 : a &&& g i = 0 → Closed g tr (a ||| (1 <<< i)) b c d)
    (h1 : b &&& g i = 0 → (b = 0 → a ≠ 0) → Closed g tr a (b ||| (1 <<< i)) c d)
    (h2 : c &&& g i = 0 → (c = 0 → a ≠ 0 ∧ b ≠ 0) → Closed g tr a b (c ||| (1 <<< i)) d)
    (h3 : d &&& g i = 0 → (d = 0 → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) → Closed g tr a b c (d ||| (1 <<< i))) :
    Closed g tr a b c d := by
  rintro ⟨w,hw,fit⟩
  let m : Fin 4 → ℕ := ![a,b,c,d]
  let r : Fin 4 := if m (w i) ≠ 0 then w i else if a = 0 then 0 else
    if b = 0 then 1 else if c = 0 then 2 else 3
  have move : r ≠ w i → m (w i) = 0 ∧ m r = 0 := by
    intro ne
    have hm : m (w i) = 0 := by by_contra h; simp [r,h] at ne
    refine ⟨hm,?_⟩
    simp only [r,hm,ne_eq,not_true_eq_false,ite_false]
    split_ifs with ha hb hc
    · exact ha
    · exact hb
    · exact hc
    · generalize w i = y at hm
      fin_cases y <;> simp [m,ha,hb,hc] at hm; exact hm
  let σ := Equiv.swap (w i) r
  let v := σ ∘ w
  have vi : v i = r := Equiv.swap_apply_left _ _
  have ok : ∀ π : Equiv.Perm (Fin 4), Good g tr (π ∘ v) := fun π => hw (σ.trans π)
  have hg : ∀ j, (g i).testBit j → v i ≠ v j := (hw σ).1 i
  have vf : Fits v a b c d := by
    have aux (z : Fin 4) (f : ∀ j, (m z).testBit j → w j = z) :
        ∀ j, (m z).testBit j → v j = z := by
      intro j hj
      have hn : m z ≠ 0 := by intro e; simp [e] at hj
      change Equiv.swap (w i) r (w j) = z
      rw [f j hj]
      by_cases h : r = w i
      · simp [h]
      · exact Equiv.swap_apply_of_ne_of_ne (fun e => hn (e.symm ▸ (move h).1))
          (fun e => hn (e.symm ▸ (move h).2))
    exact ⟨aux 0 fit.1,aux 1 fit.2.1,aux 2 fit.2.2.1,aux 3 fit.2.2.2⟩
  have prior (x : Fin 4) (he : v i = x) (hz : m x = 0) :
      (x ≠ 0 → a ≠ 0) ∧ (x ≠ 0 → x ≠ 1 → b ≠ 0) ∧ (x = 3 → c ≠ 0) := by
    have e : r = x := vi.symm.trans he
    have hm : m (w i) = 0 := by
      by_contra h
      simp only [r,ite_eq_left h] at e
      exact h (e.symm ▸ hz)
    simp only [r,hm,ne_eq,not_true_eq_false,ite_false] at e
    split_ifs at e <;> omega
  obtain ⟨ha,hb,hc,hd⟩ := vf
  have hv : v i = 0 ∨ v i = 1 ∨ v i = 2 ∨ v i = 3 := by omega
  rcases hv with e|e|e|e
  · exact h0 (clearBit ha e hg) ⟨v,ok,extendFit ha e,hb,hc,hd⟩
  · exact h1 (clearBit hb e hg) (fun h => (prior 1 e h).1 (by decide))
      ⟨v,ok,ha,extendFit hb e,hc,hd⟩
  · refine h2 (clearBit hc e hg) (fun h => ?_) ⟨v,ok,ha,hb,extendFit hc e,hd⟩
    exact ⟨(prior 2 e h).1 (by decide),(prior 2 e h).2.1 (by decide) (by decide)⟩
  · refine h3 (clearBit hd e hg) (fun h => ?_) ⟨v,ok,ha,hb,hc,extendFit hd e⟩
    exact ⟨(prior 3 e h).1 (by decide),(prior 3 e h).2.1 (by decide) (by decide),
      (prior 3 e h).2.2 rfl⟩

theorem zeroTape (g : ℕ → ℕ) (tr : Test) (k a b c d : ℕ) :
    run g tr k a b c d 0 = 0 := by cases k <;> simp [run]

theorem checkRun (k t : ℕ) (h : run g tr k a b c d t ≠ 0) : Closed g tr a b c d := by
  induction k generalizing a b c d t with
  | zero => simp [run] at h
  | succ k ih =>
    have step {u x y z q s : ℕ}
        (e : (if u == 0 then run g tr k x y z q s else s) ≠ 0) :
        s ≠ 0 ∧ (u = 0 → Closed g tr x y z q) := by
      constructor
      · intro hh
        simp [hh,zeroTape] at e
      · intro hu
        rw [ite_eq_left (beq_iff_eq.mpr hu)] at e
        exact ih _ e
    rw [run] at h
    split at h
    · contradiction
    split at h
    · obtain ⟨e3,d3⟩ := step h
      obtain ⟨e2,d2⟩ := step e3
      obtain ⟨e1,d1⟩ := step e2
      obtain ⟨_,d0⟩ := step e1
      exact splitNode (t % 16384) d0 (fun e _ => d1 e) (fun e _ => d2 e) (fun e _ => d3 e)
    · rintro ⟨w,ok,fit⟩
      have hh := (ok (Equiv.refl _)).2 (t%16384-4096) a b c d fit
      simp [hh] at h

end Arxiv2611_14913
