import Langton.ArmSharpWords

/-!
Extract exact ordered child calls on the seam one column farther out.
No independence or termination assumptions are made for the child.
-/
namespace Langton.BoardUpper.Sharp

variable {N q : ℕ} (r : Track N q)

theorem scan_exit {a b : ℕ} {z : ℤ} (hab : a < b) (hxb : r.x b < z)
    (hin : ∀ j, a ≤ j → j < b → z ≤ r.x j) :
    scan r z b = scan r z a ++ [r.y b] := by
  have h := scan_above r (show a ≤ b-1 by omega) (fun j hj hj' => hin j hj (by omega))
  have := hin (b-1) (by omega) (by omega)
  conv_lhs => rw [show b = b-1+1 by omega,scan]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b),if_neg (by omega),h]

theorem extract_single (a b : ℕ) (z : ℤ) (ha : 0 < a) (hab : a < b)
    (hbq : b ≤ q) (hxa : r.x a = z) (hxb : r.x b = z-1)
    (hin : ∀ j, a ≤ j → j < b → z ≤ r.x j) :
    ∃ v, Single (r.par z) (r.mask a z) (r.y a) (r.fwd a) (r.y b) (r.mask b z) v ∧
      scan r (z+1) b = scan r (z+1) a ++ ports v := by
  generalize he : b-a = d
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    have hloc := r.localStep a ha (by omega)
    rw [hxa] at hloc
    obtain ⟨step,dep,mask,_⟩ := hloc
    have hmove := r.motion a (by omega)
    have hx := (r.sheet a ha (by omega)).symm
    have hy := (r.sheet (a+1) (by omega) (by omega)).symm
    rw [hxa] at hx hmove
    cases hf : r.fwd (a+1) with
    | false =>
      rw [hf] at dep hmove
      simp only [Bool.false_eq_true, ↓reduceIte] at hmove
      have eq : b = a+1 := by
        by_contra h
        have := hin (a+1) (by omega) (by omega)
        omega
      subst b
      have ny : oddPort (r.y (a+1)) ≠ r.par z := by
        rw [hy,hmove]
        simpa using (r.flip (z-1)).symm
      rw [mask]
      exact ⟨[],.ret hx ny step dep,by rw [scan,if_pos (by omega)]; simp [ports]⟩
    | true =>
      rw [hf] at dep hmove
      simp only [if_true] at hmove
      obtain ⟨m,ham,hmb,hxm,hfm,hbefore⟩ :=
        r.descend (a := a+1) (z := z+1) hbq (by omega) ⟨b, by omega, le_rfl, by omega⟩
      rw [add_sub_cancel_right] at hxm
      have mb : m < b := lt_of_le_of_ne hmb (by rintro rfl; omega)
      obtain ⟨v,child,scanv⟩ := ih (b-m) (by omega) m (by omega) mb hxm
        (fun j h h' => hin j (by omega) h') rfl
      have same : r.mask m z = r.mask (a+1) z :=
        r.mask_same (by omega) (by omega) (by omega) (fun j h h' => by
          have := hbefore j h h'
          omega)
      rw [same,mask,hfm] at child
      have hm := (r.sheet m (by omega) (by omega)).symm
      rw [hxm] at hm
      have ny : oddPort (r.y (a+1)) ≠ r.par z := by rw [hy,hmove]; exact r.flip z
      refine ⟨(r.y (a+1),r.y m)::v,.advance hx ny hm step dep child,?_⟩
      rw [scanv,scan_exit r ham (by omega) hbefore,scan,if_neg (by omega)]
      simp [ports]

/-- The first sample may be an unmatched half-step. The column is
unchanged up to the first crossing and its mask at time one is then
the correct initial one. -/
theorem extract (a b : ℕ) (z : ℤ) (hab : a ≤ b)
    (hbq : b ≤ q) (hxa : r.x a < z) (hxb : r.x b < z) :
    ∃ w v, Feed (r.par z) (r.mask (max a 1) z) w (r.mask (max b 1) z) v ∧
      scan r z b = scan r z a ++ ports w ∧
      scan r (z+1) b = scan r (z+1) a ++ ports v := by
  generalize he : b-a = d
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    rcases hab.eq_or_lt with e | lt
    · subst a
      exact ⟨[],[],.nil,by simp [ports],by simp [ports]⟩
    have same : r.mask (max a 1) z = r.mask (a+1) z := by
      by_cases ha : a = 0
      · subst a; rfl
      rw [max_eq_left (by omega : 1 ≤ a)]
      exact ((r.localStep a (by omega) (by omega)).2.2.2 z (by omega)).symm
    have hm := r.motion a (by omega)
    have near : r.x (a+1) ≤ z := by split at hm <;> omega
    have outer : scan r (z+1) (a+1) = scan r (z+1) a := by rw [scan, if_pos (by omega)]
    rw [same]
    by_cases h : r.x (a+1) < z
    · have H := ih (b-(a+1)) (by omega) (a+1) lt h rfl
      rw [max_eq_left (by omega : 1 ≤ a+1),outer,scan,if_pos (by omega)] at H
      exact H
    · have hf : r.fwd (a+1) = true := by split at hm; assumption; omega
      obtain ⟨m,ham,hmb,hxm,_,hbefore⟩ :=
        r.descend (a := a+1) (z := z) hbq (by omega) ⟨b, by omega, le_rfl, hxb⟩
      obtain ⟨v,head,scanv⟩ :=
        extract_single r (a+1) m z (by omega) ham (by omega) (by omega) hxm hbefore
      rw [hf] at head
      obtain ⟨w,u,tail,scanw,scanu⟩ := ih (b-m) (by omega) m hmb (by omega) rfl
      rw [max_eq_left (by omega : 1 ≤ m)] at tail
      refine ⟨(r.y (a+1),r.y m)::w,v++u,.cons head tail,?_,?_⟩
      · rw [scanw,scan_exit r ham (by omega) hbefore,scan,if_neg (by omega)]
        simp [ports]
      · rw [scanu,scanv,outer,ports_append,List.append_assoc]

end Langton.BoardUpper.Sharp
