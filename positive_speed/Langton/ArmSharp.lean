import Langton.ArmSharpFeed

/-!
A proof for a single verified row transducer lifts to every seam of an
actual ant track. The induction is on elapsed time. Both the tape of
child calls and the tape of calls facing the other way occupy strictly
shorter subintervals. The latter has no smaller-width obligation.
-/
namespace Langton.BoardUpper.Sharp

theorem ports_inj : Function.Injective ports := by
  intro v
  induction v with
  | nil => rintro (_|⟨x,y⟩) <;> simp [ports]
  | cons l v ih =>
    intro w hw
    obtain ⟨x,y⟩ := l
    cases w with
    | nil => simp [ports] at hw
    | cons t w =>
      obtain ⟨i,j⟩ := t
      simp only [ports,List.cons.injEq] at hw
      rw [hw.1,hw.2.1,ih hw.2.2]

variable {N q : ℕ} (r : Track N q)

/-- Only the first and last crossing are dropped on reversing the
viewpoint. The intervening crossings pair up in the opposite direction. -/
theorem opposite_tape {z : ℤ} {a b : ℕ} {x y : Port} {w : Word}
    (hab : a ≤ b) (hbq : b ≤ q) (ha : r.x a < z) (hb : r.x b < z)
    (hs : scan r z b = scan r z a ++ ports ((x,y)::w)) :
    ∃ i j, a < i ∧ i ≤ j ∧ j < b ∧
      r.dual.x i < (N:ℤ)-z ∧ r.dual.x j < (N:ℤ)-z ∧
      scan r.dual (N-z) j = scan r.dual (N-z) i ++ ports (shift ((x,y)::w)) := by
  obtain ⟨i,hi,hib,hxi,hsi⟩ := first_rise r hab hbq ha (by
    rw [hs]; simp [ports])
  obtain ⟨j,hij,hjb,hxj,hsj⟩ := last_fall r hib hb (by
    rw [hs,hsi]; simp [ports])
  refine ⟨i,j,hi,hij,hjb,?_,?_,?_⟩
  · change (N:ℤ)-1-r.x i < (N:ℤ)-z; omega
  · change (N:ℤ)-1-r.x j < (N:ℤ)-z; omega
  · obtain ⟨t,ht⟩ := ports_shift x y w
    have hx : r.y i = x := by
      have after : ∃ rest, scan r z b = scan r z i ++ rest := by
        clear hs hsj hjb hij hab hbq hb
        induction b, hib using Nat.le_induction with
        | base => exact ⟨[],by simp⟩
        | succ k hk ih =>
          rw [scan]
          obtain ⟨l,hl⟩ := ih
          split
          · exact ⟨l,hl⟩
          · exact ⟨l ++ [r.y (k+1)],by rw [hl,List.append_assoc]⟩
      obtain ⟨rest,hrest⟩ := after
      rw [hs,hsi,List.append_assoc] at hrest
      have h := List.append_cancel_left hrest
      simp [ports] at h
      exact h.1.symm
    rw [scan_dual,scan_dual,hsi,hx]
    rw [hsj,ht] at hs
    simpa only [List.dropLast_concat] using
      congrArg List.dropLast (show scan r z j ++ [r.y (j+1)] =
        ((scan r z a ++ [x]) ++ ports (shift ((x,y)::w))) ++ [t] from
        by simpa only [List.append_assoc,List.singleton_append] using hs)

variable {P : Bool → ℕ → Word → Prop}

/-- Every complete tape on a track satisfies any closed row rule. -/
theorem derive (rule : Rule P) (z : ℤ) (a b : ℕ) (hab : a ≤ b)
    (hbq : b ≤ q) (ha : r.x a < z) (hb : r.x b < z)
    (w : Word) (hs : scan r z b = scan r z a ++ ports w) :
    P (r.par z) ((N:ℤ)-z).toNat w := by
  generalize he : b-a = d
  induction d using Nat.strong_induction_on generalizing a b r w z with
  | h d ih =>
    cases w with
    | nil => exact rule.nil _ _
    | cons l w =>
      obtain ⟨x,y⟩ := l
      obtain ⟨i,j,hi,hij,hjb,hxi,hxj,hsj⟩ := opposite_tape r hab hbq ha hb hs
      have rev := ih (j-i) (by omega) r.dual (N-z) i j hij (by omega) hxi hxj _ hsj rfl
      rw [Track.dual_par] at rev
      obtain ⟨u,v,feed,h₁,h₂⟩ := extract r a b z hab hbq ha hb
      have eq := ports_inj (List.append_cancel_left (h₁.symm.trans hs))
      subst u
      have hx : z ≤ r.x i := by
        change (N:ℤ)-1-r.x i < (N:ℤ)-z at hxi
        omega
      have hz : z < (N:ℤ) := by have := r.bound i (by omega); omega
      have near : r.x (a+1) < z+1 := by
        have h := r.motion a (by omega)
        split at h <;> omega
      have far : r.x (b-1) < z+1 := by
        have h := r.motion (b-1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
        split at h <;> omega
      have cs : scan r (z+1) (b-1) = scan r (z+1) (a+1) ++ ports v := by
        have h : scan r (z+1) b = scan r (z+1) (b-1) := by
          conv_lhs => rw [show b = b-1+1 by omega,scan]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ b),if_pos (by omega)]
        rw [← h, h₂, scan, if_pos (by omega)]
      have child := ih (b-1-(a+1)) (by omega) r (z+1) (a+1) (b-1)
        (by omega) (by omega) near far v cs rfl
      have flip : r.par (z+1) = !r.par z := by
        have h := r.flip z
        cases p : r.par z <;> cases t : r.par (z+1) <;> simp_all only [ne_eq,Bool.not_true,Bool.not_false]
      rw [flip] at child
      rw [show ((N:ℤ)-z).toNat = ((N:ℤ)-(z+1)).toNat + 1 by omega]
      exact rule.cons feed child rev

/-- A seam loses at most its two unmatched ends when paired into calls. -/
theorem seam_witness {P : Bool → ℕ → Word → Prop} (rule : Rule P)
    {N q : ℕ} (r : Track N q) (z : ℤ) (w : ℕ) (hz : z + (w : ℤ) = (N : ℤ)) :
    ∃ u, P (r.par z) w u ∧ tally r.x z q ≤ 2 * u.length + 2 := by
  by_cases ex : ∃ a, a ≤ q ∧ r.x a < z
  · have start : ∃ a, a ≤ q ∧ r.x a < z ∧ tally r.x z a ≤ 1 := by
      by_cases left : r.x 0 < z
      · exact ⟨0,by omega,left,by simp [tally]⟩
      obtain ⟨j,hj,hx⟩ := ex
      obtain ⟨a,ha,haq,hxa,_,hist⟩ :=
        r.descend le_rfl (le_of_not_gt left) ⟨j,by omega,hj,hx⟩
      refine ⟨a,haq,by omega,?_⟩
      rw [r.above ha.le (le_of_not_gt left) hist,tally]
      split <;> omega
    obtain ⟨a,haq,ha,pre⟩ := start
    let b := Nat.findGreatest (fun j => r.x j < z) q
    have hab : a ≤ b := Nat.le_findGreatest (P := fun j => r.x j < z) haq ha
    have hbq : b ≤ q := Nat.findGreatest_le _
    have hb : r.x b < z := Nat.findGreatest_spec (P := fun j => r.x j < z) haq ha
    obtain ⟨u,_,_,hu,_⟩ := extract r a b z hab hbq ha hb
    have h := derive r rule z a b hab hbq ha hb u hu
    rw [show ((N:ℤ)-z).toNat = w by omega] at h
    refine ⟨u,h,?_⟩
    have len := congrArg List.length hu
    rw [List.length_append,ports_length,scan_length,scan_length] at len
    have post : tally r.x z q ≤ tally r.x z b + 1 := by
      rcases hbq.eq_or_lt with e|lt
      · rw [e]; omega
      have above : ∀ j, b < j → j ≤ q → z ≤ r.x j := fun j hj hjq =>
        le_of_not_gt (Nat.findGreatest_is_greatest hj hjq)
      rw [r.above lt (above (b+1) (by omega) lt)
        (fun j h h' => above j h h'.le),tally]
      have := above q lt le_rfl
      split_ifs <;> omega
    omega
  · push_neg at ex
    refine ⟨[],rule.nil _ _,?_⟩
    rw [r.above (Nat.zero_le q) (ex 0 (by omega)) (fun i _ h => ex i h.le),tally]
    split <;> omega

theorem seam_sharp {P : Bool → ℕ → Word → Prop} (rule : Rule P) (C : ℕ)
    (bound : ∀ {p n w}, P p n w → 2 * w.length ≤ n + C)
    {N q : ℕ} (r : Track N q) (z : ℤ) (w : ℕ) (hz : z + (w : ℤ) = (N : ℤ)) :
    tally r.x z q ≤ w + C + 2 := by
  obtain ⟨u,p,m⟩ := seam_witness rule r z w hz
  have := bound p
  omega

end Langton.BoardUpper.Sharp
