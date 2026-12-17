import Langton.B92Layer

/-! # Choosing an enclosing contact away from all the source copies

A sufficiently high point in the common quadrant cannot be within M
of any site of the chosen finite set of roles. Take the X and Y teeth
from one reference copy. Period shifts supply aligned terminals in all
the other copies, with the same phases.
-/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

namespace Replay.Blocks
variable {M : ℕ} {U : Motion} {h : Replay A x} (B : h.Blocks m M U)

variable [LocallyFiniteOrder h.Role]

theorem free_layer (p : h.Priority) {b : ℤ} (hb : b = 1 ∨ b = -1)
    (fq : h.FiniteQ b) (esc : Escapes x) (lo hi : h.Role) :
    ∃ l : B.Layer, h.role l.w < lo ∧ hi < h.role (l.w*star) := by
  choose bound cap using fun j : Fin m => fq (h.role (B.s j)) (-(M:ℤ)) (-(M:ℤ))
  let K := univ.sup fun j => (bound j).natAbs
  obtain ⟨w,l,r,a,d,e⟩ := h.outer_zero p (by omega : b ≠ 0) fq
    (min B.low lo) (max B.high hi) (K + 2*(M:ℤ))
  choose t term align using fun c => h.terminal_axis esc B.source B.motion c (axis c (pos x w))
  have aligned (j : Fin m) (c : Bool) :
      axis c (B.point t j c) = axis c (pos x w) := by
    cases c
    · rw [B.point_false]
      simpa [axis] using align false
    · rw [B.point_true]
      simpa [axis] using align true
  refine ⟨⟨w,t,lt_of_lt_of_le l (min_le_left _ _),lt_of_le_of_lt (le_max_left _ _) r,
    term,aligned,?_⟩,lt_of_lt_of_le l (min_le_right _ _),lt_of_le_of_lt (le_max_right _ _) r⟩
  intro j c
  by_contra! near
  have same := aligned j c
  have away : -(M:ℤ) ≤ (B.point t j c).1 ∧ -(M:ℤ) ≤ b*(B.point t j c).2 ∧
      (K:ℤ) < (B.point t j c).1 + b*(B.point t j c).2 := by
    cases c <;> rcases hb with rfl|rfl <;>
      simp only [axis,ite_true,Bool.false_eq_true,ite_false,Bool.not_true,Bool.not_false,
        one_mul,neg_mul] at near same a d e ⊢ <;> omega
  have bd := cap j _ (h.zrole (B.s j) (B.date t j c))
  rw [(B.copies j _).1] at bd
  have step : (bound j).natAbs ≤ K :=
    le_sup (f:=fun j => (bound j).natAbs) (mem_univ j)
  exact not_le_of_gt away.2.2 ((bd away.1 away.2.1).trans (by omega))

/-- In either direction of the reference drift, jointly repeat the two
terminals and the outside call, holding their relative positions fixed. -/
theorem repeat_layer (esc : Escapes x) (recurs : Returns x) (l : B.Layer) (H : ℤ) :
    ∃ r : B.Layer, h.role r.w = h.role l.w ∧ h.role (r.w*star) = h.role (l.w*star) ∧
      H < U.score true (pos x r.w) ∧
      ∀ c, pos x (B.base*tick^(r.t c)) - pos x r.w =
        pos x (B.base*tick^(l.t c)) - pos x l.w := by
  let u (c : Bool) := B.base*tick^(l.t c)
  let S := univ.image u
  have e : External x l.w false := (h.less _ _).mp (l.left.trans (B.le.trans_lt l.right))
  have dx : U.drift.1 ≠ 0 := U.tilted true
  have pick : ∃ v, h.role v = h.role l.w ∧ h.Copies l.w v S ∧
      H < U.score true (pos x v) := by
    have posSide (z : ℤ) (gt : H.natAbs < z) (sg : 0 < U.drift.1) :
        H < z * U.drift.1 :=
      lt_of_lt_of_le (by omega) (le_mul_of_one_le_right (by omega) (by omega))
    have negSide (z : ℤ) (lt : z < -(H.natAbs:ℤ)) (sg : U.drift.1 < 0) :
        H < z * U.drift.1 := by
      rw [← neg_mul_neg z U.drift.1]
      exact lt_of_lt_of_le (by omega) (le_mul_of_one_le_right (by omega) (by omega))
    have forward (f : ∀ᶠ i : ℕ in atTop, H < U.score true (pos x (l.w*tick^i))) :
        ∃ v, h.role v = h.role l.w ∧ h.Copies l.w v S ∧ H < U.score true (pos x v) := by
      obtain ⟨N,a⟩ := eventually_atTop.mp f
      obtain ⟨i,hi,b⟩ := (h.repeat_sites recurs l.w S N).1
      exact ⟨_,h.nrole _ i,b,a i hi⟩
    have backward (f : ∀ᶠ i : ℕ in atTop, H < U.score true (pos x (l.w*(tick^i)⁻¹))) :
        ∃ v, h.role v = h.role l.w ∧ h.Copies l.w v S ∧ H < U.score true (pos x v) := by
      obtain ⟨N,a⟩ := eventually_atTop.mp f
      obtain ⟨i,hi,b⟩ := (h.repeat_sites recurs l.w S N).2
      exact ⟨_,h.prole _ i,b,a i hi⟩
    rcases esc l.w false e true with ⟨f,g⟩ | ⟨f,g⟩
    · rcases lt_or_gt_of_ne dx with neg|po
      · exact backward ((g.eventually (eventually_lt_atBot (-(H.natAbs:ℤ)))).mono
          fun _ a => negSide _ a neg)
      · exact forward ((f.eventually (eventually_gt_atTop (H.natAbs:ℤ))).mono
          fun _ a => posSide _ a po)
    · rcases lt_or_gt_of_ne dx with neg|po
      · exact forward ((f.eventually (eventually_lt_atBot (-(H.natAbs:ℤ)))).mono
          fun _ a => negSide _ a neg)
      · exact backward ((g.eventually (eventually_gt_atTop (H.natAbs:ℤ))).mono
          fun _ a => posSide _ a po)
  obtain ⟨v,sv,⟨pv,copy⟩,big⟩ := pick
  have times (c : Bool) : ∃ z : ℤ, U.Terminal z ∧
      pos x (B.base*tick^z) - pos x v = pos x (u c) - pos x l.w := by
    obtain ⟨z,a,b,d⟩ := copy (u c) (mem_image_of_mem u (mem_univ c))
    obtain ⟨t,g,f⟩ := h.at_offset (a.trans (h.zrole _ _))
    refine ⟨t,(h.terminal_iff B.source B.motion t).mpr ?_,by rw [← g];exact d⟩
    rw [← f,b]
    exact (h.terminal_iff B.source B.motion _).mp (l.terminal c)
  choose t term eq using times
  have transport (j : Fin m) (c : Bool) :
      B.point t j c - pos x v = B.point l.t j c - pos x l.w := by
    cases c
    · rw [B.point_false,B.point_false,add_sub_right_comm,add_sub_right_comm _ _ (pos x l.w),eq false]
    · rw [B.point_true,B.point_true,add_sub_right_comm,add_sub_right_comm _ _ (pos x l.w),eq true]
  have aligned (j : Fin m) (c : Bool) : axis c (B.point t j c) = axis c (pos x v) := by
    have m := congrArg (axis c) (transport j c)
    have a := l.aligned j c
    cases c <;> simp [axis] at a m ⊢ <;> omega
  refine ⟨⟨v,t,by rw [sv];exact l.left,by rw [pv];exact l.right,term,aligned,?_⟩,sv,pv,big,eq⟩
  intro j c
  have m := congrArg (axis (!c)) (transport j c)
  have a := l.far j c
  cases c <;> simp [axis] at a m ⊢ <;> omega

end Replay.Blocks
end
end Langton.F63.B92
