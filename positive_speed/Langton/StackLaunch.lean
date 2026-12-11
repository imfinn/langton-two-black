import Langton.StackReplay

/-!
The first block compares the paint on an infinite, forward-invariant set.
We exclude three wake positions on its base line. Repeating that comparison
proves a permanent standard highway, and a separate 72-move prefix gives the
exact first crossing of the left side of the square.
-/
namespace Langton.Stack

open Markers

structure Ready (s : State) (o : Point) : Prop where
  pos : s.pos = o
  dir : s.dir = .west
  board : ∀ z, front z → s.board (z+o) = color launchInk z

private theorem Ready.start {s o} (h : Ready s o) :
    (shift o s).pos = (0,0) ∧ (shift o s).dir = .west ∧
    ∀ z, front z → (shift o s).board z = color launchInk z :=
  ⟨by simp [shift,h.pos], h.dir, h.board⟩

private theorem stable {L} (h : agrees L) (p : Point) (hp : front p) :
    color L (p+drift) = color launchInk p := by
  by_cases hm : p ∈ launchInk ++ L.map (· - drift)
  · simpa [hp] using List.all_eq_true.mp h p hm
  · have ha : p ∉ launchInk := fun h => hm (List.mem_append_left _ h)
    have hb : p+drift ∉ L := fun h => hm (List.mem_append_right _
      (List.mem_map.mpr ⟨_,h,add_sub_cancel_right _ _⟩))
    simp [color, ha,hb]

theorem Ready.next {s o} (h : Ready s o) :
    Ready (run s 104) (o+drift) ∧
    ∀ j < 104, read s j = standardBit (80+j) := by
  obtain ⟨hp,hd,hb⟩ := h.start
  obtain ⟨steps,pos,dir,L,endOK,paint⟩ := checked launch_check _ hp hd hb
  rw [shift_run] at pos dir paint
  constructor
  · constructor
    · rw [add_comm o drift]
      exact sub_eq_iff_eq_add.mp pos
    · simp only [shift] at dir; exact dir
    · intro z hz
      have hf : front (z+drift) := by simp [front,drift] at hz ⊢; omega
      rw [show z+(o+drift) = z+drift+o by abel]
      exact (paint _ hf).trans (stable endOK z hz)
  · intro j hj
    have hh := (steps j hj).2
    simp only [read,shift_run] at hh
    simpa [shift,read] using hh

theorem Ready.forever {s o} (h : Ready s o) :
    TranslatesFrom s 104 drift ∧ ∀ j, read s j = standardBit (80+j) := by
  have allbits (j : ℕ) : read s j = standardBit (80+j) := by
    induction j using Nat.strong_induction_on generalizing s o with
    | h j ih =>
      by_cases hj : j < 104
      · exact h.next.2 _ hj
      have hr := ih (j-104) (by omega) h.next.1
      unfold standardBit at hr ⊢
      rw [show (80+j)%104 = (80+(j-104))%104 by omega, ←hr]
      unfold read
      rw [←run_add,show 104+(j-104) = j by omega]
  have same (i : ℕ) : read s i = read (run s 104) i := by
    have he : read (run s 104) i = read s (104+i) := by simp only [read,run_add]
    rw [he,allbits,allbits]
    unfold standardBit
    rw [show (80+(104+i))%104 = (80+i)%104 by omega]
  refine ⟨⟨by decide, by decide, fun j => ?_⟩,allbits⟩
  have pre := (prefix_of_word s (run s 104) j (h.dir.trans h.next.1.dir.symm)
    (fun i _ => same i)).1 j le_rfl
  have pos := pre.1
  unfold relPos at pos
  rw [run_add]
  refine ⟨?_,pre.2.symm,by unfold read; rw [run_add]; exact (same j).symm⟩
  rw [h.pos,h.next.1.pos] at pos
  rw [sub_eq_iff_eq_add.mp pos.symm]
  abel

def lead (p : Point) := front p && decide (-8 < p.1 ∧ p.2 ≤ 5)

theorem Ready.exit {s o} (h : Ready s o) :
    (∀ j < 72, -8 < (run s j).pos.1-o.1 ∧ (run s j).pos.1-o.1 ≤ 0 ∧
      0 ≤ (run s j).pos.2-o.2 ∧ (run s j).pos.2-o.2 ≤ 5) ∧
    (run s 72).pos = (-8,2)+o := by
  have cert : check lead (fun _ _ => true) (fun _ => true)
      (-8,2) .west 72 0 launchInk (0,0) .west := by decide +kernel
  obtain ⟨hp,hd,hb⟩ := h.start
  obtain ⟨path,hq,_⟩ := checked cert _ hp hd
    (fun p hz => hb p (by simp only [lead,Bool.and_eq_true] at hz; exact hz.1))
  rw [shift_run] at hq
  refine ⟨?_,sub_eq_iff_eq_add.mp hq⟩
  intro j hj
  have hh := (path j hj).1
  rw [shift_run] at hh
  simp [shift,lead,front] at hh
  omega

end Langton.Stack
