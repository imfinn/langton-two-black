import Langton.B91Marks
import Langton.B91Order

/-!
# B91. An exact finite span identifies the recurring partner

The span is the number of roles in the strict interval between the
two endpoints. In a locally finite order this count, together with
the side of the partner, specifies its role uniquely. Recurrence of
the corresponding countable mark therefore preserves the partner.
-/

namespace Langton.F63.B91.Replay
open Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
variable (h : Replay A x) [LocallyFiniteOrder h.Role]

theorem span_count (u v : Word) (m : ℕ) :
    Span x u v m ↔ m ≤ (Ioo (h.role u) (h.role v)).card := by
  let S := Ioo (h.role u) (h.role v)
  constructor
  · rintro ⟨f,p⟩
    have inj : Function.Injective (fun i => h.role (f i)) := by
      intro i j eq
      exact by_contra fun ne => (p i).2.2 j ne ((h.same _ _).mp eq)
    have sub : univ.image (fun i => h.role (f i)) ⊆ S := by
      intro a mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact mem_Ioo.mpr ⟨(h.less _ _).mpr (p i).1,(h.less _ _).mpr (p i).2.1⟩
    have := card_le_card sub
    rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at this
  · intro size
    let d (i : Fin m) : Fin S.card := ⟨i,lt_of_lt_of_le i.isLt size⟩
    let g := S.orderEmbOfFin rfl
    choose rep witness using h.surj
    refine ⟨fun i => rep (g (d i)),?_⟩
    intro i
    have mem : g (d i) ∈ S := S.orderEmbOfFin_mem rfl _
    obtain ⟨l,r⟩ := mem_Ioo.mp mem
    rw [←h.less,←h.less,witness]
    refine ⟨l,r,?_⟩
    intro j ne eq
    have same := (h.same _ _).mpr eq
    rw [witness,witness] at same
    exact ne (Fin.ext (congrArg (Fin.val (n:=S.card)) (g.injective same)))

private theorem grow_right {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    {a b d : α} (ab : a < b) (bd : b < d) : (Ioo a b).card < (Ioo a d).card := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨l,r⟩ := mem_Ioo.mp hz
    exact mem_Ioo.mpr ⟨l,r.trans bd⟩
  · intro sub
    exact lt_irrefl b (mem_Ioo.mp (sub (mem_Ioo.mpr ⟨ab,bd⟩))).2

private theorem grow_left {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    {a b d : α} (ab : a < b) (bd : b < d) : (Ioo b d).card < (Ioo a d).card := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨l,r⟩ := mem_Ioo.mp hz
    exact mem_Ioo.mpr ⟨ab.trans l,r⟩
  · intro sub
    exact lt_irrefl b (mem_Ioo.mp (sub (mem_Ioo.mpr ⟨ab,bd⟩))).1

include h in
private theorem exact_mark (w : Word) (ne : h.role w ≠ h.role (w*star))
    (j : ℕ) (rank : x (w,.rank j) = true) :
    ∃ b m, SpanMark x w b j m := by
  rcases lt_or_gt_of_ne ne with a|a
  · refine ⟨false,(Ioo (h.role w) (h.role (w*star))).card,?_⟩
    simp [SpanMark,External,Bool.false_eq_true,ite_false,h.span_count,
      (h.less _ _).mp a,rank]
  · refine ⟨true,(Ioo (h.role (w*star)) (h.role w)).card,?_⟩
    simp [SpanMark,External,ite_true,h.span_count,(h.less _ _).mp a,rank]


private theorem same_mark {w v : Word} (eq : h.role v = h.role w)
    {b : Bool} {j m : ℕ} (first : SpanMark x w b j m) (second : SpanMark x v b j m) :
    h.role (v*star) = h.role (w*star) := by
  cases b
  · simp only [SpanMark,External,Bool.false_eq_true,ite_false,h.span_count,←h.less,eq]
      at first second
    rcases lt_trichotomy (h.role (v*star)) (h.role (w*star)) with lt|e|gt
    · have := grow_right second.1 lt
      omega
    · exact e
    · have := grow_right first.1 gt
      omega
  · simp only [SpanMark,External,ite_true,h.span_count,←h.less,eq] at first second
    rcases lt_trichotomy (h.role (v*star)) (h.role (w*star)) with lt|e|gt
    · have := grow_left lt first.1
      omega
    · exact e
    · have := grow_left gt second.1
      omega

/-- A contact recurs with its actual partner role and rank, arbitrarily
far both before and after its date in this calendar. -/
theorem repeat_rank (recurs : Recurs x) (w : Word) (ne : h.role w ≠ h.role (w*star))
    (j : ℕ) (rank : x (w,.rank j) = true) (N : ℕ) :
    (∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star) ∧
      x (w*tick^i,.rank j) = true) ∧
    (∃ i : ℕ, N ≤ i ∧ h.role (w*(tick^i)⁻¹*star) = h.role (w*star) ∧
      x (w*(tick^i)⁻¹,.rank j) = true) := by
  obtain ⟨b,m,mark⟩ := h.exact_mark w ne j rank
  obtain ⟨⟨i,hi,u⟩,⟨l,hl,v⟩⟩ := recurs w b j m mark N
  exact ⟨⟨i,hi,h.same_mark (h.nrole w i) mark u,u.2.1⟩,
    ⟨l,hl,h.same_mark (h.prole w l) mark v,v.2.1⟩⟩

end Langton.F63.B91.Replay
