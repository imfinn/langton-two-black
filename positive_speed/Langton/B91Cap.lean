import Langton.B91Marks
import Langton.B91Native

/-!
# B91 §2. The line cap persists for external calls in the film

Fix a finite sample of same-line dates of one polarity, from 0 through N.
Every sampled outgoing version is live just after N, and every sampled
incoming version is live just before 0. The same cut works for all dates
of the sample in a sufficiently late replay observation.
-/

namespace Langton.F63.B91.Replay
open Filter Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

private theorem future_time (j : ℕ) :
    ∀ᶠ i in atTop, h.time i (tick^j) = h.time i 1+j := by
  filter_upwards [h.ztime 1 (j : ℤ)] with i eq
  rw [zpow_natCast,one_mul] at eq
  omega

private theorem same_axis (col : Bool) (w : Word) (zero : axis col (pos x w) = 0) :
    ∀ᶠ i in atTop,
      h.vert i w ∈ (A (h.n i)).S ∧
      axis col (h.vert i w).site = axis col (h.state i 1).pos := by
  filter_upwards [h.at_vertex w,h.position w] with i v p
  refine ⟨v.1,?_⟩
  rw [← v.2,p]
  cases col <;> simp [axis] at zero ⊢ <;> exact zero

private theorem common_cut (col b : Bool) (N j : ℕ) (hj : j ≤ N)
    (zero : axis col (pos x (tick^j)) = 0) (cross : External x (tick^j) b) :
    ∀ᶠ i in atTop,
      h.vert i (tick^j) ∈ lineAt (A (h.n i)).S
        (if b then h.time i 1 else h.time i 1 + N + 1) col (axis col (h.state i 1).pos) ∧
      (if b then (h.vert i (tick^j)).r else (h.vert i (tick^j)).w) = h.time i 1+j+1 := by
  cases b
  · change Far x (tick^j) (tick^j*star) at cross
    filter_upwards [h.same_axis col _ zero,h.future_time j,h.outgoing _ cross,
      h.far_time _ _ cross (N+1)] with i v t endpoints far
    simp only [Bool.false_eq_true,ite_false,mem_lineAt,Live]
    exact ⟨⟨v.1,⟨by omega,by omega⟩,v.2⟩,by omega⟩
  · change Far x (tick^j*star) (tick^j) at cross
    filter_upwards [h.same_axis col _ zero,h.future_time j,h.incoming _ cross,
      h.far_time _ _ cross (N+1)] with i v t endpoints far
    simp only [ite_true,mem_lineAt,Live]
    exact ⟨⟨v.1,⟨by omega,by omega⟩,v.2⟩,by omega⟩

include h in
theorem columnCap : ColumnCap x (cap R k 2 D L) := by
  intro col b s marked
  let N := s.sup id
  have all := eventually_all.mpr (fun j : s =>
    h.common_cut col b N j.val (Finset.le_sup (f:=id) j.property)
      (marked j j.property).1 (marked j j.property).2)
  obtain ⟨i,good⟩ := all.exists
  refine le_trans ?_ ((A (h.n i)).cap_at
    (if b then h.time i 1 else h.time i 1+N+1) col (axis col (h.state i 1).pos))
  apply card_le_card_of_injOn (fun j => h.vert i (tick^j))
    (fun j hj => (good ⟨j,hj⟩).1)
  intro j hj m hm e
  have a := (good ⟨j,hj⟩).2
  have c := (good ⟨m,hm⟩).2
  change h.vert i (tick^j) = h.vert i (tick^m) at e
  rw [e] at a
  exact Nat.add_left_cancel (Nat.add_right_cancel (a.symm.trans c))

end Langton.F63.B91.Replay
