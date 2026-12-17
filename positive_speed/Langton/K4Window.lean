import Langton.K4Seam
import Langton.K4Bound

/-! # Bounded spatial periods from seams in arbitrarily early columns

Columns are sampled at the spacing of the supplied period. This avoids
a separate modular label. A finite obstruction argument then globalizes
one of the candidate periods without estimating a calendar time gap. -/
namespace Langton.F63.B92.Replay
open K4
open scoped Classical
noncomputable section

def orient (b : Bool) (z : Point) := if b then z else -z

theorem east_orient (b : Bool) (z : Point) : east b (orient b z) = z.1 := by
  cases b <;> simp [east,orient]

theorem PeriodicSet.flip {s : Point → Prop} {v : Point} (per : PeriodicSet s v) :
    PeriodicSet s (-v) := by
  intro z
  simpa using (per (z + -v)).symm

theorem PeriodicSet.oriented {s : Point → Prop} {v : Point} (b : Bool) :
    PeriodicSet s (orient b v) ↔ PeriodicSet s v := by
  cases b
  · simp only [orient,Bool.false_eq_true,ite_false]
    exact ⟨fun p => by simpa using p.flip,fun p => p.flip⟩
  · exact Iff.rfl

theorem global_period (b : Bool) (v : Point) (B : ℕ) (f g : Point → Prop)
    (window : ∀ l : ℤ, ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ∀ z : Point, l ≤ east b z →
      (f z ↔ f (z + orient b (m • v))) ∧ (g z ↔ g (z + orient b (m • v)))) :
    ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ PeriodicSet f (m • v) ∧ PeriodicSet g (m • v) := by
  by_contra bad
  have fails (i : Fin B) : ∃ z : Point,
      ¬ ((f z ↔ f (z + orient b ((i.val+1) • v))) ∧
         (g z ↔ g (z + orient b ((i.val+1) • v)))) := by
    by_contra! all
    apply bad
    refine ⟨i.val+1,Nat.succ_pos _,i.isLt,(PeriodicSet.oriented b).mp ?_,
      (PeriodicSet.oriented b).mp ?_⟩
    · intro z; exact (all z).1
    · intro z; exact (all z).2
  choose z hz using fails
  obtain ⟨l,lo⟩ := (Set.finite_range fun i => east b (z i)).bddBelow
  obtain ⟨m,pm,mb,yes⟩ := window l
  let i : Fin B := ⟨m-1,by omega⟩
  have ok := yes (z i) (lo (Set.mem_range_self i))
  apply hz i
  rw [show i.val+1=m by simp [i,Nat.sub_add_cancel pm]]
  exact ok

variable {x : Film} {w : Word} {b : Bool} {v : Point}
def labelCount (M W : ℕ) := Fintype.card (Label M W)

theorem find_seams (vx : 0 < v.1) (M W P : ℕ) (pp : 0 < P)
    (dates : ∀ c, Dates x w b c) (l : ℤ) :
    ∃ (c d : ℤ) (m : ℕ), 0 < m ∧ m ≤ labelCount M W * P ∧ P ∣ m ∧
      c ≤ l ∧ c + east b (orient b (m • v)) = d ∧
      (dates c).label v M W = (dates d).label v M W := by
  let N := labelCount M W
  let col (i : Fin (N+1)) := l + ((i.val:ℤ)-N) * P * v.1
  let key (i : Fin (N+1)) := (dates (col i)).label v M W
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key (by simp [N,labelCount])
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : Fin (N+1), i < j ∧ key i = key j :=
    (lt_or_gt_of_ne ne).elim (fun l => ⟨i,j,l,eq⟩) fun l => ⟨j,i,l,eq.symm⟩
  have lt' : i.val < j.val := lt
  refine ⟨col i,col j,(j.val-i.val)*P,mul_pos (by omega) pp,
    Nat.mul_le_mul_right P (by change j.val-i.val ≤ N; omega),dvd_mul_left _ _,?_,?_,eq⟩
  · have hi : (i.val:ℤ)-N ≤ 0 := by omega
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hi (by positivity)) vx.le)
  · rw [east_orient,Prod.smul_fst,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sub lt'.le]
    unfold col
    ring

end
end Langton.F63.B92.Replay
