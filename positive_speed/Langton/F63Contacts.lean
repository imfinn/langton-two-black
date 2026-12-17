import Langton.F63Lines
import Langton.F63Extrema

/-!
# B91 §3. A role has external mates in every strictly crossed column

Use a segment of an ordinary history that represents all contacts of
the role in the specified column. At each changed site, cancellation of
signed paint by internal mate pairs is impossible. The strict crossing
gives *two* such sites.
-/

namespace Langton.F63
open Finset

variable {α : Type*}

/-- Only the calls of the given column must be represented. The enumeration
includes every contact of this role in that column, exactly once. -/
structure ColumnTrace (c : Calls α) (role : α → ℤ) (r x : ℤ)
    (s : State) (T : ℕ) (f : ℕ → α) : Prop where
  matchCall : ∀ t < T, (run s t).pos.1 = x →
    role (f t) = r ∧ c.pos (f t) = (run s t).pos ∧ c.color (f t) = read s t
  injective : ∀ t < T, (run s t).pos.1 = x →
    ∀ u < T, (run s u).pos.1 = x → f t = f u → t = u
  onto : ∀ i, role i = r → (c.pos i).1 = x →
    ∃ t < T, (run s t).pos.1 = x ∧ f t = i

def signOfRead (b : Bool) : ℤ := if b then -1 else 1

/-- White contributes +1, Black contributes -1, at the specified site. -/
theorem site_paint_balance (s : State) (T : ℕ) (p : Point) :
    (∑ t ∈ (range T).filter (fun t => (run s t).pos = p), signOfRead (read s t)) =
      LinePaint.bit ((run s T).board p) - LinePaint.bit (s.board p) := by
  rw [sum_filter]
  induction T with
  | zero => simp [run]
  | succ t ih =>
    rw [sum_range_succ,ih,run]
    by_cases e : (run s t).pos = p
    · subst p
      unfold read
      cases h : (run s t).board (run s t).pos <;>
        simp [step,LinePaint.bit,signOfRead,h] <;> omega
    · simp [step,e,Ne.symm e]

/-- A changed site cannot have all its contacts paired within this role. -/
theorem ColumnTrace.external_at {c : Calls α} {role : α → ℤ} {r x y : ℤ}
    {s : State} {T : ℕ} {f : ℕ → α} (tr : ColumnTrace c role r x s T f)
    (inv : Function.Involutive c.mate)
    (change : (run s T).board (x,y) ≠ s.board (x,y)) :
    ∃ i, role i = r ∧ c.pos i = (x,y) ∧ role (c.mate i) ≠ r := by
  classical
  by_contra! closed
  let D := (range T).filter (fun t => (run s t).pos = (x,y))
  let U := D.image f
  have hit (t : ℕ) (ht : t ∈ D) : t < T ∧ (run s t).pos.1 = x ∧ (run s t).pos = (x,y) := by
    obtain ⟨l,e⟩ := mem_filter.mp ht
    exact ⟨mem_range.mp l,congrArg Prod.fst e,e⟩
  have mate (i : α) (hi : i ∈ U) : c.mate i ∈ U := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    obtain ⟨l,e,p⟩ := hit t ht
    obtain ⟨a,b,_⟩ := tr.matchCall t l e
    have pos := b.trans p
    have mp := (c.mate_pos _).trans pos
    obtain ⟨u,lu,ex,eq⟩ := tr.onto _ (closed _ a pos) (congrArg Prod.fst mp)
    have hu := (tr.matchCall u lu ex).2.1
    rw [eq] at hu
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr lu,hu.symm.trans mp⟩,eq⟩
  have zero : (∑ i ∈ U, signOfRead (c.color i)) = 0 := by
    refine sum_involution (fun i _ => c.mate i) ?_ ?_ mate (fun i _ => inv i)
    · intro i _
      rw [c.mate_color]
      cases c.color i <;> decide
    · intro i _ _ eq
      change c.mate i = i at eq
      have ne := c.mate_color i
      rw [eq] at ne
      cases e : c.color i <;> simp [e] at ne
  have inj (t : ℕ) (ht : t ∈ D) (u : ℕ) (hu : u ∈ D) (eq : f t = f u) : t = u :=
    tr.injective t (hit t ht).1 (hit t ht).2.1 u (hit u hu).1 (hit u hu).2.1 eq
  have bal : LinePaint.bit ((run s T).board (x,y)) - LinePaint.bit (s.board (x,y)) = 0 := by
    rw [← site_paint_balance,← zero]
    unfold U
    rw [sum_image inj]
    refine sum_congr rfl (fun t ht => ?_)
    rw [(tr.matchCall t (hit t ht).1 (hit t ht).2.1).2.2]
  cases e : (run s T).board (x,y) <;> cases a : s.board (x,y) <;>
    simp [LinePaint.bit,e,a] at change bal

theorem external_column_pair (c : Calls α) (role : α → ℤ) (r x : ℤ)
    (inv : Function.Involutive c.mate) {s : State} {T : ℕ}
    (cross : LinePaint.separates x s.pos.1 (run s T).pos.1)
    (f : ℕ → α) (tr : ColumnTrace c role r x s T f) :
    ∃ i j, role i = r ∧ (c.pos i).1 = x ∧ role (c.mate i) ≠ r ∧
      role j = r ∧ (c.pos j).1 = x ∧ role (c.mate j) ≠ r ∧ (c.pos i).2 ≠ (c.pos j).2 := by
  obtain ⟨y,z,ne,hy,hz⟩ := LinePaint.two_column_changes x s T cross
  obtain ⟨i,ri,pi,mi⟩ := tr.external_at inv hy
  obtain ⟨j,rj,pj,mj⟩ := tr.external_at inv hz
  exact ⟨i,j,ri,congrArg Prod.fst pi,mi,rj,congrArg Prod.fst pj,mj,by rw [pi,pj]; exact ne⟩

theorem external_column (c : Calls α) (role : α → ℤ) (x : ℤ)
    (inv : Function.Involutive c.mate) {s : State} {T : ℕ}
    (cross : LinePaint.separates x s.pos.1 (run s T).pos.1)
    (f : ℕ → α) (tr : ColumnTrace c role 0 x s T f) :
    ∃ i, role i = 0 ∧ (c.pos i).1 = x ∧ role (c.mate i) ≠ 0 := by
  obtain ⟨i,_,r,p,m,_⟩ := external_column_pair c role 0 x inv cross f tr
  exact ⟨i,r,p,m⟩

end Langton.F63
