import Langton.B92Outer

/-!
# Two ranks and a simultaneous line cap

Every enclosing family can be widened to one on the root column.
At rank zero, take any external contact of the writer on that column.
At rank one, take any external contact of the reader. Priority forces
the new interval to contain the old one, including in the shared-end
cases. A finite selection of these wider intervals then violates the
recording cap at a single date.
-/
namespace Langton.F63.B92
open Filter Finset MeasureTheory

namespace Replay

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

/-- A finite set of distinct donor roles sending across the root on its
column is bounded by the physical recording cap, for arbitrary ranks. -/
theorem root_column_bound {ι : Type} [Fintype ι] (w : ι → Word)
    (inj : Function.Injective (fun i => h.role (w i)))
    (span : ∀ i, h.role (w i) < h.role 1 ∧ h.role 1 < h.role (w i*star))
    (col : ∀ i, (pos x (w i)).1 = 0) :
    Fintype.card ι ≤ cap R k 2 D L := by
  classical
  have in_line (j : ι) : ∀ᶠ i in atTop,
      h.vert i (w j) ∈ lineAt (A (h.n i)).S (h.time i 1) true (h.state i 1).pos.1 ∧
      (h.vert i (w j)).w = h.time i (w j) + 1 := by
    obtain ⟨l,r⟩ := span j
    filter_upwards [h.before l,h.before r,h.outgoing _ ((h.less _ _).mp (l.trans r)),
      h.at_vertex (w j),h.position (w j)] with i b a e v ps
    refine ⟨mem_lineAt.mpr ⟨v.1,⟨by omega,by omega⟩,?_⟩,e.1⟩
    rw [← v.2,ps]
    simp [axis,col]
  have distinct (j m : ι) :
      ∀ᶠ i in atTop, h.time i (w j) = h.time i (w m) → j = m := by
    rcases lt_trichotomy (h.role (w j)) (h.role (w m)) with a|a|a
    · exact (h.before a).mono (fun _ lt eq => (lt.ne eq).elim)
    · exact Eventually.of_forall fun _ _ => inj a
    · exact (h.before a).mono (fun _ lt eq => (lt.ne eq.symm).elim)
  obtain ⟨i,mem,diff⟩ := ((eventually_all.mpr in_line).and
    (eventually_all.mpr fun j => eventually_all.mpr (distinct j))).exists
  rw [← card_univ]
  refine le_trans ?_ ((A (h.n i)).cap_at (h.time i 1) true (h.state i 1).pos.1)
  apply card_le_card_of_injOn (fun j => h.vert i (w j)) (fun j _ => (mem j).1)
  intro j _ m _ e
  apply diff j m
  exact Nat.add_right_cancel ((mem j).2.symm.trans ((congrArg V.w e).trans (mem m).2))

/-- In particular no such donors can occur arbitrarily far to the left. -/
theorem root_column_not_coinitial
    (unbounded : ∀ a : h.Role, ∃ v, h.role v < a ∧
      h.role v < h.role 1 ∧ h.role 1 < h.role (v*star) ∧ (pos x v).1 = 0) : False := by
  choose f hf using unbounded
  let s : ℕ → Word := Nat.rec (f (h.role 1)) (fun _ w => f (h.role w))
  have dec : StrictAnti (fun i => h.role (s i)) :=
    strictAnti_nat_of_succ_lt (fun i => (hf (h.role (s i))).1)
  have ok (i : ℕ) : h.role (s i) < h.role 1 ∧ h.role 1 < h.role (s i*star) ∧
      (pos x (s i)).1 = 0 := by
    cases i with
    | zero => exact (hf (h.role 1)).2
    | succ i => exact (hf (h.role (s i))).2
  have bad := h.root_column_bound (fun i : Fin (cap R k 2 D L + 1) => s i)
    (fun _ _ e => Fin.ext (dec.injective e))
    (fun i => ⟨(ok i).1,(ok i).2.1⟩) (fun i => (ok i).2.2)
  rw [Fintype.card_fin] at bad
  exact Nat.not_succ_le_self _ bad

section Two
variable {B : ℕ → Recording R 2 D L} (g : Replay B x)

/-- For two ranks, an inter-role version has a simultaneous enclosing
version at every column. Both calls belong to the actual matched graph. -/
theorem widen_two (p : g.Priority) (esc : Escapes x)
    (w : Word) (out : g.role w < g.role (w*star)) (z : ℤ) :
    ∃ v, g.role v ≤ g.role w ∧ g.role (w*star) ≤ g.role (v*star) ∧
      (pos x v).1 = z := by
  obtain ⟨q,small,rk⟩ := g.rank_exists w
  rcases eq_or_ne q 0 with low|high
  · obtain ⟨v,a,b,c⟩ := g.touches esc (g.role w) z
    rcases lt_or_gt_of_ne c with prev|next
    · obtain ⟨j,_,r⟩ := g.rank_exists (v*star)
      have e := (g.double v).trans a
      have := p (v*star) w j q r rk prev.le e.ge (e.le.trans out.le)
        (prev.trans_eq e.symm) out (.inl prev)
      omega
    · refine ⟨v,a.le,?_,b⟩
      by_contra! earlier
      obtain ⟨j,_,r⟩ := g.rank_exists v
      have := p v w j q r rk a.le next.le earlier.le (a.trans_lt next) out (.inr earlier)
      omega
  · obtain ⟨v,a,b,c⟩ := g.touches esc (g.role (w*star)) z
    rcases lt_or_gt_of_ne c with prev|next
    · have e := (g.double v).trans a
      refine ⟨v*star,?_,e.ge,(g.mate_pos v).symm ▸ b⟩
      by_contra! later
      obtain ⟨j,lt,r⟩ := g.rank_exists (v*star)
      have := p w (v*star) q j rk r later.le prev.le e.ge out (prev.trans_eq e.symm)
        (.inl later)
      omega
    · obtain ⟨j,lt,r⟩ := g.rank_exists v
      have := p w v q j rk r (out.le.trans a.ge) a.le next.le out (a.trans_lt next) (.inr next)
      omega

/-- Two-rank impossibility for a stationary replay with finite intervals. -/
theorem two_impossible [LocallyFiniteOrder g.Role] (p : g.Priority)
    (esc : Escapes x) (recurs : Recurs x) : False := by
  have edge (w : Word) (ne : g.role w ≠ g.role (w*star)) (N : ℕ) :
      ∃ i : ℕ, N ≤ i ∧ g.role (w*tick^i*star) = g.role (w*star) := by
    obtain ⟨j,_,a⟩ := g.rank_exists w
    obtain ⟨i,b,c,_⟩ := (g.repeat_rank recurs w ne j a N).1
    exact ⟨i,b,c⟩
  obtain ⟨b,hb,fq⟩ := g.common_sign esc g.marks edge
  apply g.root_column_not_coinitial
  intro a
  obtain ⟨w,l,r,_⟩ := g.outer_zero p (by omega : b ≠ 0) fq (min a (g.role 1)) (g.role 1) 0
  have earlier := l.trans_le (min_le_right _ _)
  obtain ⟨v,u,t,z⟩ := g.widen_two p esc w (earlier.trans r) 0
  exact ⟨v,u.trans_lt (l.trans_le (min_le_left _ _)),u.trans_lt earlier,r.trans_le t,z⟩

end Two
end Replay

/-- No increasingly sparse two-rank sequence satisfies a fixed line cap. -/
theorem no_sparse_two {R D L : ℕ} (A : ℕ → Recording R 2 D L) : ¬ Sparse A := by
  intro sp
  obtain ⟨μ,_,prob,_,_,_,typical⟩ := stationary_graph A sp
  letI : IsProbabilityMeasure μ := prob
  obtain ⟨x,h,_,fin,p,esc,recurs⟩ := typical.exists
  letI : LocallyFiniteOrder h.Role := LocallyFiniteOrder.ofFiniteIcc fin
  exact h.two_impossible p esc recurs

end Langton.F63.B92
