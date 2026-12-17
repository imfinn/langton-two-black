import Langton.B92Outer
import Langton.K4Cost

/-! # Exact surviving versions on a stationary replay

The opening mask is an actual union of unspent donor masks. The equations
use the next-read law of the replay, allowing payment and later reauthorship
at the same physical site. The cut bound below is simultaneous over any
finite sample with a common separating cut, including cuts between roles.
-/

namespace Langton.F63.B92.Replay
open Filter Finset
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

def foot (i : h.Role) (z : Point) : Prop :=
  ∃ w : Word, h.role w = i ∧ pos x w = z

def payment (i j : h.Role) (z : Point) : Prop :=
  i < j ∧ ∃ w : Word, h.role w = i ∧ h.role (w*star) = j ∧ pos x w = z

def buys (i j : h.Role) : Prop := ∃ z, h.payment i j z

def endsOn (i : h.Role) (z : Point) : Prop := ∃ j, h.payment i j z

/-- Terminal writes still held immediately before j, including later payments. -/
def held (i j : h.Role) (z : Point) : Prop := ∃ b, j ≤ b ∧ h.payment i b z

/-- Only donors making some actual payment to j are used. -/
def entry (j : h.Role) (z : Point) : Prop := ∃ i, h.buys i j ∧ h.held i j z

theorem buys_lt {i j : h.Role} (e : h.buys i j) : i < j := e.choose_spec.1

private theorem untouched {u v : Word} (l : h.Before u v) (r : h.Before v (u*star)) :
    pos x v ≠ pos x u := by
  intro eq
  obtain ⟨i,a,b,c,d,f,g⟩ :=
    (l.and (r.and ((h.endpoints u).and ((h.at_vertex u).and
      ((h.position v).and (h.position u)))))).exists
  have val := (A (h.n i)).sound _ d.1
  have := val.order
  exact val.unused (h.time i v) (by omega) (by omega)
    (show (h.state i v).pos = _ by rw [f,eq,←g,d.2])

theorem no_intervention {i j a : h.Role} {z : Point} (e : h.payment i j z)
    (ia : i < a) (aj : a < j) : ¬ h.foot a z := by
  obtain ⟨_,w,u,v,rfl⟩ := e
  rintro ⟨t,r,s⟩
  exact h.untouched (h.before ((u.trans_lt ia).trans_eq r.symm))
    (h.before ((r.trans_lt aj).trans_eq v.symm)) s

theorem payment_foot {i j : h.Role} {z : Point} (e : h.payment i j z) : h.foot j z := by
  obtain ⟨_,w,_,v,rfl⟩ := e
  exact ⟨w*star,v,h.mate_pos w⟩

/-- Subtract just the supports of earlier actual buyers. -/
theorem held_iff (i j : h.Role) (z : Point) :
    h.held i j z ↔ h.endsOn i z ∧ ∀ b, h.buys i b → b < j → ¬ h.foot b z := by
  constructor
  · rintro ⟨c,jc,e⟩
    exact ⟨⟨c,e⟩,fun _ f bj => h.no_intervention e (h.buys_lt f) (bj.trans_le jc)⟩
  · rintro ⟨⟨c,e⟩,f⟩
    exact ⟨c,le_of_not_gt (fun lt => f c ⟨z,e⟩ lt (h.payment_foot e)),e⟩

theorem payment_iff {i j : h.Role} (lt : i < j) (z : Point) :
    h.payment i j z ↔ h.held i j z ∧ h.foot j z := by
  constructor
  · exact fun e => ⟨⟨j,le_rfl,e⟩,h.payment_foot e⟩
  · rintro ⟨⟨b,jb,e⟩,a⟩
    rcases jb.eq_or_lt with rfl|l
    · exact e
    · exact (h.no_intervention e lt l a).elim

theorem entry_iff {j : h.Role} {z : Point} (use : h.foot j z) :
    h.entry j z ↔ ∃ i, h.payment i j z := by
  constructor
  · rintro ⟨i,ij,r⟩
    exact ⟨i,(h.payment_iff (h.buys_lt ij) z).mpr ⟨r,use⟩⟩
  · rintro ⟨i,e⟩
    exact ⟨i,⟨z,e⟩,j,le_rfl,e⟩

private theorem same_time {u v : Word} (eq : h.role u = h.role v) :
    ∃ t : ℤ, (∀ᶠ i in atTop, (h.time i v : ℤ) = h.time i u + t) ∧
      pos x v = pos x (u*tick^t) := by
  obtain ⟨t,lag⟩ := (h.same_iff _ _).mp ((h.same _ _).mp eq)
  obtain ⟨i,b,c,d,f⟩ := (lag.and ((h.ztime u t).and ((h.position v).and
    (h.position (u*tick^t))))).exists
  have tie : h.time i v = h.time i (u*tick^t) := by omega
  unfold state at d
  rw [tie,f] at d
  exact ⟨t,lag,(add_right_cancel d).symm⟩

/-- On every first visit the opening field gives exactly the actual color. -/
theorem entry_color (w : Word)
    (first : ∀ t : ℤ, t < 0 → pos x (w*tick^t) ≠ pos x w) :
    h.entry (h.role w) (pos x w) ↔ x (w,.black) = true := by
  rw [h.entry_iff ⟨w,rfl,rfl⟩]
  constructor
  · rintro ⟨i,lt,v,a,b,e⟩
    obtain ⟨t,lag,site⟩ := h.same_time b.symm
    have nt : 0 ≤ t :=
      le_of_not_gt fun l => first t l (site.symm.trans ((h.mate_pos v).trans e))
    have notpos : ¬ 0 < t := by
      intro tp
      apply h.untouched (h.before (a.trans_lt lt)) _ e.symm
      exact lag.mono (fun _ l => by omega)
    have ev : ∀ᶠ n in atTop, h.time n (v*star) = h.time n w :=
      lag.mono (fun _ l => by omega)
    obtain ⟨n,bw,bv,tie⟩ := ((h.color w).and ((h.color (v*star)).and ev)).exists
    rw [h.mate_color,h.white _ ((h.less _ _).mp ((a.trans_lt lt).trans_eq b.symm)),tie] at bv
    exact bw.symm.trans bv
  · intro black
    have b : h.role (w*star) < h.role w := by
      by_contra! bad
      rcases bad.eq_or_lt with eq|lt
      · obtain ⟨t,lag,site⟩ := h.same_time eq
        obtain ⟨n,f,g,a,c⟩ :=
          (lag.and ((h.endpoints w).and ((h.at_vertex w).and (h.color w)))).exists
        have val := (A (h.n n)).sound _ a.1
        have := val.order
        rcases g with g|g
        · have := (val.writer _ g.1).2
          rw [c,black] at this
          contradiction
        · exact first t (by omega) (site.symm.trans (h.mate_pos w))
      · rw [h.white _ ((h.less _ _).mp lt)] at black
        contradiction
    exact ⟨_,b,w*star,rfl,h.double w,h.mate_pos w⟩

/-- On a last visit, writing Black is equivalent to an actual outgoing payment. -/
theorem endsOn_color (w : Word)
    (last : ∀ t : ℤ, 0 < t → pos x (w*tick^t) ≠ pos x w) :
    h.endsOn (h.role w) (pos x w) ↔ x (w,.black) = false := by
  constructor
  · rintro ⟨j,lt,v,a,b,e⟩
    obtain ⟨t,lag,site⟩ := h.same_time a.symm
    have np : t ≤ 0 := le_of_not_gt fun p => last t p (site.symm.trans e)
    have nn : ¬ t < 0 := by
      intro tn
      apply h.untouched _ (h.before (lt.trans_eq b.symm)) e.symm
      exact lag.mono (fun _ l => by omega)
    obtain ⟨n,bw,bv,l⟩ := ((h.color w).and ((h.color v).and lag)).exists
    have tie : h.time n v = h.time n w := by omega
    rw [tie,h.white _ ((h.less _ _).mp ((a.trans_lt lt).trans_eq b.symm))] at bv
    exact bw.symm.trans bv
  · intro white
    have b : h.role w < h.role (w*star) := by
      by_contra! bad
      rcases bad.eq_or_lt with eq|lt
      · obtain ⟨t,lag,site⟩ := h.same_time eq.symm
        obtain ⟨n,f,g,a,c⟩ :=
          (lag.and ((h.endpoints w).and ((h.at_vertex w).and (h.color w)))).exists
        have val := (A (h.n n)).sound _ a.1
        have := val.order
        rcases g with g|g
        · exact last t (by omega) (site.symm.trans (h.mate_pos w))
        · have := (val.eraser _ g.1 (h.idx n w).isLt).2
          rw [c,white] at this
          contradiction
      · have := h.mate_color w
        rw [h.white _ ((h.less _ _).mp (lt.trans_eq (h.double w).symm)),white] at this
        contradiction
    exact ⟨_,b,w,rfl,rfl,rfl⟩

end Langton.F63.B92.Replay

namespace Langton.F63.B92.Replay
open Filter Finset
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

/-- Any finite list of distinct donors whose versions are simultaneously
alive and whose sites lie in M consecutive columns. The separating time
is chosen *after* replaying the entire list in one genuine observation. -/
theorem slab_bound {n M : ℕ} (w : Fin n → Word)
    (inj : Function.Injective (fun i => h.role (w i)))
    (sep : ∀ i j, h.role (w i) < h.role (w j*star))
    (window : ∀ i, 0 ≤ (pos x (w i)).1 ∧ (pos x (w i)).1 < M) :
    n ≤ cap R k 2 D L * M := by
  classical
  rcases n with _|l
  · exact Nat.zero_le _
  let f (i : Fin (l+1)) := (pos x (w i)).1.toNat
  have records (i : Fin (l+1)) : ∀ᶠ t in atTop,
      h.vert t (w i) ∈ (A (h.n t)).S ∧
      (h.vert t (w i)).w = h.time t (w i)+1 ∧
      (h.vert t (w i)).r = h.time t (w i*star)+1 ∧
      (h.vert t (w i)).site.1 = f i + (h.state t 1).pos.1 := by
    filter_upwards [h.at_vertex (w i),h.outgoing _ ((h.less _ _).mp (sep i i)),
      h.position (w i)] with t a b c
    refine ⟨a.1,b.1,b.2,?_⟩
    rw [←a.2,c,Prod.fst_add,Int.toNat_of_nonneg (window i).1]
  have distinct (i j : Fin (l+1)) :
      ∀ᶠ t in atTop, h.time t (w i) = h.time t (w j) → i = j := by
    rcases lt_trichotomy (h.role (w i)) (h.role (w j)) with a|a|a
    · exact (h.before a).mono (fun _ lt eq => (lt.ne eq).elim)
    · exact Eventually.of_forall (fun _ _ => inj a)
    · exact (h.before a).mono (fun _ lt eq => (lt.ne eq.symm).elim)
  obtain ⟨t,rec',distinct',sp⟩ := ((eventually_all.mpr records).and
    ((eventually_all.mpr fun i => eventually_all.mpr (distinct i)).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => h.before (sep i j)))).exists
  obtain ⟨a,_,maximal⟩ := Finset.exists_max_image univ
    (fun i => h.time t (w i)) (Finset.univ_nonempty)
  rw [← Fintype.card_fin (l+1),← card_univ,← card_range M]
  apply card_le_mul_card_image_of_maps_to (f:=f)
  · intro i _
    have := window i
    exact mem_range.mpr (by unfold f; omega)
  intro col _
  apply le_trans _ ((A (h.n t)).cap_at (h.time t (w a)+1) true (col + (h.state t 1).pos.1))
  apply card_le_card_of_injOn (fun i => h.vert t (w i))
  · intro i m
    obtain ⟨mem,u,v,s⟩ := rec' i
    refine mem_lineAt.mpr ⟨mem,⟨?_,?_⟩,?_⟩
    · rw [u]; exact Nat.succ_le_succ (maximal i (mem_univ _))
    · rw [v]; exact Nat.succ_lt_succ (sp a i)
    · rw [(mem_filter.mp m).2] at s
      exact s
  · intro i _ j _ eq
    apply distinct' i j
    exact Nat.add_right_cancel ((rec' i).2.1.symm.trans
      ((congrArg V.w eq).trans (rec' j).2.1))

/-- Distinct simultaneous donors can be counted using unspent residues.
Their final receipts may be on even later roles. -/
theorem held_bound {n M : ℕ} (a b : Fin n → h.Role) (inj : Function.Injective a)
    (sep : ∀ i j, a i < b j)
    (window : ∀ i, ∃ z, h.held (a i) (b i) z ∧ 0 ≤ z.1 ∧ z.1 < M) :
    n ≤ cap R k 2 D L * M := by
  have ex (i) : ∃ w : Word, h.role w = a i ∧ b i ≤ h.role (w*star) ∧
      0 ≤ (pos x w).1 ∧ (pos x w).1 < M := by
    obtain ⟨_,⟨_,le,_,w,r,u,rfl⟩,lo,hi⟩ := window i
    exact ⟨w,r,le.trans_eq u.symm,lo,hi⟩
  choose w f using ex
  apply h.slab_bound w
  · intro i j eq
    exact inj ((f i).1.symm.trans (eq.trans (f j).1))
  · intro i j
    exact ((f i).1.trans_lt (sep i j)).trans_le (f j).2.1
  · exact fun i => (f i).2.2

end Langton.F63.B92.Replay
