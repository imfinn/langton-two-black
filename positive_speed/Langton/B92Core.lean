import Langton.B91

/-! # B92. Matched observations with a general line cap

This is the cap-only version of the B91 recording, replay, position and
chronology lemmas. The original interface hard-wired the absence of nested
pairs into every sample. We reuse the same tests and ambient probability
space and specialize the proofs below to samples without that field.
-/
namespace Langton.F63.B92
open Finset

export Langton.F63.B91 (Word tick star Test Index Film rebase rebase_cont rebase_mul rebase_one shift
  Far Same pos External Span SpanMark ColumnCap Escapes Recurs ae_recurs freq compact_law
  opposite_ends finite_closed)

-- D and L here only parametrize the occupancy cap. The final reduction
-- chooses L large enough for arbitrary depth. There is no pair exclusion.

structure Recording (R k D L : ℕ) where
  c : State
  T : ℕ
  S : Finset V
  ρ : V → ℕ
  sound : Sound c T S
  full : ∀ I ∈ S, Full T I
  ranked : Ranked S R k ρ
  cap_at : ∀ t col z, (lineAt S t col z).card ≤ cap R k 2 D L

variable {R k D L : ℕ} {α : Type*}

def Sparse (A : ℕ → Recording R k D L) :=
  ∀ n, n * ((holes (A n).S (A n).T).card + 1) < (A n).T

namespace Recording

noncomputable section
open Classical

variable (A : Recording R k D L)

def vertex (i : Fin A.T) : V :=
  if h : Has A.S i then h.choose else ⟨0,0,0⟩

theorem chosen (i : Fin A.T) (h : Has A.S i) :
    A.vertex i ∈ A.S ∧ EndAt (A.vertex i) i := by
  rw [vertex,dif_pos h]
  exact h.choose_spec

theorem unique {i : Fin A.T} {I : V} (m : I ∈ A.S) (e : EndAt I i) : A.vertex i = I := by
  obtain ⟨p,q⟩ := A.chosen i ⟨I,m,e⟩
  exact end_unique (A.sound _ p) (A.sound I m) i.isLt q e

def partner (i : Fin A.T) : Fin A.T :=
  if h : Has A.S i then
    let I := A.vertex i
    have val : I ∈ A.S := (A.chosen i h).1
    have vf := A.full I val
    have := (A.sound I val).order
    if I.w = i.val+1 then ⟨I.r-1,by unfold Full at vf;omega⟩
    else ⟨I.w-1,by unfold Full at vf;omega⟩
  else i

theorem ends (i : Fin A.T) (h : Has A.S i) :
    let I := A.vertex i
    (I.w = i.val+1 ∧ I.r = (A.partner i).val+1) ∨
    (I.r = i.val+1 ∧ I.w = (A.partner i).val+1) := by
  obtain ⟨m,e⟩ := A.chosen i h
  have := (A.full _ m).1
  have := (A.sound _ m).order
  unfold EndAt at e
  simp only [partner,dif_pos h]
  split <;> simp only <;> omega

theorem partner_spec (i : Fin A.T) (h : Has A.S i) :
    Has A.S (A.partner i) ∧ A.vertex (A.partner i) = A.vertex i := by
  have e : EndAt (A.vertex i) (A.partner i) := (A.ends i h).elim
    (fun a => .inr a.2) (fun a => .inl a.2)
  have m := (A.chosen i h).1
  exact ⟨⟨_,m,e⟩,A.unique m e⟩

theorem partner_involutive : Function.Involutive A.partner := by
  intro i
  by_cases h : Has A.S i
  · obtain ⟨h',e⟩ := A.partner_spec i h
    have b := A.ends (A.partner i) h'
    dsimp only at b
    rw [e] at b
    have a := A.ends i h
    have := (A.sound _ (A.chosen i h).1).order
    exact Fin.ext (by omega)
  · have eq : A.partner i = i := by simp [partner,h]
    rw [eq,eq]

def pairPerm : Equiv.Perm (Fin A.T) :=
  ⟨A.partner,A.partner,A.partner_involutive,A.partner_involutive⟩

def generators (b : Bool) : Equiv.Perm (Fin A.T) :=
  if b then A.pairPerm else (finRotate A.T)⁻¹

def move (w : Word) : Equiv.Perm (Fin A.T) := FreeGroup.lift A.generators w⁻¹

@[simp] theorem move_one (i : Fin A.T) : A.move 1 i = i := by simp [move]
theorem move_mul (u v : Word) (i : Fin A.T) :
    A.move (u*v) i = A.move v (A.move u i) := by simp [move]
@[simp] theorem move_tick (i : Fin A.T) : A.move tick i = finRotate A.T i := by
  simp [move,tick,FreeGroup.lift.of,generators]
@[simp] theorem move_star (i : Fin A.T) : A.move star i = A.partner i := by
  simp [move,star,FreeGroup.lift.of,generators]; rfl

theorem rotate_val {t : ℕ} (i : Fin t) (h : i.val+1 < t) :
    (finRotate t i).val = i.val+1 := by
  cases t with
  | zero => exact Fin.elim0 i
  | succ t =>
    have ne : i ≠ Fin.last t := by intro e;rw [e,Fin.val_last] at h;omega
    rw [coe_finRotate,if_neg ne]

/-- The selected endpoints are enough to count intervening roles, and
keep the same charge estimate when sampling only part of a recording. -/
def dates : Finset ℕ := (range A.T).filter (Has A.S)

def selectedLine (col : Bool) (I : V) : Finset ℕ :=
  (lineDates A.c A.T col I).filter (Has A.S)

def asks (i : Fin A.T) : Test → Bool
  | .defect => decide (¬ Has A.S i ∨ A.T ≤ i.val + 1)
  | .dir d => decide ((run A.c i).dir = d)
  | .black => read A.c i
  | .rank j => decide (A.ρ (A.vertex i) = j)
  | .gap v m => decide (i.val + m ≤ (A.move v i).val)
  | .atSite v p => decide ((run A.c (A.move v i)).pos - (run A.c i).pos = p)
  | .heavy col N => decide (N ≤ (A.selectedLine col (A.vertex i)).card)

def root (i : Fin A.T) : Film := fun e => A.asks (A.move e.1 i) e.2

theorem action (u : Word) (i : Fin A.T) : A.root (A.move u i) = rebase u (A.root i) := by
  funext ⟨w,t⟩
  simp only [root,rebase,move_mul]

theorem defects :
    (univ.filter fun i : Fin A.T => A.root i (1,.defect) = true).card ≤ (holes A.S A.T).card+1 := by
  apply le_trans _ (card_insert_le (A.T-1) (holes A.S A.T))
  refine card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn)
  intro i j
  have h := (mem_filter.mp j).2
  simp only [root,move_one,asks,decide_eq_true_eq] at h
  rcases h with h|h
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr i.isLt,h⟩)
  · exact mem_insert.mpr (Or.inl (by omega))

end
end Recording
end Langton.F63.B92

/-! ## B91Replay under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter
noncomputable section
open Classical

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

structure Replay (A : ℕ → Recording R k D L) (x : Film) where
  n : ℕ → ℕ
  r : ∀ i, Fin (A (n i)).T
  agrees : ∀ w t, ∀ᶠ i in atTop, (A (n i)).root (r i) (w,t) = x (w,t)
  clean : ∀ w, x (w,.defect) = false
  bounded : ∀ w col, x (w,.black) = false → ∃ N, x (w,.heavy col N) = false

namespace Replay
variable (h : Replay A x)

abbrev idx (i : ℕ) (w : Word) := (A (h.n i)).move w (h.r i)
abbrev time (i : ℕ) (w : Word) := (h.idx i w).val

theorem good (w : Word) :
    ∀ᶠ i in atTop, Has (A (h.n i)).S (h.time i w) ∧ h.time i w + 1 < (A (h.n i)).T := by
  filter_upwards [h.agrees w .defect] with i a
  rw [h.clean] at a
  simpa [Recording.root, Recording.asks, time, idx] using a

theorem tick_time (w : Word) :
    ∀ᶠ i in atTop, h.time i (w*tick) = h.time i w + 1 := by
  filter_upwards [h.good w] with i a
  simp only [time, idx, Recording.move_mul, Recording.move_tick]
  exact Recording.rotate_val _ a.2

theorem star_time (i : ℕ) (w : Word) :
    h.idx i (w*star) = (A (h.n i)).partner (h.idx i w) := by
  simp only [idx, Recording.move_mul, Recording.move_star]

theorem ztime (w : Word) (z : ℤ) :
    ∀ᶠ i in atTop, (h.time i (w*tick^z) : ℤ) = h.time i w + z := by
  induction z using Int.induction_on with
  | hz => simp
  | hp n ih =>
    filter_upwards [ih,h.tick_time (w*tick^(n:ℤ))] with i a b
    rw [zpow_add, zpow_one, ← mul_assoc,b]; omega
  | hn n ih =>
    filter_upwards [ih,h.tick_time (w*tick^(-(n:ℤ)-1))] with i a b
    rw [mul_assoc, ← zpow_add_one, sub_add_cancel] at b
    omega

theorem gap (u v : Word) (m : ℕ) :
    ∀ᶠ i in atTop, (x (u,.gap (u⁻¹*v) m) = true ↔ h.time i u + m ≤ h.time i v) := by
  filter_upwards [h.agrees u (.gap (u⁻¹*v) m)] with i a
  rw [← a]
  simp [Recording.root, Recording.asks, ← Recording.move_mul, time, idx]


theorem far_time (u v : Word) (p : Far x u v) (m : ℕ) :
    ∀ᶠ i in atTop, h.time i u + m ≤ h.time i v :=
  (h.gap u v m).mono fun _ a => a.mp (p m)

private theorem dtime (u v : Word) (p : ¬ Far x u v)
    (b : x (u,.gap (u⁻¹*v) 0) = true) :
    ∃ m : ℕ, ∀ᶠ i in atTop, h.time i v = h.time i u + m := by
  unfold Far at p
  push_neg at p
  let j := Nat.find p
  have nj : x (u,.gap (u⁻¹*v) j) ≠ true := Nat.find_spec p
  have jp : 0 < j := Nat.pos_of_ne_zero (by intro a; rw [a] at nj; contradiction)
  have yes : x (u,.gap (u⁻¹*v) (j-1)) = true :=
    not_not.mp (Nat.find_min p (show j-1 < j by omega))
  refine ⟨j-1,?_⟩
  filter_upwards [h.gap u v (j-1),h.gap u v j] with i a c
  have := a.mp yes
  have := mt c.mpr nj
  omega

theorem same_iff (u v : Word) :
    Same x u v ↔ ∃ z : ℤ, ∀ᶠ i in atTop, (h.time i v : ℤ) = h.time i u + z := by
  constructor
  · rintro ⟨p,q⟩
    by_cases b : x (u,.gap (u⁻¹*v) 0) = true
    · obtain ⟨m,t⟩ := h.dtime u v p b
      exact ⟨m,t.mono fun i e => by omega⟩
    · obtain ⟨i,a,c⟩ := ((h.gap u v 0).and (h.gap v u 0)).exists
      obtain ⟨m,t⟩ := h.dtime v u q (c.mpr (by have := mt a.mpr b;omega))
      exact ⟨-(m:ℤ),t.mono fun i e => by omega⟩
  · rintro ⟨z,t⟩
    constructor <;> intro p
    · obtain ⟨i,a,c⟩ := (t.and (h.far_time _ _ p (z.natAbs+1))).exists
      omega
    · obtain ⟨i,a,c⟩ := (t.and (h.far_time _ _ p (z.natAbs+1))).exists
      omega

end Replay
end
end Langton.F63.B92

/-! ## B91Position under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)

abbrev state (i : ℕ) (w : Word) := run (A (h.n i)).c (h.time i w)
abbrev vert (i : ℕ) (w : Word) := (A (h.n i)).vertex (h.idx i w)

theorem at_vertex (w : Word) :
    ∀ᶠ i in atTop, h.vert i w ∈ (A (h.n i)).S ∧ (h.state i w).pos = (h.vert i w).site := by
  filter_upwards [h.good w] with i a
  obtain ⟨m,e⟩ := (A (h.n i)).chosen _ a.1
  exact ⟨m,(atCall ((A (h.n i)).sound _ m) (h.idx i w).isLt e).1⟩

theorem partner_site (w : Word) :
    ∀ᶠ i in atTop, (h.state i (w*star)).pos = (h.state i w).pos := by
  filter_upwards [h.good w,h.at_vertex w,h.at_vertex (w*star)] with i a b c
  rw [b.2,c.2,vert,h.star_time,((A (h.n i)).partner_spec _ a.1).2]

def hd (x : Film) (w : Word) : Dir :=
  if p : ∃ d, x (w,.dir d) = true then p.choose else .east

theorem direction (w : Word) :
    ∀ᶠ i in atTop, (h.state i w).dir = hd x w := by
  have all := eventually_all.mpr (fun d : Dir => h.agrees w (.dir d))
  have p : ∃ d, x (w,.dir d) = true := by
    obtain ⟨i,b⟩ := all.exists
    refine ⟨(h.state i w).dir,?_⟩
    rw [← b]
    simp [Recording.root,Recording.asks,state,time,idx]
  rw [hd,dif_pos p]
  filter_upwards [h.agrees w (.dir p.choose)] with i a
  rw [p.choose_spec] at a
  simpa [Recording.root,Recording.asks,state,time,idx] using a

theorem step_pos (w : Word) :
    ∀ᶠ i in atTop, (h.state i (w*tick)).pos = (h.state i w).pos + vec (hd x (w*tick)) := by
  filter_upwards [h.direction (w*tick),h.tick_time w] with i a b
  rw [← a]
  unfold state
  rw [b]; rfl

theorem offset (v : Word) : ∀ u : Word, ∃ p : Point, ∀ᶠ i in atTop,
    (h.state i (u*v)).pos = (h.state i u).pos + p := by
  induction v using FreeGroup.induction_on with
  | C1 => exact fun u => ⟨0,by simp⟩
  | Cp b =>
    intro u
    cases b
    · exact ⟨_,h.step_pos u⟩
    · exact ⟨0,by simpa using h.partner_site u⟩
  | Ci b ih =>
    intro u
    obtain ⟨p,e⟩ := ih (u * (FreeGroup.of b)⁻¹)
    refine ⟨-p,?_⟩
    filter_upwards [e] with i a
    change (h.state i (u*(FreeGroup.of b)⁻¹*FreeGroup.of b)).pos = _ at a
    rw [inv_mul_cancel_right] at a
    rw [a,add_neg_cancel_right];rfl
  | Cm v w a b =>
    intro u
    obtain ⟨p,e⟩ := a u
    obtain ⟨q,f⟩ := b (u*v)
    refine ⟨p+q,?_⟩
    filter_upwards [e,f] with i c d
    rw [← mul_assoc,d,c,add_assoc]

theorem query (u v : Word) (p : Point) :
    ∀ᶠ i in atTop, (rebase u x (1,.atSite v p) = true ↔
      (h.state i (u*v)).pos - (h.state i u).pos = p) := by
  filter_upwards [h.agrees u (.atSite v p)] with i a
  simp only [rebase,mul_one,← a,Recording.root,Recording.asks,state,time,idx,
    Recording.move_mul,decide_eq_true_eq]

theorem position' (u v : Word) : ∀ᶠ i in atTop,
    (h.state i (u*v)).pos - (h.state i u).pos = pos (rebase u x) v := by
  obtain ⟨p,e⟩ := h.offset v u
  have ex : ∃ a, rebase u x (1,.atSite v a) = true := by
    obtain ⟨i,b,c⟩ := (e.and (h.query u v p)).exists
    exact ⟨p,c.mpr (by rw [b,add_sub_cancel_left])⟩
  rw [pos,dif_pos ex]
  exact (h.query u v _).mono fun _ a => a.mp ex.choose_spec

theorem position (v : Word) : ∀ᶠ i in atTop,
    (h.state i v).pos = pos x v + (h.state i 1).pos := by
  simpa only [one_mul,rebase_one,sub_eq_iff_eq_add] using h.position' 1 v

include h

theorem recenter (w v : Word) : pos (rebase w x) v = pos x (w*v) - pos x w := by
  obtain ⟨i,a,b,c⟩ := ((h.position' w v).and ((h.position (w*v)).and (h.position w))).exists
  rw [← a,b,c,add_sub_add_right_eq_sub]

theorem at_site (w : Word) (p : Point) : x (1,.atSite w p) = true ↔ pos x w = p := by
  obtain ⟨i,a,b⟩ := ((h.position' 1 w).and (h.query 1 w p)).exists
  rwa [a,rebase_one] at b

theorem pos_one : pos x 1 = 0 := by simpa using h.recenter 1 1

theorem step_eq (w : Word) : pos x (w*tick) = pos x w + vec (hd x (w*tick)) := by
  obtain ⟨i,a,b,c⟩ := ((h.step_pos w).and ((h.position (w*tick)).and (h.position w))).exists
  rw [b,c,add_right_comm (pos x w)] at a
  exact add_right_cancel a

theorem tick_dist (w : Word) (col : Bool) :
    (axis col (pos x (w*tick)) - axis col (pos x w)).natAbs ≤ 1 := by
  rw [h.step_eq]
  cases hd x (w*tick) <;> cases col <;> simp [axis,vec]

end Replay
end
end Langton.F63.B92

/-! ## B91Native under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)


theorem endpoints (w : Word) : ∀ᶠ i in atTop,
    ((h.vert i w).w = h.time i w + 1 ∧ (h.vert i w).r = h.time i (w*star) + 1) ∨
    ((h.vert i w).r = h.time i w + 1 ∧ (h.vert i w).w = h.time i (w*star) + 1) := by
  filter_upwards [h.good w] with i a
  unfold time
  rw [h.star_time]
  exact (A (h.n i)).ends _ a.1

theorem outgoing (w : Word) (e : Far x w (w*star)) :
    ∀ᶠ i in atTop, (h.vert i w).w = h.time i w + 1 ∧ (h.vert i w).r = h.time i (w*star) + 1 := by
  filter_upwards [h.endpoints w,h.far_time _ _ e 1,h.at_vertex w] with i a b c
  have := ((A (h.n i)).sound _ c.1).order
  omega

theorem incoming (w : Word) (e : Far x (w*star) w) :
    ∀ᶠ i in atTop, (h.vert i w).r = h.time i w + 1 ∧ (h.vert i w).w = h.time i (w*star) + 1 := by
  filter_upwards [h.endpoints w,h.far_time _ _ e 1,h.at_vertex w] with i a b c
  have := ((A (h.n i)).sound _ c.1).order
  omega

theorem rank (w : Word) {j : ℕ} (e : x (w,.rank j) = true) :
    ∀ᶠ i in atTop, (A (h.n i)).ρ (h.vert i w) = j := by
  filter_upwards [h.agrees w (.rank j)] with i a
  rw [e] at a
  simpa [Recording.root,Recording.asks,vert,idx] using a

theorem color (w : Word) : ∀ᶠ i in atTop, read (A (h.n i)).c (h.time i w) = x (w,.black) :=
  h.agrees w .black

theorem twice (w : Word) : ∀ i, h.time i (w*star*star) = h.time i w := by
  intro i
  unfold time
  rw [h.star_time,h.star_time,(A (h.n i)).partner_involutive]

include h

theorem rank_exists (w : Word) : ∃ j < k, x (w,.rank j) = true := by
  have all := eventually_all.mpr (fun j : Fin k => h.agrees w (.rank j))
  obtain ⟨i,a,c⟩ := (all.and (h.at_vertex w)).exists
  let j : Fin k := ⟨_,(A (h.n i)).ranked.1 _ c.1⟩
  refine ⟨j,j.isLt,?_⟩
  rw [← a j]
  simp [Recording.root,Recording.asks,j,vert,idx]

theorem mate_pos (w : Word) : pos x (w*star) = pos x w := by
  obtain ⟨i,a,b,c⟩ := ((h.partner_site w).and ((h.position w).and (h.position (w*star)))).exists
  rw [b,c] at a
  exact add_right_cancel a

theorem mate_color (w : Word) : x (w*star,.black) = !(x (w,.black)) := by
  obtain ⟨i,a,b,c,d⟩ := ((h.endpoints w).and ((h.at_vertex w).and
    ((h.color w).and (h.color (w*star))))).exists
  have v := (A (h.n i)).sound _ b.1
  rw [← c,← d]
  rcases a with ⟨p,q⟩|⟨p,q⟩
  · rw [(v.writer _ p).2,(v.eraser _ q (h.idx i (w*star)).isLt).2];rfl
  · rw [(v.eraser _ p (h.idx i w).isLt).2,(v.writer _ q).2];rfl

theorem white (w : Word) (e : Far x w (w*star)) : x (w,.black) = false := by
  obtain ⟨i,a,b,c⟩ := ((h.outgoing w e).and ((h.at_vertex w).and (h.color w))).exists
  exact c.symm.trans (((A (h.n i)).sound _ b.1).writer _ a.1).2


end Replay
end
end Langton.F63.B92

/-! ## B91Order under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)

include h

theorem not_far (u : Word) : ¬Far x u u := by
  intro f
  obtain ⟨i,p⟩ := (h.far_time _ _ f 1).exists
  omega

theorem far_not (u v w : Word) (a : Far x u v) (b : ¬Far x w v) : Far x u w := by
  unfold Far at b
  push_neg at b
  obtain ⟨m,d⟩ := b
  intro n
  obtain ⟨i,p,q,r⟩ := ((h.gap w v m).and ((h.far_time _ _ a (n+m)).and (h.gap u w n))).exists
  have := mt p.mpr d
  exact r.mpr (by omega)

omit h in
def lower (x : Film) (u : Word) : Set Word := {v | Far x v u}

def Role (_h : Replay A x) := Set.range (lower x)

def role (h : Replay A x) (u : Word) : h.Role := ⟨lower x u,u,rfl⟩

theorem surj : Function.Surjective h.role := by
  rintro ⟨s,u,rfl⟩
  exact ⟨u,rfl⟩

theorem lower_iff (u v : Word) : lower x u ⊆ lower x v ↔ ¬ Far x v u := by
  exact ⟨fun p f => h.not_far v (p f), fun b _ a => h.far_not _ _ _ a b⟩

instance order (h : Replay A x) : LinearOrder h.Role where
  toPartialOrder := inferInstanceAs (PartialOrder (Set.range (lower x)))
  le_total := by
    intro a b
    obtain ⟨u,rfl⟩ := h.surj a
    obtain ⟨v,rfl⟩ := h.surj b
    change lower x u ⊆ lower x v ∨ lower x v ⊆ lower x u
    rw [h.lower_iff,h.lower_iff]
    by_cases f : Far x v u
    · right
      intro g
      obtain ⟨i,p,q⟩ := ((h.far_time _ _ f 1).and (h.far_time _ _ g 1)).exists
      omega
    · exact Or.inl f
  toDecidableLE := Classical.decRel _

theorem less (u v : Word) : h.role u < h.role v ↔ Far x u v := by
  rw [←not_le]
  change ¬ lower x v ⊆ lower x u ↔ _
  rw [h.lower_iff,not_not]

theorem same (u v : Word) : h.role u = h.role v ↔ Same x u v := by
  rw [Same,← h.less,← h.less,not_lt,not_lt, and_comm,le_antisymm_iff]

theorem zrole (w : Word) (z : ℤ) : h.role (w*tick^z) = h.role w :=
  ((h.same _ _).mpr ((h.same_iff _ _).mpr ⟨z,h.ztime w z⟩)).symm

theorem nrole (w : Word) (n : ℕ) : h.role (w*tick^n) = h.role w := by
  simpa using h.zrole w n

theorem prole (w : Word) (n : ℕ) : h.role (w*(tick^n)⁻¹) = h.role w := by
  simpa using h.zrole w (-(n:ℤ))

theorem double (w : Word) : h.role (w*star*star) = h.role w := by
  apply (h.same _ _).mpr
  exact (h.same_iff _ _).mpr ⟨0,by simp [h.twice]⟩

theorem role_pos (u v : Word) (e : h.role u = h.role v) :
    ∃ z : ℤ, pos x v = pos x (u*tick^z) := by
  obtain ⟨z,d⟩ := (h.same_iff _ _).mp ((h.same _ _).mp e)
  obtain ⟨i,p,q,a,b⟩ := (d.and ((h.ztime u z).and ((h.position v).and
    (h.position (u*tick^z))))).exists
  have eq : h.time i v = h.time i (u*tick^z) := by omega
  unfold state at a b
  rw [eq,b] at a
  exact ⟨z,(add_right_cancel a).symm⟩

end Replay
end
end Langton.F63.B92

/-! ## B91Calls under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)

private theorem checker (c : State) (t : ℕ) :
    ((run c t).pos.1 + (run c t).pos.2 + (horizontal (run c t).dir).toNat) % 2 =
      (c.pos.1 + c.pos.2 + (horizontal c.dir).toNat) % 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : (run c (t+1)).pos = (run c t).pos + vec (run c (t+1)).dir := rfl
    rw [← ih,e,next_dir]
    cases (run c t).dir <;> cases read c t <;>
      simp [turn,left,right,vec,horizontal] <;> omega

include h
theorem mate_axis (w : Word) : horizontal (hd x (w*star)) = horizontal (hd x w) := by
  obtain ⟨i,a,b,c⟩ := ((h.partner_site w).and ((h.direction w).and
    (h.direction (w*star)))).exists
  have p := (checker (A (h.n i)).c (h.time i (w*star))).trans
    (checker (A (h.n i)).c (h.time i w)).symm
  unfold state at a b c
  rw [a,b,c] at p
  cases a₁ : horizontal (hd x w) <;> cases b₁ : horizontal (hd x (w*star)) <;>
    simp [a₁,b₁] at p ⊢ <;> omega

theorem next (w : Word) : hd x (w*tick) = turn (x (w,.black)) (hd x w) := by
  obtain ⟨i,a,b,c,d⟩ := ((h.tick_time w).and ((h.direction w).and
    ((h.direction (w*tick)).and (h.color w)))).exists
  rw [← c,← d,← b]
  unfold state
  rw [a,next_dir]

def calls (h : Replay A x) : Calls Word where
  pos := pos x
  dir := hd x
  color := fun w => x (w,.black)
  prev w := w*tick⁻¹
  next w := w*tick
  mate w := w*star
  incoming w := by simpa using h.step_eq (w*tick⁻¹)
  outgoing w := by rw [h.step_eq,h.next]
  mate_pos := h.mate_pos
  mate_axis := h.mate_axis
  mate_color := h.mate_color

theorem site_diff (u v : Word) : ∀ᶠ i in atTop,
    (h.vert i u).site - (h.vert i v).site = pos x u - pos x v := by
  filter_upwards [h.at_vertex u,h.at_vertex v,h.position u,h.position v] with i a b c d
  rw [← a.2,← b.2,c,d,add_sub_add_right_eq_sub]

end Replay
end
end Langton.F63.B92
