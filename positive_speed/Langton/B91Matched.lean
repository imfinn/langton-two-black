import Langton.B91Support
import Langton.B91Calendar
import Langton.B91Cap
import Langton.B91Isolated
import Langton.B91Contact
import Langton.B91Local
import Langton.B91Priority

/-!
# The actual matched calls of a stationary sample

The proof of the bound can work on words, because all labels respect
coincidence of dates. This file gives the underlying graph explicitly.
It identifies two addresses exactly when their dates coincide, even if
one address is very long. The mate map here is a genuine involution.
This construction only uses the replay, before the quadrant argument.
-/
namespace Langton.F63.B91
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)


/-- Equality of the two dates in all sufficiently late approximants. -/
def coincide (h : Replay A x) : Setoid Word where
  r u v := ∀ᶠ i in atTop, h.time i u = h.time i v
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun e => e.mono fun _ p => p.symm,
    fun e f => (e.and f).mono fun _ p => p.1.trans p.2⟩

abbrev Call (h : Replay A x) := Quotient h.coincide
def call (h : Replay A x) (w : Word) : h.Call := Quotient.mk _ w

theorem call_eq (u v : Word) :
    h.call u = h.call v ↔ ∀ᶠ i in atTop, h.time i u = h.time i v :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

/-- The quotient is observable by two zero-gap tests. -/
theorem exact_date (u v : Word) : h.call u = h.call v ↔
    x (u,.gap (u⁻¹*v) 0) = true ∧ x (v,.gap (v⁻¹*u) 0) = true := by
  rw [h.call_eq]
  constructor
  · intro eq
    obtain ⟨i,p,a,b⟩ := (eq.and ((h.gap u v 0).and (h.gap v u 0))).exists
    exact ⟨a.mpr (by omega),b.mpr (by omega)⟩
  · rintro ⟨a,b⟩
    filter_upwards [h.gap u v 0,h.gap v u 0] with i c d
    exact le_antisymm (c.mp a) (d.mp b)

theorem onto_call : Function.Surjective h.call :=
  fun c => ⟨c.out,Quotient.out_eq _⟩

theorem same_step (w : Word) {u v : Word} (e : h.call u = h.call v) :
    h.call (u*w) = h.call (v*w) := by
  apply (h.call_eq _ _).mpr
  filter_upwards [(h.call_eq _ _).mp e] with i a
  have b : h.idx i u = h.idx i v := Fin.ext a
  unfold idx at b
  unfold time idx
  rw [Recording.move_mul,Recording.move_mul,b]

def walk (h : Replay A x) (w : Word) (c : h.Call) := h.call (c.out * w)

@[simp] theorem walk_call (w u : Word) :
    h.walk w (h.call u) = h.call (u*w) :=
  h.same_step w (Quotient.out_eq _)

theorem walk_mul (w v : Word) (c : h.Call) :
    h.walk (w*v) c = h.walk v (h.walk w c) := by
  obtain ⟨u,rfl⟩ := h.onto_call c
  simp [mul_assoc]

theorem walk_one (c : h.Call) : h.walk 1 c = c := by
  obtain ⟨u,rfl⟩ := h.onto_call c
  simp

def here (h : Replay A x) (c : h.Call) := pos x c.out
def heading (h : Replay A x) (c : h.Call) := hd x c.out
def ink (h : Replay A x) (c : h.Call) := x (c.out,.black)
def orbit (h : Replay A x) (c : h.Call) := h.role c.out

private theorem out_time (w : Word) :
    ∀ᶠ i in atTop, h.time i (h.call w).out = h.time i w :=
  (h.call_eq _ _).mp (Quotient.out_eq _)

@[simp] theorem here_call (w : Word) : h.here (h.call w) = pos x w := by
  obtain ⟨i,e,a,b⟩ := ((h.out_time w).and
    ((h.position (h.call w).out).and (h.position w))).exists
  unfold state at a b
  rw [e,b] at a
  exact (add_right_cancel a).symm

@[simp] theorem heading_call (w : Word) : h.heading (h.call w) = hd x w := by
  obtain ⟨i,e,a,b⟩ := ((h.out_time w).and
    ((h.direction (h.call w).out).and (h.direction w))).exists
  unfold state at a b
  rw [e,b] at a
  exact a.symm

@[simp] theorem ink_call (w : Word) : h.ink (h.call w) = x (w,.black) := by
  obtain ⟨i,e,a,b⟩ := ((h.out_time w).and
    ((h.color (h.call w).out).and (h.color w))).exists
  rw [e,b] at a
  exact a.symm

@[simp] theorem orbit_call (w : Word) : h.orbit (h.call w) = h.role w := by
  apply (h.same _ _).mpr
  exact (h.same_iff _ _).mpr ⟨0,(h.out_time w).mono fun i a => by omega⟩

/-- The chronological classes really are full calendar orbits. -/
theorem orbit_iff (c d : h.Call) :
    h.orbit c = h.orbit d ↔ ∃ z : ℤ, h.walk (tick^z) c = d := by
  obtain ⟨u,rfl⟩ := h.onto_call c
  obtain ⟨v,rfl⟩ := h.onto_call d
  simp only [h.orbit_call,h.walk_call]
  constructor
  · intro e
    obtain ⟨z,t⟩ := (h.same_iff _ _).mp ((h.same _ _).mp e)
    refine ⟨z,(h.call_eq _ _).mpr ?_⟩
    filter_upwards [t,h.ztime u z] with i p q
    omega
  · rintro ⟨z,t⟩
    have := congrArg h.orbit t
    rwa [h.orbit_call,h.orbit_call,h.zrole] at this

theorem calendar_free (c : h.Call) (z : ℤ) (e : h.walk (tick^z) c = c) : z = 0 := by
  obtain ⟨u,rfl⟩ := h.onto_call c
  rw [h.walk_call] at e
  obtain ⟨i,a,b⟩ := (((h.call_eq _ _).mp e).and (h.ztime u z)).exists
  omega

theorem paired : Function.Involutive (h.walk star) := by
  intro c
  obtain ⟨w,rfl⟩ := h.onto_call c
  rw [h.walk_call,h.walk_call,h.call_eq]
  exact Eventually.of_forall (fun _ => h.twice w _)

/-- A countable graph with binary colors, chronological neighbors and
an actual pairing, with the same turn and move law as the finite recordings. -/
def graph (h : Replay A x) : Calls h.Call where
  pos := h.here
  dir := h.heading
  color := h.ink
  prev := h.walk tick⁻¹
  next := h.walk tick
  mate := h.walk star
  incoming c := by
    obtain ⟨w,rfl⟩ := h.onto_call c
    simpa using h.step_eq (w*tick⁻¹)
  outgoing c := by
    obtain ⟨w,rfl⟩ := h.onto_call c
    simp [h.step_eq,h.next]
  mate_pos c := by
    obtain ⟨w,rfl⟩ := h.onto_call c
    simpa using h.mate_pos w
  mate_axis c := by
    obtain ⟨w,rfl⟩ := h.onto_call c
    simpa using h.mate_axis w
  mate_color c := by
    obtain ⟨w,rfl⟩ := h.onto_call c
    simpa using h.mate_color w


/-- Chronology agrees with the sampled chronology. -/
def earlierCall (h : Replay A x) (c d : h.Call) := h.Before c.out d.out

theorem earlier_call (u v : Word) :
    h.earlierCall (h.call u) (h.call v) ↔ h.Before u v := by
  constructor <;> intro a <;> unfold earlierCall Before at * <;>
    filter_upwards [h.out_time u,h.out_time v,a] with i p q b <;> omega

theorem trichotomy (c d : h.Call) :
    h.earlierCall c d ∨ c = d ∨ h.earlierCall d c := by
  obtain ⟨u,rfl⟩ := h.onto_call c
  obtain ⟨v,rfl⟩ := h.onto_call d
  rw [h.earlier_call,h.earlier_call,h.exact_date]
  by_cases a : x (u,.gap (u⁻¹*v) 0) = true
  · by_cases b : x (v,.gap (v⁻¹*u) 0) = true
    · exact Or.inr (Or.inl ⟨a,b⟩)
    · exact Or.inl ((h.gap v u 0).mono fun _ e => Nat.lt_of_not_ge (mt e.mpr b))
  · exact Or.inr (Or.inr ((h.gap u v 0).mono fun _ e => Nat.lt_of_not_ge (mt e.mpr a)))

theorem actual_pair (w : Word) (e : x (w,.black) = false) :
    ∀ᶠ i in atTop, (h.vert i w).w = h.time i w + 1 ∧ (h.vert i w).r = h.time i (w*star) + 1 := by
  filter_upwards [h.at_vertex w,h.color w,h.endpoints w] with i a b c
  rcases c with c|c
  · exact c
  · have z := ((A (h.n i)).sound _ a.1).eraser _ c.1 (h.idx i w).isLt
    simp [b,e] at z

/-- No other call on the same site intervenes, even when it is in
a different calendar from both endpoints. -/
theorem next_read (c : h.Call) (white : h.graph.color c = false) :
    h.earlierCall c (h.graph.mate c) ∧
    h.graph.pos (h.graph.mate c) = h.graph.pos c ∧
    h.graph.color (h.graph.mate c) = true ∧
    ∀ d, h.earlierCall c d → h.earlierCall d (h.graph.mate c) →
      h.graph.pos d ≠ h.graph.pos c := by
  refine ⟨?_,h.graph.mate_pos _,by rw [h.graph.mate_color,white]; rfl,?_⟩
  · obtain ⟨u,rfl⟩ := h.onto_call c
    simp only [graph,h.ink_call,h.walk_call,h.earlier_call] at white ⊢
    filter_upwards [h.actual_pair u white,h.at_vertex u] with i a b
    have := ((A (h.n i)).sound _ b.1).order
    omega
  · intro d
    obtain ⟨u,rfl⟩ := h.onto_call c
    obtain ⟨v,rfl⟩ := h.onto_call d
    simp only [graph,h.ink_call,h.walk_call,h.earlier_call,h.here_call] at white ⊢
    intro a b eq
    obtain ⟨i,p,q,s,t,m,n⟩ := (a.and (b.and ((h.actual_pair u white).and
      ((h.at_vertex u).and ((h.position u).and (h.position v)))))).exists
    exact ((A (h.n i)).sound _ t.1).unused (h.time i v) (by omega) (by omega)
      (show (h.state i v).pos = _ by rw [n,eq,← m,t.2])


/-- Moving the root in the finite recordings gives a replay of the
corresponding shift of the same sample. -/
def reroot (h : Replay A x) (u : Word) : Replay A (rebase u x) where
  n := h.n
  r i := h.idx i u
  agrees w t := by
    filter_upwards [h.agrees (u*w) t] with i a
    rw [idx,Recording.action]
    exact a
  clean w := h.clean (u*w)
  bounded w col := h.bounded (u*w) col

theorem redate (u w : Word) (i : ℕ) :
    (h.reroot u).time i w = h.time i (u*w) := by
  simp [time,idx,reroot,Recording.move_mul]

/-- Relabel the shifted graph in the coordinates of the old root. -/
def identify (h : Replay A x) (u : Word) : (h.reroot u).Call → h.Call :=
  Quotient.lift (fun w => h.call (u*w)) (by
    intro v w e
    rw [h.call_eq]
    simp only [← h.redate]
    exact e)

@[simp] theorem identify_call (u w : Word) :
    h.identify u ((h.reroot u).call w) = h.call (u*w) := rfl

theorem identify_bijective (u : Word) : Function.Bijective (h.identify u) := by
  constructor
  · intro c d
    obtain ⟨v,rfl⟩ := (h.reroot u).onto_call c
    obtain ⟨w,rfl⟩ := (h.reroot u).onto_call d
    rw [h.identify_call,h.identify_call,(h.reroot u).call_eq,h.call_eq]
    simp only [h.redate, imp_self]
  · intro c
    obtain ⟨v,rfl⟩ := h.onto_call c
    exact ⟨(h.reroot u).call (u⁻¹*v),by simp⟩

theorem identify_walk (u w : Word) (c : (h.reroot u).Call) :
    h.identify u ((h.reroot u).walk w c) = h.walk w (h.identify u c) := by
  obtain ⟨v,rfl⟩ := (h.reroot u).onto_call c
  simp [mul_assoc]

theorem identify_site (u : Word) (c : (h.reroot u).Call) :
    (h.reroot u).graph.pos c = h.graph.pos (h.identify u c) - pos x u := by
  obtain ⟨v,rfl⟩ := (h.reroot u).onto_call c
  simp [graph,h.recenter]

theorem identify_color (u : Word) (c : (h.reroot u).Call) :
    (h.reroot u).graph.color c = h.graph.color (h.identify u c) := by
  obtain ⟨v,rfl⟩ := (h.reroot u).onto_call c
  simp [graph,rebase]

theorem identify_heading (u : Word) (c : (h.reroot u).Call) :
    (h.reroot u).graph.dir c = h.graph.dir (h.identify u c) := by
  obtain ⟨v,rfl⟩ := (h.reroot u).onto_call c
  simp [graph,hd,rebase]

theorem identify_order (u : Word) (c d : (h.reroot u).Call) :
    (h.reroot u).earlierCall c d ↔ h.earlierCall (h.identify u c) (h.identify u d) := by
  obtain ⟨v,rfl⟩ := (h.reroot u).onto_call c
  obtain ⟨w,rfl⟩ := (h.reroot u).onto_call d
  simp only [identify_call,earlier_call,Before,h.redate]

include h
theorem marks (r : h.Role) : ∃ w b, h.role w = r ∧ External x w b := by
  obtain ⟨u,rfl⟩ := h.surj r
  obtain ⟨z,e|e⟩ := h.no_isolated u
  · exact ⟨_,false,h.zrole u z,e⟩
  · exact ⟨_,true,h.zrole u z,e⟩

theorem touches (esc : Escapes x) (r : h.Role) (z : ℤ) :
    ∃ v, h.role v = r ∧ (pos x v).1 = z ∧ h.role (v*star) ≠ r := by
  obtain ⟨w,b,eq,e⟩ := h.marks r
  obtain ⟨v,a,c,d⟩ := h.contact esc w b e z
  have vr := ((h.same _ _).mpr a).symm.trans eq
  exact ⟨v,vr,c,fun f => d ((h.same _ _).mp (vr.trans f.symm))⟩

theorem finite_intervals (esc : Escapes x) (a b : h.Role) : (Set.Icc a b).Finite := by
  refine h.finite_Icc ?_ a b
  intro w z
  obtain ⟨v,e,c,_⟩ := h.touches esc (h.role w) z
  exact ⟨v,(h.same _ _).mp e.symm,c⟩

end Replay
open MeasureTheory Topology

/-- A stationary probability law obtained as a limit of the given empirical
laws. Almost every sample has a replay on increasingly long recordings,
with locally finite calendar order, rank priority and an involution of
the countable set of physical calls. No step uses the impossibility lemma. -/
theorem stationary_graph (A : ℕ → Recording R k D L) (sp : Sparse A) :
    ∃ (μ : Measure Film) (φ : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono φ ∧
      (∀ w, MeasurePreserving (shift w) μ μ) ∧
      (∀ U, IsClopen U → Tendsto (fun i => freq (A (φ i)).root U) atTop (𝓝 (μ U))) ∧
      ∀ᵐ x ∂μ, ∃ h : Replay A x, Tendsto (fun i => (A (h.n i)).T) atTop atTop ∧
        Countable h.Call ∧ Function.Involutive h.graph.mate ∧
        (∀ a b : h.Role, (Set.Icc a b).Finite) ∧ h.Priority ∧ Escapes x ∧ Recurs x := by
  obtain ⟨μ,φ,prob,mono,pres',lim,replays⟩ := stationary A sp
  letI : IsProbabilityMeasure μ := prob
  have rep : ∀ᵐ x ∂μ, Nonempty (Replay A x) := replays.mono fun _ h => ⟨h.choose⟩
  have limited : ∀ᵐ x ∂μ, ColumnCap x (cap R k 2 D L) := rep.mono fun _ h => h.some.columnCap
  refine ⟨μ,φ,prob,mono,pres',lim,?_⟩
  filter_upwards [replays,ae_escapes pres' rep limited,ae_recurs pres'] with x hx esc recurs
  obtain ⟨h,late⟩ := hx
  letI : LocallyFiniteOrder h.Role := LocallyFiniteOrder.ofFiniteIcc (h.finite_intervals esc)
  refine ⟨h,?_,h.onto_call.countable,h.paired,h.finite_intervals esc,
    h.priority esc recurs,esc,recurs⟩
  refine tendsto_atTop_mono (f:=id) (fun i => ?_) tendsto_id
  exact (late i).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (sp _).le)

end
end Langton.F63.B91
