import ShortestHighway.Classification

namespace Highway
namespace Crossing

/-- This bit is invariant because both the checker color and the axis of the
incoming heading change at every step. -/
def entryClass (p : Pos) (d : Dir) : Int :=
  (p.1 + p.2 + (if d.horizontal then 1 else 0)) % 2

private theorem step_class (s : State) :
    entryClass (step s).pos (step s).dir = entryClass s.pos s.dir := by
  obtain ⟨p,d,B⟩ := s
  cases d <;> cases h : B p <;>
    simp [step, Dir.turn, Dir.move, entryClass, Dir.horizontal, h] <;> omega

theorem run_class (s : State) (t : Nat) :
    entryClass (run s t).pos (run s t).dir = entryClass s.pos s.dir := by
  induction t with
  | zero => rfl
  | succ t ih => exact (step_class _).trans ih

def masked (a : Dir) (c : Int) (B : Pos → Bool) : Pos → Bool :=
  fun q => if c ≤ coord a q then B q else false

/-- The head is absent while in the exterior. -/
def active (a : Dir) (c : Int) (s : State) : Option (Pos × Dir) :=
  if c ≤ coord a s.pos then some (s.pos,s.dir) else none

/-- The right half-plane may be entered at any admissible row after an exit.
The exterior cannot paint the retained half-plane. The index counts entries. -/
inductive Oracle (a : Dir) (c cls : Int) :
    Nat → Option (Pos × Dir) → (Pos → Bool) → Prop where
  | blank : Oracle a c cls 0 none (fun _ => false)
  | enter {k B p} : Oracle a c cls k none B → coord a p = c →
      entryClass p a = cls → Oracle a c cls (k+1) (some (p,a)) B
  | tick {k p d B} : Oracle a c cls k (some (p,d)) B →
      Oracle a c cls k (active a c (step ⟨p,d,B⟩)) (step ⟨p,d,B⟩).board

theorem approach (a d : Dir) (p : Pos) (c : Int)
    (h : coord a p < c) (h' : c ≤ coord a (d.move p)) :
    d = a ∧ coord a (d.move p) = c := by
  cases a <;> cases d <;> simp_all [coord, Dir.move] <;> omega

theorem enter_from (a : Dir) (s : State) :
    (step s).dir = a → coord a (step s).pos = coord a s.pos + 1 := by
  intro hd
  change coord a ((step s).dir.move s.pos) = _
  rw [hd]
  cases a <;> simp [coord, Dir.move] <;> omega

theorem exterior_mask (a : Dir) (c : Int) (s : State) (h : coord a s.pos < c) :
    masked a c (step s).board = masked a c s.board := by
  funext q
  by_cases e : q = s.pos
  · subst q
    simp [masked, Int.not_le.mpr h]
  · simp [masked, step, e]

private theorem interior_tick (a : Dir) (c : Int) (s : State) (h : c ≤ coord a s.pos) :
    let next := step ⟨s.pos,s.dir,masked a c s.board⟩
    active a c next = active a c (step s) ∧ next.board = masked a c (step s).board := by
  refine ⟨?_,?_⟩
  · simp [active, step, masked, h] <;> rfl
  · funext q
    by_cases e : q = s.pos
    · subst q; simp [masked, step, h]
    · simp [masked, step, e]

theorem count_next (a : Dir) (s : State) (c : Int) (t : Nat) :
    (admissions a s (t+1)).count c = (admissions a s t).count c +
      (if (run s (t+1)).dir = a ∧ coord a (run s (t+1)).pos = c then 1 else 0) := by
  rw [admissions]
  by_cases e : (run s (t+1)).dir = a <;>
    by_cases h : coord a (run s (t+1)).pos = c <;> simp [e, h]

/-- Every native prefix above an initially virgin cut has an oracle transcript
with exactly its real number of admissions, head pose and retained colors. -/
theorem prefix_is_oracle (a : Dir) (s : State) (c : Int)
    (h0 : coord a s.pos < c) (hb : ∀ q, c ≤ coord a q → s.board q = false) (t : Nat) :
    Oracle a c (entryClass s.pos s.dir) ((admissions a s t).count c)
      (active a c (run s t)) (masked a c (run s t).board) := by
  induction t with
  | zero =>
    have he : masked a c s.board = fun _ => false := by
      funext q; by_cases h : c ≤ coord a q <;> simp [masked, h, hb]
    simpa [run, admissions, active, Int.not_le.mpr h0, he] using
      (Oracle.blank (a := a) (c := c) (cls := entryClass s.pos s.dir))
  | succ t ih =>
    let st := run s t
    change Oracle _ _ _ _ (active a c st) (masked a c st.board) at ih
    rw [count_next]
    change Oracle _ _ _ (_ + if (step st).dir = a ∧ coord a (step st).pos = c then 1 else 0)
      (active a c (step st)) (masked a c (step st).board)
    by_cases h : c ≤ coord a st.pos
    · simp only [active, h, ite_true] at ih
      have hne : ¬ ((step st).dir = a ∧ coord a (step st).pos = c) := by
        intro ⟨hd, hc⟩; have := enter_from a st hd; omega
      have ticked := Oracle.tick ih
      obtain ⟨hp, hB⟩ := interior_tick a c st h
      simpa only [hp, hB, hne, ite_false, Nat.add_zero] using ticked
    · have hlt := Int.lt_of_not_ge h
      simp only [active, h, ite_false] at ih
      rw [exterior_mask a c st hlt]
      by_cases hn : c ≤ coord a (step st).pos
      · obtain ⟨hd,hc⟩ := approach a (step st).dir st.pos c hlt hn
        change coord a (step st).pos = c at hc
        have he : entryClass (step st).pos a = entryClass s.pos s.dir := by
          rw [← hd]; exact run_class s (t+1)
        simp [active, hd, hc]
        exact Oracle.enter ih hc he
      · have hne : coord a (step st).pos ≠ c := by omega
        simpa only [active, hn, ite_false, hne, and_false, Nat.add_zero] using ih

/-- A local certification at a right-side pose has to survive every possible
exterior paint. This states the semantic assertion needed from the census. -/
def OracleClassification : Prop :=
  ∀ (a : Dir) (c cls : Int) (k : Nat) (p : Pos) (d : Dir) (B : Pos → Bool),
    Oracle a c cls k (some (p,d)) B → k ≤ 13 → c + 61 ≤ coord a p →
    ∀ actual : State, actual.pos = p → actual.dir = d → masked a c actual.board = B →
      Standard actual

private theorem standard_of_tail {s : State} (t : Nat) (h : Standard (run s t)) : Standard s := by
  obtain ⟨start, phase, r, off, hm⟩ := h
  refine ⟨t+start,phase,r,off,fun n => ?_⟩
  rw [Nat.add_assoc, run_add s t]
  exact hm n

theorem finite_bound {s : State} (hs : FinitePaint s) (a : Dir) :
    ∃ m : Int, coord a s.pos ≤ m ∧ ∀ p, s.board p = true → coord a p ≤ m := by
  obtain ⟨ls,hls⟩ := hs
  have upper (xs : List Pos) : ∃ m : Int, coord a s.pos ≤ m ∧ ∀ p ∈ xs, coord a p ≤ m := by
    induction xs with
    | nil => exact ⟨_, Int.le_refl _, by simp⟩
    | cons p xs ih =>
      obtain ⟨m, hm, hxs⟩ := ih
      refine ⟨max m (coord a p), Int.le_trans hm (Int.le_max_left ..), ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact Int.le_max_right .. 
      · exact Int.le_trans (hxs q mem) (Int.le_max_left ..)
  obtain ⟨m, hm, hxs⟩ := upper ls
  exact ⟨m, hm, fun p h => hxs p (hls p h)⟩

/-- The sole remaining local classification implies the previously defined
native crossing premise for all finite initial boards, including transients. -/
theorem deep_cuts_of_oracle (classified : OracleClassification) : DeepCutClassification := by
  intro s finite nonstandard a
  obtain ⟨m, hm, hpaint⟩ := finite_bound finite a
  refine ⟨m, ?_⟩
  intro t c hc hdeep
  apply Nat.le_of_not_gt
  intro low
  have white (q : Pos) (hq : c ≤ coord a q) : s.board q = false := by
    cases e : s.board q with
    | false => rfl
    | true => have := hpaint q e; omega
  have valid := prefix_is_oracle a s c (by omega) white t
  have inside : c ≤ coord a (run s t).pos := by omega
  simp only [active, inside, ite_true] at valid
  exact nonstandard (standard_of_tail t (classified _ _ _ _ _ _ _ valid (by omega)
    (by omega) (run s t) rfl rfl rfl))

end Crossing
end Highway
