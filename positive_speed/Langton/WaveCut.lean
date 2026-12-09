import Langton.MarkersWord

/-!
A local trace consists of physical updates interleaved with absences.
An absence records the two poses at the handoffs, including the phase of
a passive word observer. Its missing updates will be supplied by a neighbour.
The west list ends in a single pose, at which this region stops.
-/

namespace Langton.Wave

abbrev Paint := Point → Bool

structure Head where
  pos : Point
  dir : Dir
  phase : Option ℕ
  deriving DecidableEq, Repr

def Head.state (h : Head) (b : Paint) : State := ⟨b, h.pos, h.dir⟩

def Head.move (h : Head) (bit : Bool) : Head :=
  let d := turn bit h.dir
  ⟨h.pos + vec d, d, h.phase.map (fun i => (i+1)%2752)⟩

def Head.start (h : Head) : Head := { h with phase := some 0 }

def flip (b : Paint) (p : Point) : Paint := fun z => if z = p then !(b z) else b z

def Head.cost (h : Head) : ℕ := if h.phase.isSome then 0 else 1

/-- The observer checks each wave letter and the colour just before
activation. In every region, if its last pre-wave move ends facing west
(the direction at activation), it must have read black. The global last
pre-wave move must be one of those local last moves. -/
def Head.valid (h : Head) (b : Bool) (a : ℕ) : Prop :=
  (∀ i, h.phase = some i → b = waveBit i) ∧
  (a = 0 → h.phase = none → (h.move b).dir = .west → b = true)

theorem Head.valid.mono {h : Head} {b a a'} (ok : h.valid b a) (ha : a ≤ a') :
    h.valid b a' := ⟨ok.1, fun _ => ok.2 (by omega)⟩

def Head.gain (h : Head) : ℕ := if h.phase.isSome then 1 else 0

/-- The two natural numbers count the local moves before and after the switch.
East and west handoff lists are in physical time order within each side. -/
inductive Script (D : Point → Prop) (output : Paint) :
    Paint → Head → ℕ → ℕ → List Head → List Head → Prop where
  | done {h} : Script D output output h 0 0 [] [h]
  | move {b h a n e w} (loc : D h.pos) (ok : h.valid (b h.pos) a)
      (rest : Script D output (flip b h.pos) (h.move (b h.pos)) a n e w) :
      Script D output b h (a + h.cost) (n + h.gain) e w
  | start {b h a n e w} (off : h.phase = none ∧ h.dir = .west)
      (rest : Script D output b h.start a n e w) : Script D output b h a n e w
  | east {b h k a n e w} (rest : Script D output b k a n e w) :
      Script D output b h a n (h :: k :: e) w
  | west {b h k a n e w} (rest : Script D output b k a n e w) :
      Script D output b h a n e (h :: k :: w)

theorem move_state (h : Head) (b : Paint) :
    (h.move (b h.pos)).state (flip b h.pos) = step (h.state b) := rfl

private theorem read_succ (s : State) (i : ℕ) :
    read s (i+1) = read (step s) i := by
  unfold read
  rw [Nat.add_comm, run_add]
  rfl

/-- With no external absences the script describes actual reads. -/
theorem Script.realize {D out b h a n e w}
    (s : Script D out b h a n e w) (he : e = []) (hw : w.length = 1) :
    (h.phase.isSome → a = 0) ∧
    ∀ i < n, read (h.state b) (a+i) = waveBit (h.phase.getD 0 + i) := by
  induction s with
  | done => exact ⟨fun _ => rfl, fun i hi => by omega⟩
  | @move b h a n e w loc ok rest ih =>
    obtain ⟨off, tail⟩ := ih he hw
    rw [move_state] at tail
    cases hp : h.phase with
    | none =>
      simp [Head.cost, Head.gain, hp]
      intro i hi
      rw [show a + 1 + i = (a+i)+1 by omega, read_succ]
      simpa [Head.move, hp] using tail i hi
    | some j =>
      have ha := off (by simp [Head.move, hp])
      subst a
      simp [Head.cost, Head.gain, hp]
      intro i hi
      cases i with
      | zero => simpa using ok.1 j hp
      | succ i =>
        rw [read_succ]
        have hx := tail i (by omega)
        simp only [Head.move, hp, Option.map_some, Option.getD_some, zero_add] at hx
        rw [hx]
        change waveBit ((j+1)%2752+i) = waveBit (j+(i+1))
        unfold waveBit
        rw [show ((j+1)%2752+i)%2752 = (j+(i+1))%2752 by omega]
  | @start b h a n e w off rest ih =>
    obtain ⟨_, tail⟩ := ih he hw
    exact ⟨by simp [off.1], by simpa [Head.start, Head.state, off.1] using tail⟩
  | east => contradiction
  | west => simp at hw


/-- Activation has a known orientation, with a black letter immediately
to its left whenever there is a preceding move. -/
theorem Script.before {D out b h a n e w}
    (s : Script D out b h a n e w) (he : e = []) (hw : w.length = 1)
    (off : h.phase = none) (hn : 0 < n) :
    (run (h.state b) a).dir = .west ∧ (0 < a → read (h.state b) (a-1) = true) := by
  induction s with
  | done => omega
  | @move b h a n e w loc ok rest ih =>
    simp [Head.cost, Head.gain, off] at hn ⊢
    have next := ih he hw (by simp [Head.move, off]) hn
    rw [move_state] at next
    constructor
    · rw [Nat.add_comm, run_add]
      exact next.1
    · cases a with
      | zero => exact ok.2 rfl off next.1
      | succ a =>
        rw [read_succ]
        exact next.2 (by omega)
  | @start b h a n e w hstart rest ih =>
    have ha := (rest.realize he hw).1 (by simp [Head.start])
    subst a
    exact ⟨hstart.2, fun h => by omega⟩
  | east => contradiction
  | west => simp at hw

theorem Script.exit_state {D out b h a n e w terminal}
    (s : Script D out b h a n e w) (he : e = []) (hw : w = [terminal]) :
    run (h.state b) (a+n) = terminal.state out := by
  induction s with
  | done =>
    obtain ⟨rfl, _⟩ := List.cons.inj hw
    rfl
  | @move b h a n e w loc ok rest ih =>
    have tail := ih he hw
    rw [move_state] at tail
    have hc : a + h.cost + (n + h.gain) = 1 + (a+n) := by
      cases hp : h.phase <;> simp [Head.cost, Head.gain, hp] <;> omega
    rw [hc, run_add]
    exact tail
  | start _ _ ih => exact ih he hw
  | east => contradiction
  | west => simp at hw

def Head.shift (d : Point) (h : Head) : Head := { h with pos := h.pos + d }

def shift (d : Point) (b : Paint) : Paint := fun p => b (p-d)

theorem Script.translate {D D' : Point → Prop} {out b h a n e w}
    (s : Script D out b h a n e w) (d : Point) (cover : ∀ p, D p → D' (p+d)) :
    Script D' (shift d out) (shift d b) (h.shift d) a n
      (e.map (Head.shift d)) (w.map (Head.shift d)) := by
  induction s with
  | done => exact .done
  | @move b h a n e w loc ok rest ih =>
    have hb : shift d b (h.shift d).pos = b h.pos := by simp [Head.shift, shift]
    have hf : flip (shift d b) (h.shift d).pos = shift d (flip b h.pos) := by
      funext p
      simp [flip, Head.shift, shift, sub_eq_iff_eq_add]
    have hm : (h.shift d).move (b h.pos) = (h.move (b h.pos)).shift d := by
      simp [Head.shift, Head.move, add_right_comm]
    apply Script.move (cover _ loc)
    · rw [hb]; exact ok
    · rw [hf, hb, hm]; exact ih
  | start off rest ih => exact .start off ih
  | east rest ih => exact .east ih
  | west rest ih => exact .west ih

/-- Combine the paint functions, cutting immediately before the diagonal of level c. -/
def splice (c : ℤ) (r l : Paint) : Paint :=
  fun p => if p.1 + p.2 < c then l p else r p

private theorem flip_left (c : ℤ) (r l : Paint) (p : Point) (hp : p.1 + p.2 < c) :
    flip (splice c r l) p = splice c r (flip l p) := by
  funext q
  by_cases h : q = p
  · subst q; simp [splice, flip, hp]
  · simp [splice, flip, h]

private theorem flip_right (c : ℤ) (r l : Paint) (p : Point) (hp : ¬p.1 + p.2 < c) :
    flip (splice c r l) p = splice c (flip r p) l := by
  funext q
  by_cases h : q = p
  · subst q; simp [splice, flip, hp]
  · simp [splice, flip, h]

section Join

variable {R L D : Point → Prop} {c : ℤ} {ro lo : Paint}

private theorem left_move (hl : ∀ p, L p → D p ∧ p.1 + p.2 < c)
    {r l h a n e w} (loc : L h.pos) (ok : h.valid (l h.pos) a)
    (rest : Script D (splice c ro lo) (splice c r (flip l h.pos)) (h.move (l h.pos)) a n e w) :
    Script D (splice c ro lo) (splice c r l) h (a + h.cost) (n + h.gain) e w := by
  obtain ⟨inside, lt⟩ := hl _ loc
  have eq : splice c r l h.pos = l h.pos := if_pos lt
  apply Script.move inside
  · rwa [eq]
  · rwa [eq, flip_left c r l _ lt]

private theorem last_left (hl : ∀ p, L p → D p ∧ p.1 + p.2 < c) (r : Paint)
    {l h a n e w} (s : Script L lo l h a n e w) (he : e = []) :
    Script D (splice c r lo) (splice c r l) h a n [] w := by
  induction s with
  | done => exact .done
  | move loc ok rest ih => exact left_move hl loc ok (ih he)
  | start off rest ih => exact .start off (ih he)
  | east => contradiction
  | west rest ih => exact .west (ih he)

/-- Replay a left visit up to the first east return and resume via the supplied
continuation. Both crossing lists are consumed in order. -/
private theorem visit_left (hl : ∀ p, L p → D p ∧ p.1 + p.2 < c)
    (r : Paint) (k : Head) (wa ea : List Head) (x y : ℕ)
    {l h a n e w} (s : Script L lo l h a n e w) (he : e = k :: wa)
    (cont : ∀ {l' h' a' n' e' w'}, wa = h' :: e' → Script L lo l' h' a' n' e' w' →
      Script D (splice c ro lo) (splice c r l') k (x+a') (y+n') ea w') :
    Script D (splice c ro lo) (splice c r l) h (x+a) (y+n) ea w := by
  induction s with
  | done => contradiction
  | move loc ok rest ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact left_move hl loc (ok.mono (Nat.le_add_left _ _)) (ih he)
  | start off rest ih => exact .start off (ih he)
  | east rest =>
    obtain ⟨rfl, eq⟩ := List.cons.inj he
    exact cont eq.symm rest
  | west rest ih => exact .west (ih he)

/-- Cut composition. Each complete local update is used exactly once, including
updates in excursions which recross the cut many times. -/
theorem compose (hr : ∀ p, R p → D p ∧ ¬p.1 + p.2 < c) (hl : ∀ p, L p → D p ∧ p.1 + p.2 < c)
    {r h a n e w} (s : Script R ro r h a n e w)
    {l k x y f z} (t : Script L lo l k x y f z) (hmatch : w = k :: f) :
    Script D (splice c ro lo) (splice c r l) h (a+x) (n+y) e z := by
  induction s generalizing l k x y f z with
  | done =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hmatch
    simpa using last_left hl ro t rfl
  | @move b g a n e w loc ok rest ih =>
    obtain ⟨inside, ge⟩ := hr _ loc
    have eq : splice c b l g.pos = b g.pos := if_neg ge
    rw [Nat.add_right_comm a, Nat.add_right_comm n]
    apply Script.move inside
    · rw [eq]; exact ok.mono (Nat.le_add_right _ _)
    · rw [eq, flip_right c b l _ ge]
      exact ih t hmatch
  | start off rest ih => exact .start off (ih t hmatch)
  | east rest ih => exact .east (ih t hmatch)
  | @west b g g' a n e w rest ih =>
    obtain ⟨rfl, eq⟩ := List.cons.inj hmatch
    exact visit_left hl b g' w e a n t eq.symm (fun hmatch' s' => ih s' hmatch')

end Join

end Langton.Wave
