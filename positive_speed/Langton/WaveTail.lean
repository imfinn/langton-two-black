import Langton.WaveReplay

/-!
A certificate for the future of the terminal chamber. We check a finite
continuation to a 104-cycle, then compare the two boards on an entire
forward-invariant region. The rest of the plane can have arbitrary paint.
-/

namespace Langton.Wave

open Markers

def drift : Point := (2, -2)

def terminalRegion (p : Point) : Bool := decide (p.1 + p.2 < -240)

def runway (p : Point) : Bool := decide (550 ≤ p.1 ∧ p.1 + p.2 < -240)

theorem runway_later {p : Point} (hp : runway p) : runway (p + drift) := by
  simp [runway, drift] at *
  omega

/-- A pose and a region of paint, possibly translated and embedded in
a larger board. -/
structure Align (D : Point → Prop) (b : Paint) (h : Head) (s : State) (v : Point) : Prop where
  pos : s.pos = h.pos + v
  dir : s.dir = h.dir
  board : ∀ p, D p → s.board (p+v) = b p

theorem Align.advance {D b h s v} (ha : Align D b h s v) (ok : D h.pos) :
    Align D (flip b h.pos) (h.move (b h.pos)) (step s) v := by
  have hb : s.board s.pos = b h.pos := by rw [ha.pos, ha.board _ ok]
  constructor
  · simp only [step, Head.move, ha.pos, ha.dir, ha.board _ ok]
    abel
  · simp only [step, Head.move, hb, ha.dir]
  · intro p hp
    simp [step, flip, ha.pos, ha.board p hp]

def walk (inside : Point → Bool) (test : ℕ → Bool → Bool) :
    ℕ → ℕ → Table → Head → Option (Table × Head)
  | 0, _, t, h => some (t,h)
  | k+1, i, t, h =>
    let bit := paint t h.pos
    if inside h.pos ∧ test i bit then
      let next := h.move bit
      walk inside test k (i+1) (flipAt t h.pos) next
    else none

theorem walk_sound {D test n i t h out g}
    (hw : walk D test n i t h = some (out, g))
    {s v} (ha : Align (fun p => D p) (paint t) h s v) :
    Align (fun p => D p) (paint out) g (run s n) v ∧
      ∀ j < n, (run s j).pos = (run (h.state (paint t)) j).pos + v ∧
        (run s j).dir = (run (h.state (paint t)) j).dir ∧ test (i+j) (read s j) := by
  induction n generalizing i t h s with
  | zero =>
    simp [walk] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨ha, fun _ hj => by omega⟩
  | succ n ih =>
    simp only [walk] at hw
    split at hw
    · next hc =>
      have hn := ha.advance hc.1
      rw [← paint_flip] at hn
      obtain ⟨last, each⟩ := ih hw hn
      rw [Nat.add_comm n, run_add]
      refine ⟨last, ?_⟩
      intro j hj
      cases j with
      | zero =>
        have hb : read s 0 = paint t h.pos := by
          change s.board s.pos = _
          rw [ha.pos, ha.board _ hc.1]
        rw [hb]
        exact ⟨ha.pos, ha.dir, hc.2⟩
      | succ j =>
        have pre := each j (by omega)
        rw [paint_flip, move_state, show i+1+j = i+(j+1) by omega] at pre
        unfold read at *
        rw [Nat.add_comm j 1, run_add, run_add (h.state _)]
        rw [show i+(1+j) = i+(j+1) by omega]
        exact pre
    · contradiction

/-- To compare paint on an infinite region, check the union of the two
finite supports in one coordinate frame. -/
def overlap (t u : Table) : Bool :=
  (t.keys ++ u.keys.map (· - drift)).all (fun p =>
    !runway p || paint u (p+drift) == paint t p)

private theorem outside_white (t : Table) (p : Point) (hp : p ∉ t.keys) :
    paint t p = false := by
  rw [Std.HashMap.mem_keys] at hp
  simp [paint, Std.HashMap.getElem?_eq_none hp]

theorem overlap_sound {t u : Table} (ha : overlap t u) {p : Point} (hp : runway p) :
    paint u (p+drift) = paint t p := by
  by_cases mem : p ∈ t.keys ++ u.keys.map (· - drift)
  · have eq := List.all_eq_true.mp ha p mem
    simpa [hp] using eq
  · have ht : p ∉ t.keys := fun e => mem (List.mem_append_left _ e)
    have hu : p+drift ∉ u.keys := by
      intro h
      exact mem (List.mem_append_right _ (List.mem_map.mpr ⟨_, h, add_sub_cancel_right _ _⟩))
    rw [outside_white t p ht, outside_white u _ hu]

def standardStep (n : ℕ) (b : Bool) := b == standardBit (29+n)

def cycleCheck (t : Table) (h : Head) : Bool :=
  match walk runway standardStep 104 0 t h with
  | none => false
  | some (u, g) => decide (g.pos = h.pos + drift ∧ g.dir = h.dir) && overlap t u

def Highway (s : State) : Prop :=
  TranslatesFrom s 104 drift ∧ ∀ i, read s i = standardBit (29+i)

theorem cycle_sound {t h} (hc : cycleCheck t h) {s v}
    (ha : Align (fun p => runway p) (paint t) h s v) : Highway s := by
  unfold cycleCheck at hc
  split at hc
  · contradiction
  · next u g hw =>
    obtain ⟨⟨hg, hd⟩, ho⟩ := (show (g.pos = h.pos + drift ∧ g.dir = h.dir) ∧ overlap t u from by
      simpa using hc)
    have next {z : State} {d : Point} (hz : Align (fun p => runway p) (paint t) h z d) :
        Align (fun p => runway p) (paint t) h (run z 104) (drift + d) := by
      have endpose := (walk_sound hw hz).1
      constructor
      · rw [endpose.pos, hg, add_assoc]
      · rw [endpose.dir, hd]
      · intro p hp
        rw [← add_assoc, endpose.board _ (runway_later hp), overlap_sound ho hp]
    have blocks (k : ℕ) :
        Align (fun p => runway p) (paint t) h (run s (104*k)) (k • drift + v) := by
      induction k with
      | zero => simpa [run] using ha
      | succ k ih =>
        rw [Nat.mul_succ, run_add, succ_nsmul, add_comm (k • drift), add_assoc]
        exact next ih
    have claim (j : ℕ) :
        (run s (104+j)).pos = (run s j).pos + drift ∧
        (run s (104+j)).dir = (run s j).dir ∧ read s j = standardBit (29+j) := by
      let k := j/104
      let i := j%104
      have hi : i < 104 := by dsimp [i]; omega
      have hj : j = 104*k + i := by dsimp [k,i]; omega
      obtain ⟨p0, d0, b0⟩ := (walk_sound hw (blocks k)).2 i hi
      obtain ⟨p1, d1, _⟩ := (walk_sound hw (next (blocks k))).2 i hi
      have hb : read (run s (104*k)) i = standardBit (29+i) := by
        simpa [standardStep] using b0
      have hb' : standardBit (29+i) = standardBit (29+j) := by
        unfold standardBit
        rw [show (29+i)%104 = (29+j)%104 by dsimp [i]; omega]
      rw [show 104+j = 104*k+(104+i) by omega, run_add, run_add (run s _), hj, run_add s]
      refine ⟨?_, ?_, ?_⟩
      · rw [p0, p1]; abel
      · exact d1.trans d0.symm
      · unfold read
        rw [run_add]
        simpa [read, hj] using hb.trans hb'
    refine ⟨⟨by decide, by decide, fun j => ⟨(claim j).1, (claim j).2.1, ?_⟩⟩,
      fun j => (claim j).2.2⟩
    rw [(claim (104+j)).2.2, (claim j).2.2]
    unfold standardBit
    rw [show (29+(104+j))%104 = (29+j)%104 by omega]

end Langton.Wave
