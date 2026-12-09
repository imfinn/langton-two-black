import Langton.WaveTail
import Langton.Markers

/-!
To count defects over an entire lifetime, certify a known tail as well
as the finite prefix.  For the three explicit seeds a half-plane suffices.
All 104 actual steps must stay in it. After translation the two finite
tables must agree there, including any unvisited white squares.
-/

namespace Langton.Markers.Records

open Wave

structure Tail where
  east : Bool
  cut : ℤ
  phase : ℕ

def Tail.shift (a : Tail) : Point := (if a.east then 2 else -2, -2)

def Tail.inside (a : Tail) (p : Point) : Bool :=
  if a.east then decide (a.cut ≤ p.1) else decide (p.1 ≤ a.cut)

theorem Tail.forward (a : Tail) {p : Point} (hp : a.inside p) : a.inside (p + a.shift) := by
  cases he : a.east <;> simp [inside, shift, he] at * <;> omega

def Tail.agree (a : Tail) (t u : Table) : Bool :=
  (t.keys ++ u.keys.map (· - a.shift)).all (fun p =>
    !a.inside p || paint u (p+a.shift) == paint t p)

private theorem white (t : Table) (p : Point) (hp : p ∉ t.keys) : paint t p = false := by
  rw [Std.HashMap.mem_keys] at hp
  simp [paint, Std.HashMap.getElem?_eq_none hp]

theorem Tail.agree_sound {a : Tail} {t u : Table} (ha : a.agree t u)
    {p : Point} (hp : a.inside p) : paint u (p+a.shift) = paint t p := by
  by_cases mem : p ∈ t.keys ++ u.keys.map (· - a.shift)
  · simpa [hp] using List.all_eq_true.mp ha p mem
  · have ht : p ∉ t.keys := fun e => mem (List.mem_append_left _ e)
    have hu : p+a.shift ∉ u.keys := by
      intro h
      exact mem (List.mem_append_right _ (List.mem_map.mpr ⟨_, h, add_sub_cancel_right _ _⟩))
    rw [white t p ht, white u _ hu]

def Tail.test (a : Tail) (i : ℕ) (b : Bool) := b == standardBit (a.phase+i)

def Tail.check (a : Tail) (t : Table) (h : Head) : Bool :=
  match walk a.inside a.test 104 0 t h with
  | none => false
  | some (u,g) => decide (g.pos = h.pos + a.shift ∧ g.dir = h.dir) && a.agree t u

/-- The one-period check implies the exact signed tail forever. -/
theorem Tail.sound {a : Tail} {t : Table} {h : Head} (hc : a.check t h) :
    ∀ i, read (h.state (paint t)) i = standardBit (a.phase+i) := by
  unfold check at hc
  split at hc
  · contradiction
  · next u g hw =>
    obtain ⟨⟨hg,hd⟩, ho⟩ :=
      (show (g.pos = h.pos + a.shift ∧ g.dir = h.dir) ∧ a.agree t u from by simpa using hc)
    have blocks (k : ℕ) : ∃ v,
        Align (fun p => a.inside p) (paint t) h (run (h.state (paint t)) (104*k)) v := by
      induction k with
      | zero => exact ⟨0, by simp [run, Head.state]; exact ⟨by simp, rfl, by simp⟩⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        have last := (walk_sound hw hv).1
        rw [Nat.mul_succ, run_add]
        refine ⟨a.shift + v, ?_⟩
        constructor
        · rw [last.pos, hg, add_assoc]
        · rw [last.dir, hd]
        · intro p hp
          rw [← add_assoc, last.board _ (a.forward hp), agree_sound ho hp]
    intro i
    obtain ⟨v, hv⟩ := blocks (i/104)
    have hb : read (run (h.state (paint t)) (104*(i/104))) (i%104) =
        standardBit (a.phase+i%104) := by
      simpa [test] using ((walk_sound hw hv).2 (i%104) (by omega)).2.2
    unfold read at *
    rw [← run_add, Nat.div_add_mod] at hb
    rw [hb]
    simp only [standardBit, Nat.add_mod_mod]

end Langton.Markers.Records
