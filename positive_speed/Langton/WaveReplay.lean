import Langton.WaveCut

/-!
Executable local replay. A finite table represents an unbounded board,
with white at every missing key. Its use for fast lookup is justified by
the insertion lemma below. Neither crossing signs nor update colors are
supplied by the trace.
-/

namespace Langton.Wave

abbrev Table := Std.HashMap Point Bool

def paint (t : Table) : Paint := fun p => t[p]?.getD false

def flipAt (t : Table) (p : Point) : Table := t.insert p (!(paint t p))

theorem paint_flip (t : Table) (p : Point) : paint (flipAt t p) = flip (paint t) p := by
  funext q
  by_cases e : p = q
  · subst q
    simp [paint, flipAt, flip]
  · simp [paint, flipAt, flip, Std.HashMap.getElem?_insert, e, Ne.symm e]

def checkBit (h : Head) (b : Bool) : Bool :=
  match h.phase with
  | none => true
  | some i => b == waveBit i

theorem checkBit_spec {h : Head} {b : Bool} (hb : checkBit h b) :
    ∀ i, h.phase = some i → b = waveBit i := by
  intro i hi
  simpa [checkBit, hi] using hb

/-- One tail-recursive traversal of an initially prescribed region.
Absent periods are accepted only at their recorded outgoing heads.
The composition theorem supplies their actual reads from the neighbouring region. -/
def replay (inside : Point → Bool) :
    ℕ → Table → Head → ℕ → ℕ → List Head → List Head → Option Table
  | 0, _, _, _, _, _, _ => none
  | fuel+1, t, h, a, n, e, w =>
    if a = 0 ∧ n = 0 ∧ e = [] ∧ w = [h] then some t
    else if inside h.pos then
      if a = 0 ∧ h.phase = none ∧ h.dir = .west then
        replay inside fuel t h.start a n e w
      else if h.cost ≤ a ∧ h.gain ≤ n ∧ checkBit h (paint t h.pos) ∧
          (a - h.cost = 0 → h.phase = none → (h.move (paint t h.pos)).dir = .west →
            paint t h.pos = true) then
        replay inside fuel (flipAt t h.pos) (h.move (paint t h.pos))
          (a - h.cost) (n - h.gain) e w
      else none
    else if h.dir = .north ∨ h.dir = .east then
      match e with
      | g :: k :: tail =>
        if g = h then replay inside fuel t k a n tail w else none
      | _ => none
    else
      match w with
      | g :: k :: tail =>
        if g = h then replay inside fuel t k a n e tail else none
      | _ => none

theorem replay_sound {inside : Point → Bool} {fuel t h a n e w out}
    (ok : replay inside fuel t h a n e w = some out) :
    Script (fun p => inside p) (paint out) (paint t) h a n e w := by
  induction fuel generalizing t h a n e w with
  | zero => simp [replay] at ok
  | succ fuel ih =>
    unfold replay at ok
    split at ok
    · next hc =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      obtain rfl := Option.some.inj ok
      exact .done
    · split at ok
      · next loc =>
        split at ok
        · next hstart => exact .start hstart.2 (ih ok)
        · split at ok
          · next guard =>
            obtain ⟨ha, hn, hv, hb⟩ := guard
            have rest := ih ok
            rw [paint_flip] at rest
            simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hn] using
              Script.move (D := fun p => inside p) loc ⟨checkBit_spec hv, hb⟩ rest
          · contradiction
      · split at ok
        · split at ok
          · split at ok
            · next eq => subst_vars; exact .east (ih ok)
            · contradiction
          · contradiction
        · split at ok
          · split at ok
            · next eq => subst_vars; exact .west (ih ok)
            · contradiction
          · contradiction

end Langton.Wave
