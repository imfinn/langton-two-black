import FiveRow.Order
import FiveRow.Profile

namespace FiveRow

structure LocalOrder (c : Col) (enter : Bool) (exit : Option Bool) : Prop where
  ordered : Ordered (records c)
  first : ∀ t ts, records c = t :: ts → decide (t.input < 5) = enter
  last : ∀ ts t, records c = ts ++ [t] → t.output.map (fun d => decide (d < 5)) = exit

namespace Symbolic

/-- The state records the direction of the next permitted arrival. -/
abbrev Dir := Option Bool
def nextDir (t : Tx) : Dir := t.output.map (fun d => !(decide (d < 5)))

def walk (d : Dir) : List Tx → Option Dir
  | [] => some d
  | t :: ts => if d = some (decide (t.input < 5)) then walk (nextDir t) ts else none

theorem walk_append (d : Dir) (l r : List Tx) :
    walk d (l ++ r) = (walk d l).bind (fun e => walk e r) := by
  induction l generalizing d with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append,walk]; split <;> simp [ih]

theorem walk_first {d e : Dir} {t : Tx} {ts : List Tx}
    (h : walk d (t::ts) = some e) : d = some (decide (t.input < 5)) := by
  unfold walk at h
  split at h <;> simp_all

theorem walk_ordered {d e : Dir} {ts : List Tx} (h : walk d ts = some e) : Ordered ts := by
  induction ts generalizing d with
  | nil => trivial
  | cons t ts ih =>
    cases ts with
    | nil => trivial
    | cons u us =>
      have ht := walk_first h
      have hu : walk (nextDir t) (u::us) = some e := by simpa [walk,ht] using h
      have hn := walk_first hu
      refine ⟨?_,ih hu⟩
      cases ho : t.output with
      | none => simp [nextDir,ho] at hn
      | some z =>
        refine ⟨z, rfl, ?_⟩
        by_cases hz : z < 5 <;> by_cases hv : u.input < 5 <;>
          simp_all [nextDir]
        omega

theorem walk_last {d e : Dir} {ts : List Tx} {t : Tx}
    (h : walk d (ts ++ [t]) = some e) : nextDir t = e := by
  rw [walk_append] at h
  cases hw : walk d ts with
  | none => simp [hw] at h
  | some x =>
    simp only [hw,Option.some_bind] at h
    have ha := walk_first h
    simpa [walk,ha] using h

theorem walk_pow_fixed (d : Dir) (w : List Tx) (h : walk d w = some d) (k : Nat) :
    walk d (wordPow w k) = some d := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walk_append,h,ih]

/-- After the constant prefix, allow zero repeats or one repeat followed by a loop. -/
def orderCheck (d goal : Dir) : Blocks Tx → Bool
  | [] => d == goal
  | (w,e)::s =>
    match walk d (wordPow w e.c) with
    | none => false
    | some d' => orderCheck d' goal s &&
        (static e ||
          match walk d' w with
          | none => false
          | some q => (walk q w == some q) && orderCheck q goal s)

theorem orderCheck_sound {d goal : Dir} {s : Blocks Tx} (h : orderCheck d goal s)
    (u v : Nat) : walk d (expand u v s) = some goal := by
  induction s generalizing d with
  | nil => simpa [orderCheck,expand,walk] using h
  | cons x xs ih =>
    rcases x with ⟨w,e⟩
    cases hp : walk d (wordPow w e.c) with
    | none => simp [orderCheck,hp] at h
    | some d' =>
      simp only [orderCheck,hp,Bool.and_eq_true,Bool.or_eq_true] at h
      have he : e.val u v = e.c + (dyn e).val u v := by simp [dyn,Aff.val,Nat.add_assoc]
      change walk d (wordPow w (e.val u v) ++ expand u v xs) = some goal
      rw [he,wordPow_add,List.append_assoc,walk_append,hp,Option.some_bind]
      by_cases hz : (dyn e).val u v = 0
      · simpa [hz] using ih h.1
      · rcases h.2 with hs | hs
        · simp [static] at hs
          simp [dyn,Aff.val,hs.1,hs.2] at hz
        · cases hw : walk d' w with
          | none => simp [hw] at hs
          | some q =>
            simp [hw] at hs
            obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
            rw [hk, wordPow_succ,List.append_assoc,walk_append,hw,Option.some_bind,
              walk_append,walk_pow_fixed _ _ hs.1,Option.some_bind]
            exact ih hs.2

def orderCert (f : Family) (enter : Bool) (exit : Option Bool) := valid f &&
  orderCheck (some enter) (exit.map (!·)) (shape (profile f).1 (profile f).2).2

theorem localOrder_sound (f : Family) (enter : Bool) (exit : Option Bool)
    (ha : AffineFamily f) (h : orderCert f enter exit) (u v : Nat) :
    LocalOrder (f u v) enter exit := by
  simp only [orderCert,Bool.and_eq_true] at h
  have hr : records (f u v) = expand u v (shape (profile f).1 (profile f).2).2 := by
    rw [← ha u v, records_realize _ _ _ h.1]
  have hw := orderCheck_sound h.2 u v
  rw [← hr] at hw
  refine ⟨walk_ordered hw, ?_, ?_⟩
  · intro t ts he
    rw [he] at hw
    exact (Option.some.inj (walk_first hw)).symm
  · intro ts t he
    rw [he] at hw
    have hl := walk_last hw
    cases ho : t.output <;> cases exit <;> simp_all [nextDir]

end Symbolic
end FiveRow
