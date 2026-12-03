import FiveRow.LocalCore

namespace FiveRow
namespace Symbolic

/-- A nonnegative affine repetition count in two independent natural parameters. -/
structure Aff where
  c : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def Aff.val (p : Aff) (u v : Nat) := p.c + p.a * u + p.b * v
abbrev Blocks (α : Type) := List (List α × Aff)
def expand {α : Type} (u v : Nat) (s : Blocks α) : List α :=
  s.flatMap fun (w, e) => wordPow w (e.val u v)

@[simp] theorem wordPow_zero (w : List α) : wordPow w 0 = [] := rfl
@[simp] theorem wordPow_succ (w : List α) (n : Nat) :
    wordPow w (n+1) = w ++ wordPow w n := rfl
theorem wordPow_add (w : List α) (n k : Nat) :
    wordPow w (n+k) = wordPow w n ++ wordPow w k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

theorem replay_append (m : Nat) (a b : List Nat) :
    replay m (a ++ b) =
      ((replay (replay m a).1 b).1, (replay m a).2 ++ (replay (replay m a).1 b).2) := by
  induction a generalizing m with
  | nil => simp [replay]
  | cons d ds ih => simp [replay, ih]

theorem replay_loop (m : Nat) (w : List Nat) (h : (replay m w).1 = m) (k : Nat) :
    replay m (wordPow w k) = (m, wordPow (replay m w).2 k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow_succ, replay_append, h, ih]; rfl

def dyn (e : Aff) : Aff := ⟨0,e.a,e.b⟩
def one : Aff := ⟨1,0,0⟩
def static (e : Aff) : Bool := e.a == 0 && e.b == 0

/-- Simulate constant prefixes. A parameter-dependent tail must fix the column mask. -/
def shape (m : Nat) : Blocks Nat → Nat × Blocks Tx
  | [] => (m, [])
  | (w,e) :: s =>
    let p := replay m (wordPow w e.c)
    let q := replay p.1 w
    let tail := shape p.1 s
    (tail.1, (p.2,one) :: (q.2,dyn e) :: tail.2)

def stable (m : Nat) : Blocks Nat → Bool
  | [] => true
  | (w,e) :: s =>
    let p := replay m (wordPow w e.c)
    (static e || (replay p.1 w).1 == p.1) && stable p.1 s

theorem shape_sound (m : Nat) (s : Blocks Nat) (u v : Nat) (h : stable m s = true) :
    replay m (expand u v s) = ((shape m s).1, expand u v (shape m s).2) := by
  induction s generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,e⟩ := x
    let p := replay m (wordPow w e.c)
    have hs : (static e = true ∨ (replay p.1 w).1 = p.1) ∧ stable p.1 xs = true := by
      simpa [stable, p] using h
    have hl : replay p.1 (wordPow w ((dyn e).val u v)) =
        (p.1, wordPow (replay p.1 w).2 ((dyn e).val u v)) := by
      rcases hs.1 with hc | hc
      · simp [static] at hc
        simp [dyn, Aff.val, hc.1, hc.2, replay, wordPow]
      · exact replay_loop _ _ hc _
    have he : e.val u v = e.c + (dyn e).val u v := by simp [Aff.val,dyn,Nat.add_assoc]
    change replay m (wordPow w (e.val u v) ++ expand u v xs) = _
    rw [he,wordPow_add,List.append_assoc,replay_append]
    change ((replay p.1 (wordPow w ((dyn e).val u v) ++ expand u v xs)).1,
      p.2 ++ (replay p.1 (wordPow w ((dyn e).val u v) ++ expand u v xs)).2) = _
    rw [replay_append, hl]
    simp [shape, expand, one, Aff.val, p, List.append_assoc]
    exact ⟨congrArg Prod.fst (ih _ hs.2), congrArg Prod.snd (ih _ hs.2)⟩

def edgeShape (right : Bool) (s : Blocks Tx) : Blocks Nat :=
  s.map fun (w,e) => (w.flatMap (edgeEvent right),e)

theorem flatMap_pow {α β : Type} (f : α → List β) (w : List α) (n : Nat) :
    (wordPow w n).flatMap f = wordPow (w.flatMap f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem edgeShape_sound (right : Bool) (s : Blocks Tx) (u v : Nat) :
    (expand u v s).flatMap (edgeEvent right) = expand u v (edgeShape right s) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,e⟩ := x
    simp_all [expand,edgeShape,flatMap_pow]

end Symbolic
end FiveRow
