import Langton.SharpCore

/-!
# Time reversal for complete row histories

Each local pair of turns is reversible after toggling both read cells.
The reverse of a child request swaps its entry and return. Reversing
a sequence of requests also reverses their order. A partial return
from the child is handled by carrying the rest of the reversed path
as an explicit continuation.
-/
namespace Langton.BoardUpper.Sharp

def rev (w : Word) : Word := w.reverse.map Prod.swap

@[simp] theorem rev_nil : rev [] = [] := rfl

theorem rev_cons (i : Letter) (w : Word) :
    rev (i :: w) = rev w ++ [(i.2,i.1)] := by cases i; simp [rev]

@[simp] theorem rev_append (v w : Word) : rev (v ++ w) = rev w ++ rev v := by
  simp [rev]

@[simp] theorem rev_length (w : Word) : (rev w).length = w.length := by simp [rev]

@[simp] theorem rev_rev (w : Word) : rev (rev w) = w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [rev_cons,rev_append,ih]; rfl

private theorem shift_end (w : Word) (i j : Letter) :
    shift (w ++ [i,j]) = shift (w ++ [i]) ++ [(i.2,j.1)] := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases w with
    | nil => rfl
    | cons k w => simp only [List.cons_append,shift] at ih ⊢; rw [ih]

@[simp] theorem shift_rev (w : Word) : shift (rev w) = rev (shift w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases w with
    | nil => rfl
    | cons j w =>
      rw [rev_cons,rev_cons,List.append_assoc,List.singleton_append,shift_end]
      rw [rev_cons] at ih
      rw [ih,shift,rev_cons]

private theorem toggle_back (m : Mask) (x z : Port) :
    toggle (toggle m x z) z x = m := by
  funext t
  simp only [toggle, or_comm (a := t = z)]
  split <;> simp

private theorem local_back {m : Mask} {x z : Port} {f g : Bool}
    (ha : adjacent m x z f) (hd : dep m x z f = g) :
    adjacent (toggle m x z) z x (!g) ∧ dep (toggle m x z) z x (!g) = !f := by
  subst g
  have dy' : dy (toggle m x z) z (!(dep m x z f)) = !(dy m x f) := by
    simp only [dy,dep,toggle,or_true,↓reduceIte]
    cases f <;> cases m x <;> cases m z <;> rfl
  constructor
  · unfold adjacent at ha ⊢
    rw [dy']
    cases h : dy m x f <;> simp [h] at ha ⊢ <;> omega
  · rw [dep,dy']
    simp only [dy,toggle,true_or,↓reduceIte]
    cases f <;> cases m x <;> rfl

variable {p f g : Bool} {x y z : Port} {m n k : Mask} {w v u : Word}

/-- A reversed path coming to x either returns immediately to its
caller or continues after the reversed child call. -/
private inductive Continuation (p : Bool) (m : Mask) (x : Port) :
    Bool → Port → Mask → Word → Prop
  | done : Continuation p m x true x m []
  | more {y z n w} (hy : oddPort y ≠ p)
      (h : Single (!p) m y false z n w) :
      Continuation p m x false z n ((x,y) :: w)

private theorem undo_pair (hx : oddPort x = p) (hy : oddPort y ≠ p)
    (ha : adjacent m x y f) (hd : dep m x y f = g)
    (tail : Continuation p m x f z n w) :
    Single (!p) (toggle m x y) y (!g) z n w := by
  obtain ⟨a,b⟩ := local_back ha hd
  have y' : oddPort y = !p := by cases p <;> cases h : oddPort y <;> simp_all
  have x' : oddPort x ≠ !p := by rw [hx]; cases p <;> decide
  cases tail with
  | done =>
    have h := Single.ret y' x' a b
    rw [toggle_back] at h
    exact h
  | @more r z n w hr h =>
    have r' : oddPort r = !p := by cases p <;> cases t : oddPort r <;> simp_all
    exact Single.advance y' x' r' a b (by rw [toggle_back]; exact h)

private theorem reverse_aux (head : Single p m x f y n v)
    (tail : Continuation p m x f z k w) :
    Single (!p) n y true z k (rev v ++ w) := by
  induction head generalizing w with
  | ret hx hy ha hd => exact undo_pair hx hy ha hd tail
  | advance hx hy hu ha hd _ ih =>
    have h := undo_pair hx hy ha hd tail
    rw [rev_cons,List.append_assoc,List.singleton_append]
    exact ih (.more hy h)

theorem Single.rev (head : Single p m x true z n v) :
    Single (!p) n z true x m (Sharp.rev v) := by
  simpa using reverse_aux head .done

theorem Feed.append (h : Feed p m w n v) {t : Word} (s : Feed p n u k t) :
    Feed p m (w ++ u) k (v ++ t) := by
  induction h with
  | nil => exact s
  | cons a _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons a (ih s)

theorem Feed.rev (h : Feed p m w n v) :
    Feed (!p) n (Sharp.rev w) m (Sharp.rev v) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    rw [rev_cons,rev_append]
    have h := ih.append (.cons a.rev .nil)
    rwa [List.append_nil] at h

end Langton.BoardUpper.Sharp
