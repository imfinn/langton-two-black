import Langton.TileCalculus

/-! # Elementary passages and their arbitrary-length extensions

The prime on a word indicates a left/right reversal of the columns followed
by complementation within each column. We use five short identities and five
more obtained by reversing time and applying this reflection/complement.
All ten are checked independently on literal masks.
-/

namespace Langton.Tile

def A : Word := [22,8]
def X : Word := [11,19]
def Y : Word := [13,21]
def C : Word := [21,25,14]
def B : Word := [23,9,17,7,11]
def A' : Word := [23,9]
def X' : Word := [12,20]
def Y' : Word := [10,18]
def C' : Word := [17,6,10]
def B' : Word := [20,24,14,22,8]

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem entry : Pass (Y ++ [22]) 2 3 .west 14 C (-1) 2 .west := by
  apply sound
  decide +kernel

theorem moveY : Pass Y 1 2 .west 4 X (-1) 2 .west := by
  apply sound
  decide +kernel

theorem center : Pass B 4 2 .west 22 (C' ++ X) 3 1 .east := by
  apply sound
  decide +kernel

theorem moveX : Pass X 0 1 .east 4 Y 2 1 .east := by
  apply sound
  decide +kernel

theorem bounce : Pass (X ++ C) 0 1 .east 26 (C ++ A) (-1) 2 .west := by
  apply sound
  decide +kernel

theorem exitTile : Pass C' 2 2 .west 14 ([9] ++ Y') (-1) 3 .west := by
  apply sound
  decide +kernel

theorem moveX' : Pass X' 1 2 .west 4 Y' (-1) 2 .west := by
  apply sound
  decide +kernel

theorem center' : Pass (X' ++ C) 2 1 .east 22 B' (-1) 2 .west := by
  apply sound
  decide +kernel

theorem moveY' : Pass Y' 0 1 .east 4 X' 2 1 .east := by
  apply sound
  decide +kernel

theorem bounce' : Pass (A' ++ C') 4 2 .west 26 (C' ++ X') 5 1 .east := by
  apply sound
  decide +kernel

def rep (w : Word) (n : ℕ) : Word := (List.replicate n w).flatten

@[simp] theorem rep_zero (w : Word) : rep w 0 = [] := rfl

theorem rep_succ (w : Word) (n : ℕ) : rep w (n+1) = w ++ rep w n := by
  simp [rep, List.replicate_succ]

theorem rep_last (w : Word) (n : ℕ) : rep w (n+1) = rep w n ++ w := by
  induction n with
  | zero => simp [rep_succ]
  | succ n ih => rw [rep_succ, ih, ← List.append_assoc, ← rep_succ, ih]

@[simp] theorem rep_length (w : Word) (n : ℕ) : (rep w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [rep_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem Alen : A.length = 2 := rfl
@[simp] theorem Xlen : X.length = 2 := rfl
@[simp] theorem Ylen : Y.length = 2 := rfl
@[simp] theorem Clen : C.length = 3 := rfl
@[simp] theorem Blen : B.length = 5 := rfl
@[simp] theorem A'len : A'.length = 2 := rfl
@[simp] theorem X'len : X'.length = 2 := rfl
@[simp] theorem Y'len : Y'.length = 2 := rfl
@[simp] theorem C'len : C'.length = 3 := rfl
@[simp] theorem B'len : B'.length = 5 := rfl

end Langton.Tile
