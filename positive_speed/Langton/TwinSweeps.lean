import Langton.TwinLaunch

/-!
# Reversible sweeps carrying repeated diagonal reads

On the right, the middle passage changes B Xᵏ C into F(k) A.
On the left the reflected time reverse changes L H(k) into G X'ᵏ D.
Each extra block adds two twenty-step passages, each with eight equal
pairs wholly inside it. The observation cost ignores all pairs which
straddle the junctions of two passages.
-/
namespace Langton.TwinTile

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def F : ℕ → Word
  | 0 => Y
  | n+1 => Z ++ rep X n ++ C
def H : ℕ → Word
  | 0 => Y'
  | n+1 => G ++ rep X' n ++ Z'

def middleTime (k : ℕ) := if k = 0 then 62 else 40*k + 58
def finishTime (k : ℕ) := if k = 0 then 2 else 6

@[simp] theorem flen (k : ℕ) : (F k).length = 2*k+3 := by
  cases k <;> simp [F]; omega

@[simp] theorem hlen (k : ℕ) : (H k).length = 2*k+3 := by
  cases k <;> simp [H]; omega

theorem startRight : Pass X 0 1 .east 6 B (-1) 2 .west 2 := by
  apply sound; decide +kernel
theorem enterRight : Pass (B ++ X) 0 1 .east 20 (M ++ B) 2 1 .east 8 := by
  apply sound; decide +kernel
theorem endRight : Pass (B ++ C) 0 1 .east 62 (Y ++ A) (-1) 4 .west 32 := by
  apply sound; decide +kernel
theorem returnShort : Pass (M ++ Y) 1 4 .west 16 (Z ++ C) (-1) 4 .west 8 := by
  apply sound; decide +kernel
theorem finishShort : Pass Y 0 3 .east 2 C (-1) 4 .west 0 := by
  apply sound; decide +kernel
theorem finishLong : Pass Z 0 3 .east 6 X (-1) 4 .west 2 := by
  apply sound; decide +kernel

theorem startLeft : Pass D 1 2 .west 6 X' 2 1 .east 2 := by
  apply sound; decide +kernel
theorem againLeft : Pass X' 1 4 .west 6 Z' 2 3 .east 2 := by
  apply sound; decide +kernel
theorem leaveLeft : Pass (D ++ M') 2 1 .east 20 (X' ++ D) 4 1 .east 8 := by
  apply sound; decide +kernel
theorem endLeft : Pass (L ++ Y') 4 4 .west 62 (G ++ D) 5 1 .east 32 := by
  apply sound; decide +kernel
theorem shortLeft : Pass (G ++ Z') 4 4 .west 16 (Y' ++ M') 2 4 .west 8 := by
  apply sound; decide +kernel
theorem longLeft : Pass (X' ++ Z') 3 4 .west 20 (Z' ++ M') 1 4 .west 8 := by
  apply sound; decide +kernel

def changeTime (k : ℕ) := if k = 0 then 16 else 20
theorem returnRight (k : ℕ) :
    Pass (M ++ F k) 1 4 .west (changeTime k) (F (k+1)) (-1) 4 .west 8 := by
  cases k with
  | zero => exact returnShort
  | succ k =>
    have p := shift.padR (rep X k ++ C)
    exact p.shape (by simp [F,List.append_assoc]) rfl rfl
      (by simp [F,rep_succ,List.append_assoc]) rfl le_rfl

theorem finishRight (k : ℕ) :
    Pass (F k) 0 3 .east (finishTime k) (rep X k ++ C) (-1) 4 .west 0 := by
  cases k with
  | zero => exact finishShort
  | succ k =>
    exact (finishLong.padR (rep X k ++ C)).shape (by simp [F,List.append_assoc]) rfl
      rfl (by simp [rep_succ,List.append_assoc]) rfl (by decide)

theorem middleRight (k : ℕ) :
    Pass (B ++ rep X k ++ C) 0 1 .east (middleTime k) (F k ++ A) (-1) 4 .west (16*k+32) := by
  induction k with
  | zero => exact endRight
  | succ k ih =>
    have u := enterRight.padR (rep X k ++ C)
    have v := ih.padL M
    have w := (returnRight k).padR A
    have uv := u.join v (by simp [List.append_assoc]) (by simp)
    have uvw := uv.join w (by simp [List.append_assoc]) (by simp)
    exact uvw.shape (by simp [rep_succ,List.append_assoc]) rfl
      (by unfold middleTime changeTime; by_cases h : k = 0 <;> simp [h]; omega) rfl rfl (by omega)

theorem enterLeft (k : ℕ) :
    Pass (H (k+1)) (2*(k:ℤ)+4) 4 .west (changeTime k)
      (H k ++ M') (2*(k:ℤ)+2) 4 .west 8 := by
  cases k with
  | zero => exact shortLeft.shape rfl (by norm_num) rfl rfl (by norm_num) le_rfl
  | succ k =>
    have p := longLeft.padL (G ++ rep X' k)
    exact p.shape (by simp [H,rep_last,List.append_assoc])
      (by simp; omega) rfl (by simp [H,List.append_assoc]) (by simp; omega) le_rfl

theorem middleLeft (k : ℕ) :
    Pass (L ++ H k) (2*(k:ℤ)+4) 4 .west (middleTime k)
      (G ++ rep X' k ++ D) (2*(k:ℤ)+5) 1 .east (16*k+32) := by
  induction k with
  | zero => exact endLeft.shape rfl (by norm_num) rfl rfl (by norm_num) (by decide)
  | succ k ih =>
    have u := (enterLeft k).padL L
    have v := ih.padR M'
    have w := leaveLeft.padL (G ++ rep X' k)
    have uv := u.join v (by simp [List.append_assoc]) (by simp; omega)
    have uvw := uv.join w (by simp [List.append_assoc]) (by simp; omega)
    exact uvw.shape rfl (by simp; omega)
      (by unfold middleTime changeTime; by_cases h : k = 0 <;> simp [h]; omega)
      (by simp [rep_last,List.append_assoc]) (by simp; omega) (by omega)

end Langton.TwinTile
