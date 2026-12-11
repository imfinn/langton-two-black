import Langton.BoardLowerCalls

/-! # The finite end pieces and the moving reflectors -/

namespace Langton.Tile.Arms

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

def lCap : Word := [8,22,12,22,9]
def lOne : Word := [8,22,12,16,6,10,12,20]
def lTwo : Word := [8,22,18,28,12,20,12,20]
def lThree : Word := [2,1,9,28,12,20,12,20]
def lEnd : Word := [2,1,15,28,12,20,12,20]

theorem left1 : West (lCap ++ C') 26 lOne := by
  apply sound
  decide +kernel
theorem left2 : West lOne 42 lTwo := by
  apply sound
  decide +kernel
theorem left3 : West lTwo 42 lThree := by
  apply sound
  decide +kernel
theorem left4 : West lThree 22 lEnd := by
  apply sound
  decide +kernel

def rCap : Word := [11,19,2,16,30,12]
def rOne : Word := [11,19,2,22,30,12]
def rTwo : Word := [11,19,2,13,9,6]
def rEnd : Word := [19,9,6]

theorem right1 : East rCap 14 rOne := by
  apply sound
  decide +kernel
theorem right2 : East rOne 34 rTwo := by
  apply sound
  decide +kernel
theorem right3 : East rTwo 34 (C ++ rEnd) := by
  apply sound
  decide +kernel
theorem right4 : East (Y' ++ C) 26 B' := by
  apply sound
  decide +kernel

def L (n j : ℕ) : Word := lCap ++ rep A' n ++ C' ++ rep X' j

def R (n j : ℕ) : Word := Y' ++ (rep X n ++ C ++ rep A j ++ rEnd)

def startR (n : ℕ) : Word := Y' ++ (rep X n ++ rCap)

def armTime (n : ℕ) : ℕ := 4*n*n + 54*n + 132

/-- Advance the left reflector once. The end cap stays out of range. -/
theorem leftAdvance (n j : ℕ) : West (L (n+1) j) (26+8*j) (L n (j+1)) := by
  have p := (bounceLeft j).padL (lCap ++ rep A' n)
  unfold West
  refine p.shape ?_ ?_ rfl ?_ ?_
  · unfold L
    rw [rep_last]
    simp [List.append_assoc]
  · simp [L]; omega
  · simp [L, List.append_assoc]
  · simp [L]; omega

/-- Advance the right reflector once, including both door crossings. -/
theorem rightAdvance (n j : ℕ) : East (R (n+1) j) (26+8*n+8) (R n (j+1)) := by
  have p := (bounceRight n).padR (rep A j ++ rEnd)
  have q : East (rep X (n+1) ++ C ++ rep A j ++ rEnd) (26+8*n)
      (rep X n ++ C ++ rep A (j+1) ++ rEnd) :=
    p.shape (by simp [List.append_assoc]) rfl rfl
      (by rw [rep_succ]; simp [List.append_assoc]) rfl
  exact rightDoor q

/-- The west arm ends with four cap calls. -/
theorem leftListExact (n j : ℕ) :
    Calls West (n+4) (armTime n + 8*(n+4)*j) (L n j) (lEnd ++ rep X' (n+j)) := by
  induction n generalizing j with
  | zero =>
    have h := Calls.cons (extendWest left1 j) (Calls.cons (extendWest left2 j)
      (Calls.cons (extendWest left3 j) (Calls.cons (extendWest left4 j) (Calls.nil _))))
    rw [show L 0 j = (lCap ++ C') ++ rep X' j by simp [L]]
    rw [zero_add j]
    rw [show armTime 0 + 8*(0+4)*j =
      (26+8*j)+((42+8*j)+((42+8*j)+((22+8*j)+0))) by unfold armTime; ring]
    exact h
  | succ n ih =>
    have h := ih (j+1)
    rw [show n + (j+1) = n+1+j by omega] at h
    rw [show armTime (n+1) + 8*(n+1+4)*j =
      (26+8*j) + (armTime n + 8*(n+4)*(j+1)) by unfold armTime; ring]
    exact Calls.cons (leftAdvance n j) h

theorem leftList (n j : ℕ) : ∃ w,
    Calls West (n+4) (armTime n + 8*(n+4)*j) (L n j) w :=
  ⟨_, leftListExact n j⟩

theorem rightReflectors (n j : ℕ) : ∃ w,
    Calls East (n+1) (4*n*n+30*n+26) (R n j) w := by
  induction n generalizing j with
  | zero =>
    have p := Pass.padR right4 (rep A j ++ rEnd)
    have q : East (R 0 j) 26 (B' ++ (rep A j ++ rEnd)) :=
      p.shape (by simp [R, List.append_assoc]) rfl rfl rfl rfl
    have h := Calls.cons q (Calls.nil _)
    exact ⟨_, h⟩
  | succ n ih =>
    obtain ⟨w, h⟩ := ih (j+1)
    refine ⟨w, ?_⟩
    rw [show 4*(n+1)*(n+1)+30*(n+1)+26 =
      (26+8*n+8) + (4*n*n+30*n+26) by ring]
    exact Calls.cons (rightAdvance n j) h

/-- The east arm starts with three cap calls. -/
theorem rightList (n : ℕ) : ∃ w, Calls East (n+4) (armTime n) (startR n) w := by
  obtain ⟨w, h⟩ := rightReflectors n 0
  rw [show R n 0 = Y' ++ (rep X n ++ (C ++ rEnd)) by simp [R, List.append_assoc]] at h
  refine ⟨w, ?_⟩
  rw [show armTime n = (14+8*n+8)+((34+8*n+8)+((34+8*n+8)+(4*n*n+30*n+26)))
    by unfold armTime; ring]
  exact Calls.cons (rightDoor (extendEast right1 n)) (Calls.cons (rightDoor (extendEast right2 n))
    (Calls.cons (rightDoor (extendEast right3 n)) h))

end Langton.Tile.Arms
