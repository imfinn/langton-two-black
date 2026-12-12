import Langton.TwinSweeps
import Langton.TwinRoute

/-!
# A full seven-row passage
A round transfers one block between arms, coming back to the same position
and heading. If n is the sum of the two arm lengths in blocks, each of the
n rounds lasts 40n + 140 steps and has at least 16n + 70 equal pairs.
-/

namespace Langton.TwinTile
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def rear (j k : ℕ) := rep L (k+1) ++ G ++ rep X' j

theorem round (j k : ℕ) :
    Pass (mid j (k+1)) (2*((j:ℤ)+k)+7) 1 .east (40*(j+k+1)+140)
      (mid (j+1) k) (2*((j:ℤ)+k)+7) 1 .east (16*(j+k+1)+70) := by
  have u := (startRight.padL (rear j k ++ D)).padR (rep X k ++ C ++ rep A j)
  have v := (startLeft.padL (rear j k)).padR (B ++ rep X k ++ C ++ rep A j)
  have w := ((middleRight k).padL (rear j k ++ X')).padR (rep A j)
  have p := (againLeft.padL (rear j k)).padR (F k ++ A ++ rep A j)
  have q := ((finishRight k).padL (rear j k ++ Z')).padR (A ++ rep A j)
  have r := ((middleLeft (j+1)).padL (rep L k)).padR (rep X k ++ C ++ A ++ rep A j)
  have uv := u.join v (by simp [List.append_assoc]) (by simp; omega)
  have uvw := uv.join w (by simp [List.append_assoc]) (by simp)
  have a := uvw.join p (by simp [List.append_assoc]) (by simp; omega)
  have b := a.join q (by simp [List.append_assoc]) (by simp)
  have c := b.join r (by simp [rear,H,rep_last L k,List.append_assoc]) (by simp [rear]; omega)
  exact c.shape (by simp [rear,mid,rep_succ X k,List.append_assoc]) (by simp [rear]; omega)
    (by unfold middleTime finishTime; by_cases h : k = 0 <;> simp [h] <;> omega)
    (by simp [mid,rep_succ A j,List.append_assoc]) (by simp; omega) (by omega)

theorem rounds (j k : ℕ) :
    Pass (mid j k) (2*((j:ℤ)+k)+5) 1 .east (k*(40*(j+k)+140))
      (mid (j+k) 0) (2*((j:ℤ)+k)+5) 1 .east (k*(16*(j+k)+70)) := by
  induction k generalizing j with
  | zero => simpa using idle (mid j 0) (2*(j:ℤ)+5) 1 .east
  | succ k ih =>
    have p := (round j k).join (ih (j+1)) rfl (by push_cast; ring)
    exact p.shape rfl (by push_cast; ring) (by ring)
      (by rw [show j+1+k = j+(k+1) by omega]) (by push_cast; ring) (by apply le_of_eq; ring)

theorem terminal : Pass (D ++ C) 2 1 .east 3 [33,84,67,97,49] 1 (-1) .south 0 := by
  apply sound
  decide +kernel

def seed (n : ℕ) := rep L (n+1) ++ G ++ rep M n ++ V

theorem seed_length (n : ℕ) : (seed n).length = 4*n+8 := by simp [seed]; omega

theorem pass (n : ℕ) (hn : 1 ≤ n) :
    Pass (seed n) (4*(n:ℤ)+7) 5 .west (40*n^2+160*n+83)
      (G ++ rep X' n ++ [33,84,67,97,49] ++ rep A n)
      (2*(n:ℤ)+4) (-1) .south (n*(16*n+70)) := by
  have landing := (terminal.padL (G ++ rep X' n)).padR (rep A n)
  have p := (launch n hn).join (rounds 0 n) rfl (by simp)
  have q := p.join landing (by simp [mid,List.append_assoc]) (by simp; omega)
  exact q.shape rfl rfl (by ring) rfl (by simp; omega) (by simp)

theorem route (n : ℕ) (hn : 1 ≤ n) :
    Twin.Route (Stack.Rect 0 0 (4*(n:ℤ)+8) 7) (4*(n:ℤ)+7,5) .west
      (2*(n:ℤ)+4,-1) .south (40*n^2+160*n+83) (n*(16*n+70)) := by
  refine ⟨fun z => color (seed n) z.1 z.2, ?_⟩
  intro s hp hd hb
  have hu : Holds s 0 (seed n) := by
    intro i hi j hj
    rw [seed_length] at hi
    have here : Stack.Rect 0 0 (4*(n:ℤ)+8) 7 (i,j) := by simp [Stack.Rect]; omega
    simpa [color] using hb _ here
  obtain ⟨path,_,pos,dir,hits⟩ := (pass n hn).go s 0 hu (by simpa using hp) hd
  exact ⟨by simpa [Inside,Stack.Rect,seed_length] using path,by simpa using pos,dir,hits⟩

end Langton.TwinTile
