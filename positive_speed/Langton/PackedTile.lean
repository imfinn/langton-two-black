import Langton.TwinPassage

/-!
# Seven-row passage with a black lower edge

Replace the first copy of L by A. This paints just the two low bits
needed to finish a continuous black run at the left of the exit.
The entry sweep stops short of those columns. Only the final left turn
needs a new local check. The remaining sweeps reuse the original rules.
-/
namespace Langton.Packed
open TwinTile

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The output of the last left turn has the two extra black cells. -/
private def endCap : Word := [79,31,63]

private def cap : ℕ → Word
  | 0 => endCap
  | k+1 => A ++ rep L k ++ G

@[simp] private theorem cap_length (k : ℕ) : (cap k).length = 2*k+3 := by
  cases k <;> simp [cap,endCap]; omega

private def phase (j k : ℕ) := cap k ++ rep X' j ++ D ++ rep X k ++ C ++ rep A j

private def initial (n : ℕ) := A ++ rep L n ++ G ++ rep M n ++ V

private theorem initial_length (n : ℕ) : (initial n).length = 4*n+8 := by
  simp [initial]; omega

private theorem entry (k : ℕ) :
    Pass (rep M (k+1) ++ V) (2*(k:ℤ)+4) 5 .west (20*k+30)
      (Z ++ rep X k ++ C) (-1) 4 .west 0 := by
  have start : Pass (M ++ V) 4 5 .west 30 (Z ++ C) (-1) 4 .west 0 := by
    apply sound; decide +kernel
  have sweep (i : ℕ) :
      Pass (rep M i ++ Z) (2*(i:ℤ)-1) 4 .west (20*i) (Z ++ rep X i) (-1) 4 .west 0 := by
    induction i with
    | zero => simpa using idle Z (-1) 4 .west
    | succ i ih =>
      have h := (TwinTile.shift.padL (rep M i)).join (ih.padR X)
        (by simp [List.append_assoc]) (by simp; omega)
      exact h.shape (by rw [rep_last]; simp [List.append_assoc]) (by simp; omega)
        (by omega) (by rw [rep_last]; simp [List.append_assoc]) rfl (by omega)
  have h := (start.padL (rep M k)).join ((sweep k).padR C)
    (by simp [List.append_assoc]) (by simp; omega)
  exact h.shape (by rw [rep_last]; simp [List.append_assoc]) (by simp; omega)
    (by omega) rfl rfl (by omega)

private theorem launch (n : ℕ) (hn : 1 ≤ n) :
    Pass (initial n) (4*(n:ℤ)+7) 5 .west (20*n+80) (phase 0 n) (2*(n:ℤ)+5) 1 .east 0 := by
  have turn : Pass (L ++ G ++ Z) 4 4 .west 70 (G ++ D ++ X) 5 1 .east 0 := by
    apply sound; decide +kernel
  cases n with
  | zero => omega
  | succ k =>
    have h := ((entry k).padL (A ++ rep L k ++ L ++ G)).join
      ((turn.padR (rep X k ++ C)).padL (A ++ rep L k))
      (by simp [List.append_assoc]) (by simp; omega)
    exact h.shape (by simp [initial,rep_last L k,List.append_assoc]) (by simp; omega)
      (by omega) (by simp [phase,cap,rep_succ X k,List.append_assoc]) (by simp; omega) (by omega)

private theorem lastTurn : Pass (A ++ Y') 4 4 .west 62 (endCap ++ D) 5 1 .east 32 := by
  apply sound
  decide +kernel

private theorem leftPass (j k : ℕ) :
    Pass (A ++ rep L k ++ H j) (2*((j:ℤ)+k)+4) 4 .west (middleTime j)
      (cap k ++ rep X' j ++ D) (2*((j:ℤ)+k)+5) 1 .east (16*j+32) := by
  induction j with
  | zero =>
    cases k with
    | zero =>
      exact lastTurn.shape rfl (by norm_num) rfl rfl (by norm_num) (by decide)
    | succ k =>
      exact (endLeft.padL (A ++ rep L k)).shape
        (by simp [H,rep_last L k,List.append_assoc]) (by simp; omega) rfl
        (by simp [cap,List.append_assoc]) (by simp; omega) (by decide)
  | succ j ih =>
    have u := (enterLeft j).padL (A ++ rep L k)
    have v := ih.padR M'
    have w := leaveLeft.padL (cap k ++ rep X' j)
    have uv := u.join v (by simp [List.append_assoc]) (by simp; omega)
    have uvw := uv.join w (by simp [List.append_assoc]) (by simp; omega)
    exact uvw.shape rfl (by simp; omega)
      (by unfold middleTime changeTime; by_cases h : j = 0 <;> simp [h]; omega)
      (by simp [rep_last,List.append_assoc]) (by simp; omega) (by omega)

private def rear (j k : ℕ) := cap (k+1) ++ rep X' j

private theorem round (j k : ℕ) :
    Pass (phase j (k+1)) (2*((j:ℤ)+k)+7) 1 .east (40*(j+k+1)+140)
      (phase (j+1) k) (2*((j:ℤ)+k)+7) 1 .east (16*(j+k+1)+70) := by
  have u := (startRight.padL (rear j k ++ D)).padR (rep X k ++ C ++ rep A j)
  have v := (startLeft.padL (rear j k)).padR (B ++ rep X k ++ C ++ rep A j)
  have w := ((middleRight k).padL (rear j k ++ X')).padR (rep A j)
  have p := (againLeft.padL (rear j k)).padR (F k ++ A ++ rep A j)
  have q := ((finishRight k).padL (rear j k ++ Z')).padR (A ++ rep A j)
  have r := (leftPass (j+1) k).padR (rep X k ++ C ++ A ++ rep A j)
  have uv := u.join v (by simp [List.append_assoc]) (by simp; omega)
  have uvw := uv.join w (by simp [List.append_assoc]) (by simp)
  have a := uvw.join p (by simp [List.append_assoc]) (by simp; omega)
  have b := a.join q (by simp [List.append_assoc]) (by simp)
  have c := b.join r (by simp [rear,H,cap,List.append_assoc]) (by simp [rear]; omega)
  exact c.shape (by simp [rear,phase,rep_succ X k,List.append_assoc]) (by simp [rear]; omega)
    (by unfold middleTime finishTime; by_cases h : k = 0 <;> simp [h] <;> omega)
    (by simp [phase,rep_succ A j,List.append_assoc]) (by simp; omega) (by omega)

private theorem rounds (j k : ℕ) :
    Pass (phase j k) (2*((j:ℤ)+k)+5) 1 .east (k*(40*(j+k)+140))
      (phase (j+k) 0) (2*((j:ℤ)+k)+5) 1 .east (k*(16*(j+k)+70)) := by
  induction k generalizing j with
  | zero => simpa using idle (phase j 0) (2*(j:ℤ)+5) 1 .east
  | succ k ih =>
    have p := (round j k).join (ih (j+1)) rfl (by push_cast; ring)
    exact p.shape rfl (by push_cast; ring) (by ring)
      (by rw [show j+1+k = j+(k+1) by omega]) (by push_cast; ring) (by apply le_of_eq; ring)

private theorem pass (n : ℕ) (hn : 1 ≤ n) :
    Pass (initial n) (4*(n:ℤ)+7) 5 .west (40*n^2+160*n+83)
      (endCap ++ rep X' n ++ [33,84,67,97,49] ++ rep A n)
      (2*(n:ℤ)+4) (-1) .south (n*(16*n+70)) := by
  have landing := (terminal.padL (endCap ++ rep X' n)).padR (rep A n)
  have p := (launch n hn).join (rounds 0 n) rfl (by simp)
  have q := p.join landing (by simp [phase,cap,List.append_assoc]) (by simp [endCap]; omega)
  exact q.shape rfl rfl (by ring) rfl (by simp [endCap]; omega) (by simp)

private theorem black (n : ℕ) (s : State)
    (h : Holds s 0 (endCap ++ rep X' n ++ [33,84,67,97,49] ++ rep A n))
    (x : ℤ) (hx : 0 ≤ x) (hx' : x < 2*(n:ℤ)+4) : s.board (x,0) = true := by
  let front := endCap ++ rep X' n ++ [33]
  have hc : Holds s 0 (front ++ ([84,67,97,49] ++ rep A n)) := by
    simpa [front,List.append_assoc] using h
  have hf := ((holds_append ..).mp hc).1
  have hrep (k c : ℕ) (hc : c ∈ rep X' k) : c.testBit 0 = true := by
    induction k with
    | zero => simp at hc
    | succ k ih =>
      rw [rep_succ,List.mem_append] at hc
      rcases hc with hc | hc
      · simp [X'] at hc
        rcases hc with rfl | rfl <;> decide
      · exact ih hc
  have all (c : ℕ) (hc : c ∈ front) : c.testBit 0 = true := by
    unfold front at hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · simp [endCap] at hc
        rcases hc with rfl | rfl | rfl <;> decide
      exact hrep n c hc
    · simp at hc
      subst c
      decide
  have hi : x.toNat < front.length := by simp [front,endCap]; omega
  have hb := hf _ hi 0 (by decide)
  simpa [mask,List.getElem?_eq_getElem hi,Int.toNat_of_nonneg hx,all _ (List.getElem_mem hi)] using hb

/-- A complete seven-row run leaving a continuous black strip for the next connector. -/
theorem tile (n : ℕ) (hn : 1 ≤ n) :
    ∃ ink : Point → Bool, ∀ s : State, s.pos = (4*(n:ℤ)+7,5) → s.dir = .west →
      (∀ z, Stack.Rect 0 0 (4*(n:ℤ)+8) 7 z → s.board z = ink z) →
      (∀ i < 40*n^2+160*n+83, Stack.Rect 0 0 (4*(n:ℤ)+8) 7 (run s i).pos) ∧
      (run s (40*n^2+160*n+83)).pos = (2*(n:ℤ)+4,-1) ∧
      (run s (40*n^2+160*n+83)).dir = .south ∧
      ∀ x : ℤ, 0 ≤ x → x < 2*(n:ℤ)+4 → (run s (40*n^2+160*n+83)).board (x,0) = true := by
  refine ⟨fun z => color (initial n) z.1 z.2, ?_⟩
  intro s hp hd hb
  have hu : Holds s 0 (initial n) := by
    intro i hi j hj
    rw [initial_length] at hi
    have here : Stack.Rect 0 0 (4*(n:ℤ)+8) 7 (i,j) := by simp [Stack.Rect]; omega
    simpa [color] using hb _ here
  obtain ⟨path,h, pos,dir,_⟩ := (pass n hn).go s 0 hu (by simpa using hp) hd
  exact ⟨by simpa [Inside,Stack.Rect,initial_length] using path,by simpa using pos,dir,black n _ h⟩

end Langton.Packed
