import Langton.TileSweeps

/-! # An exact whole-tile crossing with unbounded width -/

namespace Langton.Tile

def initial (n : ℕ) : Word := rep A' (n+1) ++ [17,7,11] ++ rep Y n ++ [22]

def spent (n : ℕ) : Word := [9] ++ rep Y' n ++ [20,24,14] ++ rep A (n+1)

@[simp] theorem initial_len (n : ℕ) : (initial n).length = 4*n+6 := by
  simp [initial]
  omega

theorem lead (k : ℕ) :
    Pass (initial (k+1)) (4*(k:ℤ)+9) 3 .west (4*k+36)
      (mid 0 (k+1)) (2*(k:ℤ)+5) 1 .east := by
  have p := entry.padL (rep A' (k+1) ++ B ++ rep Y k)
  have q := ((westward moveY Ylen k).padL (rep A' (k+1) ++ B)).padR C
  have r := (center.padL (rep A' (k+1))).padR (rep X k ++ C)
  have pq := p.join q (by simp [List.append_assoc]) (by simp; omega)
  have m := pq.join r (by simp [List.append_assoc]) (by simp; omega)
  refine m.shape ?_ (by simp; omega) (by omega) ?_ (by simp; omega)
  · unfold initial
    rw [rep_last A' (k+1), rep_last Y k]
    simp [List.append_assoc, B, A']
  · unfold mid
    rw [rep_succ X k]
    simp [List.append_assoc]

theorem finish (k : ℕ) :
    Pass (mid (k+1) 0) (2*(k:ℤ)+5) 1 .east (4*k+36)
      (spent (k+1)) (-1) 3 .west := by
  have p := (center'.padL (C' ++ rep X' k)).padR (rep A (k+1))
  have q := ((westward moveX' X'len k).padL C').padR (B' ++ rep A (k+1))
  have r := exitTile.padR (rep Y' k ++ B' ++ rep A (k+1))
  have pq := p.join q (by simp [List.append_assoc]) (by simp; omega)
  have m := pq.join r (by simp [List.append_assoc]) (by norm_num)
  refine m.shape ?_ (by simp; omega) (by omega) ?_ rfl
  · unfold mid
    rw [rep_last X' k]
    simp [List.append_assoc]
  · unfold spent
    rw [rep_succ Y' k, rep_succ A (k+1)]
    simp [List.append_assoc, A, B']

theorem passage (n : ℕ) (hn : 1 ≤ n) :
    Pass (initial n) (4*(n:ℤ)+5) 3 .west (8*n*n+52*n+64)
      (spent n) (-1) 3 .west := by
  cases n with
  | zero => omega
  | succ k =>
    have p := (lead k).join (allRounds 0 (k+1)) rfl (by push_cast; ring)
    have m := p.join (finish k) (by rw [zero_add]) (by push_cast; ring)
    exact m.shape rfl (by push_cast; ring) (by ring) rfl rfl

/-- The spent tile starts with mask 9. The ant just arrived from its fourth
bit, which is now black, so its last pre-exit turn was on white. -/
theorem last_white {c : State} {t : ℕ} (n : ℕ) (ht : 0 < t)
    (hv : Holds (run c t) 0 (spent n))
    (hp : (run c t).pos = (-1,3)) (hd : (run c t).dir = .west) :
    read c (t-1) = false := by
  have black : (run c t).board (0,3) = true := by
    have hh := hv 0 (by simp [spent]) 3 (by omega)
    simpa [mask, spent] using hh
  cases t with
  | zero => omega
  | succ t =>
    have hmove : (run c (t+1)).pos = (run c t).pos + vec (run c (t+1)).dir := rfl
    rw [hd, hp] at hmove
    have hold : (run c t).pos = (0,3) := by
      apply Prod.ext <;> simp [Prod.ext_iff, vec] at hmove ⊢ <;> omega
    simp only [Nat.add_sub_cancel, read, hold]
    change (if (0,3) = (run c t).pos then !(run c t).board (0,3)
      else (run c t).board (0,3)) = true at black
    simpa [hold] using black

end Langton.Tile
