import Langton.TileBlocks

/-! # Composing the tile

The two outside sweeps feed a moving pair of three-column reflectors. Each
round advances both reflectors by two columns. The distance on one side
increases by exactly the amount it decreases on the other.
-/

namespace Langton.Tile

variable {u v u' v' w : Word} {a b e f a' e' h j : ℤ} {d g l : Dir} {t s : ℕ}

/-- Change parentheses and use arithmetically equivalent endpoints. -/
theorem Pass.shape (p : Pass u a b d t v e f g)
    (hu : u = u') (ha : a = a') (ht : t = s) (hv : v = v') (he : e = e') :
    Pass u' a' b d s v' e' f g := by
  subst_vars
  exact p

theorem Pass.join (p : Pass u a b d t v e f g) (q : Pass v' e' f g s w h j l)
    (hv : v = v') (he : e = e') : Pass u a b d (t+s) w h j l := by
  subst_vars
  exact p.trans q

theorem westward {r s : Word} (p : Pass r 1 2 .west 4 s (-1) 2 .west)
    (len : r.length = 2) (n : ℕ) :
    Pass (rep r n) (2*(n:ℤ)-1) 2 .west (4*n) (rep s n) (-1) 2 .west := by
  induction n with
  | zero => simpa using idle [] (-1) 2 .west
  | succ n ih =>
    rw [rep_last, rep_last]
    have m := (p.padL (rep r n)).join (ih.padR s) rfl (by simp [len]; omega)
    exact m.shape rfl (by simp [len]; omega) (by omega) rfl rfl

theorem eastward {r s : Word} (p : Pass r 0 1 .east 4 s 2 1 .east)
    (len : s.length = 2) (n : ℕ) :
    Pass (rep r n) 0 1 .east (4*n) (rep s n) (2*(n:ℤ)) 1 .east := by
  induction n with
  | zero => simpa using idle [] 0 1 .east
  | succ n ih =>
    rw [rep_succ, rep_succ]
    have m := (p.padR (rep r n)).join (ih.padL s) rfl (by simp [len])
    exact m.shape rfl rfl (by omega) rfl (by simp [len]; omega)

/-- Eastward from the middle seam, returning one row higher. -/
theorem bounceRight (k : ℕ) :
    Pass (rep X (k+1) ++ C) 0 1 .east (26+8*k)
      (rep X k ++ C ++ A) (-1) 2 .west := by
  have p := (eastward moveX Ylen k).padR (X ++ C)
  have q := bounce.padL (rep Y k)
  have r := (westward moveY Ylen k).padR (C ++ A)
  have pq := p.join q rfl (by simp; omega)
  have m := pq.join r rfl (by simp; omega)
  exact m.shape (by rw [rep_last, List.append_assoc]) rfl (by omega)
    (by rw [List.append_assoc]) rfl

/-- Westward from the middle seam, returning one row lower. -/
theorem bounceLeft (k : ℕ) :
    Pass (A' ++ C' ++ rep X' k) (2*(k:ℤ)+4) 2 .west (26+8*k)
      (C' ++ rep X' (k+1)) (2*(k:ℤ)+5) 1 .east := by
  have p := (westward moveX' X'len k).padL (A' ++ C')
  have q := bounce'.padR (rep Y' k)
  have r := (eastward moveY' X'len k).padL (C' ++ X')
  have pq := p.join q rfl (by norm_num)
  have m := pq.join r rfl (by norm_num)
  exact m.shape rfl (by simp; omega) (by omega)
    (by rw [rep_succ, List.append_assoc]) (by simp; omega)

/-- The strip before starting the cycle with j completed rounds and k to go. -/
def mid (j k : ℕ) : Word :=
  rep A' k ++ C' ++ rep X' j ++ rep X k ++ C ++ rep A j

theorem roundTrip (j k : ℕ) :
    Pass (mid j (k+1)) (2*((j:ℤ)+k)+5) 1 .east (52+8*(j+k))
      (mid (j+1) k) (2*((j:ℤ)+k)+5) 1 .east := by
  have p := ((bounceRight k).padR (rep A j)).padL
    (rep A' (k+1) ++ C' ++ rep X' j)
  have q := ((bounceLeft j).padL (rep A' k)).padR
    (rep X k ++ C ++ rep A (j+1))
  have m := p.join q (by rw [rep_last A' k, rep_succ A j]; simp [List.append_assoc])
    (by simp; omega)
  exact m.shape (by simp [mid, List.append_assoc]) (by simp; omega)
    (by omega) (by simp [mid, List.append_assoc]) (by simp; omega)

theorem allRounds (j k : ℕ) :
    Pass (mid j k) (2*((j:ℤ)+k)+3) 1 .east (k*(44+8*(j+k)))
      (mid (j+k) 0) (2*((j:ℤ)+k)+3) 1 .east := by
  induction k generalizing j with
  | zero => simpa using idle (mid j 0) (2*(j:ℤ)+3) 1 .east
  | succ k ih =>
    have m := (roundTrip j k).join (ih (j+1)) rfl (by push_cast; ring)
    exact m.shape rfl (by push_cast; ring) (by ring)
      (by rw [show j + 1 + k = j + (k+1) by omega]) (by push_cast; ring)

end Langton.Tile
