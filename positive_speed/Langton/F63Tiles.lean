import Langton.F63Concat

/-! # C72 §3. Cutting one monotone phase into aligned traversals

The first piece ends at the first tile boundary, or at the end of the
phase if earlier. Each subsequent piece starts at an aligned edge.
Thus only the first and last pieces can be fragments. Each fragment
marks one tile, including the possible short remainder at the right.
-/

namespace Langton.F63.Traffic
open Finset

variable {c : State} {x y z d : ℤ} {W n a m q r : ℕ}

/-- In the local description z is the initial column, measured from x.
Unlike a tile index it is signed, so we can move to the next column
algebraically in either direction. -/
private def Leg (c : State) (x y : ℤ) (W a m : ℕ) (z d : ℤ) :=
  ∀ i < m, Column c (a+2*i) (x+z+(i:ℤ)*d) y ∧
    (vec (run c (a+2*i)).dir).1 = d ∧ InRect x y W (run c (a+2*i)).pos

/-- There are r column pairs to go up to and including the edge of tile q. -/
private def Room (n q r : ℕ) (z d : ℤ) :=
  (d = 1 ∧ z = (↑(q*n) : ℤ)+n-r) ∨ (d = -1 ∧ z = (↑(q*n) : ℤ)+r-1)

private theorem Leg.shift (h : Leg c x y W a m z d) (r : ℕ) :
    Leg c x y W (a+2*r) (m-r) (z+(r:ℤ)*d) d := by
  intro i hi
  have e := h (r+i) (by omega)
  rw [Nat.mul_add,← Nat.add_assoc,Nat.cast_add,add_mul,← add_assoc,add_assoc x z] at e
  exact e

private theorem Leg.site (h : Leg c x y W a m z d) (i : ℕ) (hi : i < m) :
    (run c (a+2*i)).pos.1 = x+z+(i:ℤ)*d ∧
      (run c (a+2*i+1)).pos.1 = x+z+(i:ℤ)*d := by
  rcases (h i hi).1.sites with ⟨p,s⟩ | ⟨p,s⟩ <;> exact ⟨congrArg Prod.fst p,congrArg Prod.fst s⟩

private theorem Leg.inside (h : Leg c x y W a m z d) (i : ℕ) (hi : i < m) :
    0 ≤ z+(i:ℤ)*d ∧ z+(i:ℤ)*d < W := by
  have pos := (h.site i hi).1
  obtain ⟨l,u,_⟩ := (h i hi).2.2
  omega

private theorem Leg.tile (h : Leg c x y W a m z d)
    (dir : Room n q r z d) (hr : r ≤ n) {t : ℕ} (l : a ≤ t) (u : t < a+2*r)
    (fin : t < a+2*m) : tileAt c x n t = q := by
  let i := (t-a)/2
  have ii : i < m ∧ i < r := by unfold i; omega
  have eq : (run c t).pos.1 = x+z+(i:ℤ)*d := by
    have p := h.site i ii.1
    rcases show t = a+2*i ∨ t = a+2*i+1 by unfold i; omega with e|e
    · rw [e]; exact p.1
    · rw [e]; exact p.2
  unfold tileAt
  rw [eq]
  apply Nat.div_eq_of_lt_le
  · rcases dir with ⟨rfl,he⟩|⟨rfl,he⟩ <;> simp only [mul_one,mul_neg_one] <;> omega
  · rw [Nat.succ_mul]
    rcases dir with ⟨rfl,he⟩|⟨rfl,he⟩ <;> simp only [mul_one,mul_neg_one] <;> omega

private theorem Leg.whole (h : Leg c x y W a m z d) (hn : 0 < n) (nm : n ≤ m)
    (dir : Room n q n z d) : Cut c x y W n a (a+2*n) 0 0 := by
  have whole : WholeAt c x y W n a := by
    unfold WholeAt
    rw [h.tile dir le_rfl le_rfl (by omega) (by omega)]
    constructor
    · have p := h.inside 0 (by omega)
      have f := h.inside (n-1) (by omega)
      change q+1 ≤ W/n
      rw [Nat.le_div_iff_mul_le hn,Nat.succ_mul]
      rcases dir with ⟨rfl,he⟩|⟨rfl,he⟩ <;> simp only [mul_one,mul_neg_one] at p f <;> omega
    · rcases dir with ⟨rfl,he⟩|⟨rfl,he⟩
      · refine ⟨true,?_,(h 0 (by omega)).2.1⟩
        intro j hj
        have p := (h j (by omega)).1
        rw [mul_one,show z = (↑(q*n):ℤ) by omega] at p
        exact p
      · refine ⟨false,?_,(h (n-1-0) (by omega)).2.1⟩
        intro j hj
        have p := (h (n-1-j) (by omega)).1
        rw [mul_neg_one,show x+z + -((↑(n-1-j)):ℤ) = x+↑(q*n)+j by omega] at p
        exact p
  refine ⟨{a},∅,∅,⟨?_,?_,empty_subset _,empty_subset _,?_,?_⟩,by simp,by simp⟩
  · intro t ht
    obtain rfl := mem_singleton.mp ht
    exact ⟨le_rfl,le_rfl,whole⟩
  · simp
  · exact fun t l u _ => Or.inl ⟨a,mem_singleton_self _,l,u⟩
  · simp

private theorem Leg.next (h : Leg c x y W a m z d) (dir : Room n q r z d)
    (rm : r < m) : ∃ v, Room n v n (z+(r:ℤ)*d) d := by
  rcases dir with ⟨rfl,he⟩|⟨rfl,he⟩
  · refine ⟨q+1,Or.inl ⟨rfl,?_⟩⟩
    rw [Nat.succ_mul,mul_one]
    omega
  · have f := h.inside r rm
    rw [mul_neg_one] at f
    have qp : 0 < q := by
      by_contra! hq
      rw [show q = 0 by omega,zero_mul] at he
      omega
    refine ⟨q-1,Or.inr ⟨rfl,?_⟩⟩
    have e : (q-1)*n+n = q*n := by rw [← Nat.succ_mul,show (q-1).succ = q by omega]
    rw [mul_neg_one]
    omega


/-- A short initial segment inside one tile costs a single event. -/
private theorem Leg.fragment (h : Leg c x y W a m z d) (dir : Room n q r z d)
    (rn : r ≤ n) (u : ℕ) (ur : u ≤ r) (um : u ≤ m) (un : u < n) :
    Cut c x y W n a (a+2*u) 1 (2*(n-1)) := by
  have same (t : ℕ) (l : a ≤ t) (v : t < a+2*u) : tileAt c x n a = tileAt c x n t := by
    rw [h.tile dir rn le_rfl (by omega) (by omega),h.tile dir rn l (by omega) (by omega)]
  exact (Cut.event (y:=y) (W:=W) (by omega) same).mono le_rfl (by omega)

/-- Once aligned, peel complete tiles until at most a single short
terminal piece remains. This includes a phase ending exactly at an edge. -/
private theorem Leg.aligned (hn : 0 < n) (h : Leg c x y W a m z d) (dir : Room n q n z d) :
    Cut c x y W n a (a+2*m) 1 (2*(n-1)) := by
  induction m using Nat.strong_induction_on generalizing a z q with
  | h m ih =>
    rcases lt_trichotomy m n with lt|eq|gt
    · exact h.fragment dir le_rfl m lt.le le_rfl lt
    · subst m
      exact (h.whole hn le_rfl dir).mono (by omega) (by omega)
    · obtain ⟨v,nextRoom⟩ := h.next dir gt
      have tail := ih (m-n) (by omega) (h.shift n) nextRoom
      rw [show a+2*n+2*(m-n) = a+2*m by omega] at tail
      exact (Cut.add (by omega) (by omega) hn (h.whole hn gt.le dir) tail).mono
        (by omega) (by omega)

/-- Any initial position has a unique direction-dependent room to
the tile edge, between one and n pairs. -/
private theorem Leg.initial (hn : 0 < n) (h : Leg c x y W a m z d)
    (hm : 0 < m) (sign : d = 1 ∨ d = -1) :
    ∃ q r : ℕ, 0 < r ∧ r ≤ n ∧ Room n q r z d := by
  have inz := h.inside 0 hm
  simp only [Nat.cast_zero,zero_mul,add_zero] at inz
  let q := z.toNat / n
  have low : q*n ≤ z.toNat := Nat.div_mul_le_self _ _
  have high : z.toNat < q*n+n := by
    have := (Nat.div_lt_iff_lt_mul hn).mp (show z.toNat/n < q+1 from Nat.lt_succ_self q)
    rw [Nat.succ_mul] at this
    exact this
  rcases sign with l|r
  · exact ⟨q,q*n+n-z.toNat,by omega,by omega,.inl ⟨l,by omega⟩⟩
  · exact ⟨q,z.toNat-q*n+1,by omega,by omega,.inr ⟨r,by omega⟩⟩

/-- A monotone phase has at most two fragments. All other pairs form
whole traversals of full n-column tiles, with their actual signed order. -/
theorem phase_cut (c : State) (x y : ℤ) (W n : ℕ) (hn : 2 ≤ n) : PhaseCut c x y W n := by
  intro a m d sign pairs
  have h : Leg c x y W a m ((run c a).pos.1-x) d := by
    intro i hi
    rw [show x + ((run c a).pos.1-x) = (run c a).pos.1 by omega]
    exact pairs i hi
  have np : 0 < n := by omega
  by_cases empty : m = 0
  · rw [empty,mul_zero,add_zero]
    exact (Cut.empty _ _ _ _ _ _).mono (by omega) (by omega)
  obtain ⟨q,r,rp,rn,dir⟩ := h.initial np (by omega) sign
  rcases rn.eq_or_lt with eq|lt
  · subst r
    exact (h.aligned np dir).mono (by omega) (by omega)
  rcases le_or_gt m r with le|gt
  · exact (h.fragment dir rn m le le_rfl (le.trans_lt lt)).mono (by omega) (by omega)
  · obtain ⟨v,nextRoom⟩ := h.next dir gt
    have head := h.fragment dir rn r le_rfl gt.le lt
    have tail := (h.shift r).aligned np nextRoom
    rw [show a+2*r+2*(m-r) = a+2*m by omega] at tail
    exact (Cut.add (by omega) (by omega) np head tail).mono (by omega) (by omega)

end Langton.F63.Traffic
