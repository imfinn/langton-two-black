import Langton.Core

/-!
# A composition calculus for passages through strips of height five

A column mask lists five black bits from bottom to top. A passage describes
every start agreeing with the indicated finite rectangle, even when arbitrary
paint surrounds it. All reads lie in the rectangle. The final landing is free
to be outside and is therefore available to the next passage.
-/

namespace Langton.Tile

abbrev Word := List ℕ

def mask (w : Word) (i : ℕ) := w[i]?.getD 0

def Holds (c : State) (x : ℤ) (w : Word) : Prop :=
  ∀ i < w.length, ∀ j : ℕ, j < 5 → c.board (x + i, j) = (mask w i).testBit j

theorem holds_append (c : State) (x : ℤ) (u v : Word) :
    Holds c x (u ++ v) ↔ Holds c x u ∧ Holds c (x + u.length) v := by
  unfold Holds mask
  rw [List.length_append]
  constructor
  · intro h
    constructor
    · intro i hi j hj
      simpa only [List.getElem?_append_left hi] using h i (by omega) j hj
    · intro i hi j hj
      have hh := h (u.length + i) (by omega) j hj
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hh
      simpa only [Nat.cast_add, add_assoc] using hh
  · rintro ⟨l,r⟩ i hi j hj
    by_cases h : i < u.length
    · rw [List.getElem?_append_left h]
      exact l i h j hj
    · rw [List.getElem?_append_right (by omega)]
      have hr := r (i - u.length) (by omega) j hj
      rw [show x + u.length + ((i - u.length : ℕ) : ℤ) = x + i by omega] at hr
      exact hr

def Inside (x : ℤ) (u : Word) (p : Point) : Prop :=
  x ≤ p.1 ∧ p.1 < x + u.length ∧ 0 ≤ p.2 ∧ p.2 < 5

theorem off_path {c : State} {p : Point} {t : ℕ} (h : ∀ i < t, (run c i).pos ≠ p) :
    (run c t).board p = c.board p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if p = (run c t).pos then _ else _) = _
    rw [if_neg (Ne.symm (h t (by omega)))]
    exact ih (fun i hi => h i (by omega))

structure Pass (u : Word) (a b : ℤ) (d : Dir) (t : ℕ)
    (v : Word) (e f : ℤ) (g : Dir) : Prop where
  len : u.length = v.length
  go : ∀ (c : State) (x : ℤ), Holds c x u → c.pos = (x+a,b) → c.dir = d →
    (∀ i < t, Inside x u (run c i).pos) ∧ Holds (run c t) x v ∧
    (run c t).pos = (x+e,f) ∧ (run c t).dir = g

variable {u v w : Word} {a b e f h j : ℤ} {d g l : Dir} {t s : ℕ}

theorem Pass.trans (P : Pass u a b d t v e f g) (Q : Pass v e f g s w h j l) :
    Pass u a b d (t+s) w h j l := by
  refine ⟨P.len.trans Q.len, ?_⟩
  intro c x hu hp hd
  obtain ⟨stay, hv, he, hg⟩ := P.go c x hu hp hd
  obtain ⟨stay', rest⟩ := Q.go (run c t) x hv he hg
  rw [run_add]
  refine ⟨?_, rest⟩
  intro i hi
  by_cases hit : i < t
  · exact stay i hit
  · rw [show i = t+(i-t) by omega, run_add]
    unfold Inside
    rw [P.len]
    exact stay' (i-t) (by omega)

theorem Pass.padR (P : Pass u a b d t v e f g) (z : Word) :
    Pass (u ++ z) a b d t (v ++ z) e f g := by
  refine ⟨by simp [P.len], ?_⟩
  intro c x hu hp hd
  obtain ⟨hu, hz⟩ := (holds_append ..).mp hu
  obtain ⟨stay, hv, he, hg⟩ := P.go c x hu hp hd
  refine ⟨?_, (holds_append ..).mpr ⟨hv, ?_⟩, he, hg⟩
  · intro i hi
    have h := stay i hi
    unfold Inside at *
    rw [List.length_append]
    omega
  · rw [← P.len]
    intro i hi j hj
    rw [off_path]
    · exact hz i hi j hj
    · intro k hk h
      have hc := (stay k hk).2.1
      rw [h] at hc
      simp only at hc
      omega

theorem Pass.padL (P : Pass u a b d t v e f g) (z : Word) :
    Pass (z ++ u) (z.length+a) b d t (z ++ v) (z.length+e) f g := by
  refine ⟨by simp [P.len], ?_⟩
  intro c x hu hp hd
  obtain ⟨hz, hu⟩ := (holds_append ..).mp hu
  rw [← add_assoc] at hp
  obtain ⟨stay, hv, he, hg⟩ := P.go c _ hu hp hd
  rw [← add_assoc]
  refine ⟨?_, (holds_append ..).mpr ⟨?_, hv⟩, he, hg⟩
  · intro i hi
    have h := stay i hi
    unfold Inside at *
    rw [List.length_append]
    omega
  · intro i hi j hj
    rw [off_path]
    · exact hz i hi j hj
    · intro k hk h
      have hc := (stay k hk).1
      rw [h] at hc
      simp only at hc
      omega

theorem idle (u : Word) (a b : ℤ) (d : Dir) : Pass u a b d 0 u a b d :=
  ⟨rfl, fun _ _ hu hp hd => ⟨by simp, hu, hp, hd⟩⟩

def color (u : Word) (a b : ℤ) : Bool := (mask u a.toNat).testBit b.toNat

def flip (u : Word) (a b : ℤ) : Word :=
  u.set a.toNat (mask u a.toNat ^^^ 2 ^ b.toNat)

theorem pass_one (u : Word) (a b : ℤ) (d : Dir) (ha : 0 ≤ a) (hu : a < u.length)
    (hb : 0 ≤ b) (hb' : b < 5) :
    let r := turn (color u a b) d
    Pass u a b d 1 (flip u a b) (a+(vec r).1) (b+(vec r).2) r := by
  refine ⟨by simp [flip], ?_⟩
  intro c x h hp hd
  have him : c.board c.pos = color u a b := by
    rw [hp]
    simpa only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] using
      h a.toNat (by omega) b.toNat (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [show i = 0 by omega, run, hp]
    simp [Inside, ha, hu, hb, hb']
  · intro i hi j hj
    have hx : a.toNat < u.length := by omega
    rw [show (flip u a b).length = u.length by simp [flip]] at hi
    simp only [run, step, hp, flip, mask, List.getElem?_set,
      hx, if_true, Prod.mk.injEq, add_right_inj, h i hi j hj]
    by_cases he : a.toNat = i
    · subst i
      simp only [mask, if_true, Nat.testBit_xor, Nat.testBit_two_pow,
        Option.getD_some, Int.toNat_of_nonneg ha, true_and]
      by_cases hj' : b.toNat = j
      · subst j
        simp [Int.toNat_of_nonneg hb]
      · simp [hj', show (j:ℤ) ≠ b by omega]
    · simp [he, show (i:ℤ) ≠ a by omega, mask]
  · simp only [run, step, him, hd]
    rw [hp, ← add_assoc]
    rfl
  · simp only [run, step, him, hd]

/-- Replay with an explicit containment test before every read. -/
def check (u : Word) (a b : ℤ) (d : Dir) : ℕ → Word → ℤ → ℤ → Dir → Bool
  | 0, v, e, f, g => decide (u = v ∧ a = e ∧ b = f ∧ d = g)
  | k+1, v, e, f, g =>
      let r := turn (color u a b) d
      decide (0 ≤ a ∧ a < u.length ∧ 0 ≤ b ∧ b < 5) &&
        check (flip u a b) (a+(vec r).1) (b+(vec r).2) r k v e f g

theorem sound (hc : check u a b d t v e f g = true) : Pass u a b d t v e f g := by
  induction t generalizing u a b d with
  | zero =>
    simp only [check, decide_eq_true_eq] at hc
    rcases hc with ⟨rfl,rfl,rfl,rfl⟩
    exact idle _ _ _ _
  | succ t ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ha, hu, hb, hb'⟩, hr⟩ := hc
    rw [Nat.add_comm]
    exact (pass_one u a b d ha hu hb hb').trans (ih hr)

end Langton.Tile
