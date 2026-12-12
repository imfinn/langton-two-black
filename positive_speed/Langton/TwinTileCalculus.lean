import Langton.PairCriterion

/-!
# A composition calculus for passages through strips of height seven

A column mask lists seven black bits from bottom to top. A passage describes
every start agreeing with the indicated finite rectangle, even when arbitrary
paint surrounds it. All reads lie in the rectangle. The final landing is free
to be outside and is therefore available to the next passage.
-/

namespace Langton.TwinTile
open PairChronology Finset

abbrev Word := List ℕ

def mask (w : Word) (i : ℕ) := w[i]?.getD 0

def Holds (c : State) (x : ℤ) (w : Word) : Prop :=
  ∀ i < w.length, ∀ j : ℕ, j < 7 → c.board (x + i, j) = (mask w i).testBit j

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
  x ≤ p.1 ∧ p.1 < x + u.length ∧ 0 ≤ p.2 ∧ p.2 < 7

theorem off_path {c : State} {p : Point} {t : ℕ} (h : ∀ i < t, (run c i).pos ≠ p) :
    (run c t).board p = c.board p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if p = (run c t).pos then _ else _) = _
    rw [if_neg (Ne.symm (h t (by omega)))]
    exact ih (fun i hi => h i (by omega))

structure Pass (u : Word) (a b : ℤ) (d : Dir) (t : ℕ)
    (v : Word) (e f : ℤ) (g : Dir) (n : ℕ) : Prop where
  len : u.length = v.length
  go : ∀ (c : State) (x : ℤ), Holds c x u → c.pos = (x+a,b) → c.dir = d →
    (∀ i < t, Inside x u (run c i).pos) ∧ Holds (run c t) x v ∧
    (run c t).pos = (x+e,f) ∧ (run c t).dir = g ∧ n ≤ hits c (t-2)

variable {u v w : Word} {a b e f h j : ℤ} {d g l : Dir} {t s n m : ℕ}

theorem hits_join (c : State) (t s : ℕ) :
    hits c (t-2) + hits (run c t) (s-2) ≤ hits c (t+s-2) := by
  have mono (i j : ℕ) (hle : i ≤ j) : hits c i ≤ hits c j :=
    sum_le_sum_of_subset (range_mono hle)
  by_cases small : s < 2
  · rw [show s-2 = 0 by omega]
    simpa [hits] using mono (t-2) (t+s-2) (by omega)
  have eq : hits c (t+s-2) = hits c t + hits (run c t) (s-2) := by
    rw [show t+s-2 = t+(s-2) by omega]
    unfold hits
    rw [sum_range_add]
    simp only [read,Nat.add_assoc,run_add]
  rw [eq]
  exact Nat.add_le_add_right (mono _ _ (by omega)) _

theorem Pass.trans (P : Pass u a b d t v e f g n) (Q : Pass v e f g s w h j l m) :
    Pass u a b d (t+s) w h j l (n+m) := by
  refine ⟨P.len.trans Q.len, ?_⟩
  intro c x hu hp hd
  obtain ⟨stay, hv, he, hg, hi₁⟩ := P.go c x hu hp hd
  obtain ⟨stay', hw, hj, hl, hi₂⟩ := Q.go (run c t) x hv he hg
  rw [run_add]
  refine ⟨?_, hw, hj, hl, (Nat.add_le_add hi₁ hi₂).trans (hits_join c t s)⟩
  intro i hi
  by_cases hit : i < t
  · exact stay i hit
  · rw [show i = t+(i-t) by omega, run_add]
    unfold Inside
    rw [P.len]
    exact stay' (i-t) (by omega)

theorem Pass.padR (P : Pass u a b d t v e f g n) (z : Word) :
    Pass (u ++ z) a b d t (v ++ z) e f g n := by
  refine ⟨by simp [P.len], ?_⟩
  intro c x hu hp hd
  obtain ⟨hu, hz⟩ := (holds_append ..).mp hu
  obtain ⟨stay, hv, he, hg, hi₁⟩ := P.go c x hu hp hd
  refine ⟨?_, (holds_append ..).mpr ⟨hv, ?_⟩, he, hg, hi₁⟩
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

theorem Pass.padL (P : Pass u a b d t v e f g n) (z : Word) :
    Pass (z ++ u) (z.length+a) b d t (z ++ v) (z.length+e) f g n := by
  refine ⟨by simp [P.len], ?_⟩
  intro c x hu hp hd
  obtain ⟨hz, hu⟩ := (holds_append ..).mp hu
  rw [← add_assoc] at hp
  obtain ⟨stay, hv, he, hg, hi₁⟩ := P.go c _ hu hp hd
  rw [← add_assoc]
  refine ⟨?_, (holds_append ..).mpr ⟨?_, hv⟩, he, hg, hi₁⟩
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

theorem idle (u : Word) (a b : ℤ) (d : Dir) : Pass u a b d 0 u a b d 0 :=
  ⟨rfl, fun _ _ hu hp hd => ⟨by simp, hu, hp, hd, Nat.zero_le _⟩⟩

def color (u : Word) (a b : ℤ) : Bool := (mask u a.toNat).testBit b.toNat

def flip (u : Word) (a b : ℤ) : Word :=
  u.set a.toNat (mask u a.toNat ^^^ 2 ^ b.toNat)

theorem pass_one (u : Word) (a b : ℤ) (d : Dir) (ha : 0 ≤ a) (hu : a < u.length)
    (hb : 0 ≤ b) (hb' : b < 7) :
    let r := turn (color u a b) d
    Pass u a b d 1 (flip u a b) (a+(vec r).1) (b+(vec r).2) r 0 := by
  refine ⟨by simp [flip], ?_⟩
  intro c x h hp hd
  have him : c.board c.pos = color u a b := by
    rw [hp]
    simpa only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] using
      h a.toNat (by omega) b.toNat (by omega)
  refine ⟨?_, ?_, ?_, ?_, Nat.zero_le _⟩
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


variable {u' v' : Word} {a' e' : ℤ}

theorem Pass.weaken (p : Pass u a b d t v e f g n) (n' : ℕ) (le : n' ≤ n) :
    Pass u a b d t v e f g n' := by
  refine ⟨p.len,?_⟩
  intro c x hu hp hd
  obtain ⟨stay,hv,he,hg,hits⟩ := p.go c x hu hp hd
  exact ⟨stay,hv,he,hg,le.trans hits⟩

theorem Pass.shape (p : Pass u a b d t v e f g n)
    (hu : u = u') (ha : a = a') (ht : t = s) (hv : v = v') (he : e = e') (hn : m ≤ n) :
    Pass u' a' b d s v' e' f g m := by
  subst_vars
  exact p.weaken m hn

theorem Pass.join (p : Pass u a b d t v e f g n) (q : Pass v' e' f g s w h j l m)
    (hv : v = v') (he : e = e') : Pass u a b d (t+s) w h j l (n+m) := by
  subst_vars
  exact p.trans q

/-- Replay with an explicit containment test before every read. -/
def check (u : Word) (a b : ℤ) (d : Dir) : ℕ → Word → ℤ → ℤ → Dir → Bool
  | 0, v, e, f, g => decide (u = v ∧ a = e ∧ b = f ∧ d = g)
  | k+1, v, e, f, g =>
      let r := turn (color u a b) d
      decide (0 ≤ a ∧ a < u.length ∧ 0 ≤ b ∧ b < 7) &&
        check (flip u a b) (a+(vec r).1) (b+(vec r).2) r k v e f g


/-- The read at a given offset, with the containment proof supplied by check. -/
def trace (u : Word) (a b : ℤ) (d : Dir) : ℕ → Bool
  | 0 => color u a b
  | i+1 =>
      let r := turn (color u a b) d
      trace (flip u a b) (a+(vec r).1) (b+(vec r).2) r i

def equalCount (u : Word) (a b : ℤ) (d : Dir) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
      let r := turn (color u a b) d
      equalCount (flip u a b) (a+(vec r).1) (b+(vec r).2) r i +
      if color u a b = trace u a b d 2 then 1 else 0

private theorem count_formula (u : Word) (a b : ℤ) (d : Dir) (q : ℕ) :
    equalCount u a b d q = ∑ i ∈ range q,
        if trace u a b d i = trace u a b d (i+2) then 1 else 0 := by
  induction q generalizing u a b d with
  | zero => simp [equalCount]
  | succ q ih =>
    rw [equalCount,ih,sum_range_succ']
    rfl

private theorem checked (hc : check u a b d t v e f g = true) :
    Pass u a b d t v e f g 0 ∧
      ∀ c x, Holds c x u → c.pos = (x+a,b) → c.dir = d →
        ∀ i < t, read c i = trace u a b d i := by
  induction t generalizing u a b d with
  | zero =>
    simp only [check, decide_eq_true_eq] at hc
    rcases hc with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨idle _ _ _ _, by simp⟩
  | succ t ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ha, hu, hb, hb'⟩, hr⟩ := hc
    have P := pass_one u a b d ha hu hb hb'
    obtain ⟨Q,hQ⟩ := ih hr
    constructor
    · rw [Nat.add_comm]; exact P.trans Q
    intro c x H hp hd i hi
    cases i with
    | zero =>
      change c.board c.pos = color u a b
      rw [hp]
      simpa only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] using
        H a.toNat (by omega) b.toNat (by omega)
    | succ j =>
      obtain ⟨_,hv,he,hg,_⟩ := P.go c x H hp hd
      rw [read,show j+1 = 1+j by omega, run_add, Nat.add_comm 1 j]
      change read (run c 1) j = trace u a b d (j+1)
      rw [trace]
      exact hQ _ x hv he hg j (by omega)

/-- The count uses only triples contained completely in the passage. -/
theorem sound (hc : check u a b d t v e f g = true ∧ n ≤ equalCount u a b d (t-2)) :
    Pass u a b d t v e f g n := by
  obtain ⟨P,hP⟩ := checked hc.1
  refine ⟨P.len,?_⟩
  intro c x H hp hd
  obtain ⟨stay,hv,he,hg,_⟩ := P.go c x H hp hd
  refine ⟨stay,hv,he,hg,hc.2.trans ?_⟩
  apply le_of_eq
  rw [count_formula,hits]
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  rw [hP _ x H hp hd i (by omega),hP _ x H hp hd (i+2) (by omega)]

end Langton.TwinTile
