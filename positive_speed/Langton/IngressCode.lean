import Langton.Ingress

/-! A variable radix makes the loss for sign and delimiter symbols
arbitrarily small. Only finite counting is needed. -/
namespace Langton.Ingress
open Finset

def radix (b : ℕ) : ℕ := 2^(b+1)
def width (b : ℕ) : ℕ := b+4
def scales (b k : ℕ) : ℕ := width b * k
def horizon (b k : ℕ) : ℕ := 2^(scales b k)

theorem radix_gt (b : ℕ) : 1 < radix b := by
  unfold radix
  exact one_lt_pow₀ (by decide) (by omega)

abbrev Letter (b : ℕ) := Fin (radix b) ⊕ Bool

def chunks (b n : ℕ) : List (Fin (radix b)) :=
  (Nat.digits (radix b) n).map fun i => ⟨i % radix b, Nat.mod_lt _ (by have := radix_gt b; omega)⟩

theorem chunks_inj (b : ℕ) : Function.Injective (chunks b) := by
  have undo (n : ℕ) : Nat.ofDigits (radix b) ((chunks b n).map Fin.val) = n := by
    unfold chunks
    rw [List.map_map]
    conv_rhs => rw [← Nat.ofDigits_digits (radix b) n]
    congr 1
    conv_rhs => rw [← List.map_id (Nat.digits (radix b) n)]
    apply List.map_congr_left
    intro i hi
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (radix_gt b) hi)
  intro i j h
  rw [← undo i, ← undo j, h]

variable {b : ℕ}

def pack (bits : List (Fin (radix b))) (sign : Bool) (rest : List (Letter b)) :=
  bits.map Sum.inl ++ Sum.inr sign :: rest

theorem pack_inj {x y : List (Fin (radix b))} {s t : Bool} {l r : List (Letter b)}
    (h : pack x s l = pack y t r) : x = y ∧ s = t ∧ l = r := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [pack]
  | cons u x ih =>
    cases y with
    | nil => simp [pack] at h
    | cons w y =>
      change Sum.inl u :: pack x s l = Sum.inl w :: pack y t r at h
      rw [List.cons.injEq, Sum.inl.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := ih h.2
      simp [h.1]

def put (b : ℕ) (z : ℤ) := pack (chunks b z.natAbs) (decide (z < 0))

theorem put_inj {a d : ℤ} {l r : List (Letter b)} (h : put b a l = put b d r) :
    a = d ∧ l = r := by
  obtain ⟨e,s,t⟩ := pack_inj h
  have := chunks_inj b e
  simp only [decide_eq_decide] at s
  exact ⟨by omega,t⟩

def encode (b : ℕ) : List Point → List (Letter b)
  | [] => []
  | p :: ps => put b p.1 (put b p.2 (encode b ps))

theorem encode_inj (b : ℕ) : Function.Injective (encode b) := by
  intro l
  induction l with
  | nil => intro r h; cases r <;> simp_all [encode, put, pack]
  | cons p ps ih =>
    intro r h
    cases r with
    | nil => simp [encode, put, pack] at h
    | cons q qs =>
      obtain ⟨a,b'⟩ := put_inj h
      obtain ⟨c,d⟩ := put_inj b'
      exact congrArg₂ List.cons (Prod.ext a c) (ih d)

theorem short_count {S : Finset ℤ} {f : ℤ → List Point} (inj : Set.InjOn f S)
    (b k : ℕ) : (S.filter fun c => (encode b (f c)).length < k).card ≤ (radix b+3)^k := by
  let compress (c : ℤ) (i : Fin k) := (encode b (f c))[i.val]?
  have h := Finset.card_le_card_of_injOn
    (s := S.filter fun c => (encode b (f c)).length < k)
    (t := univ) compress (by simp) (by
      intro c hc d hd h
      obtain ⟨hc, lc⟩ := mem_filter.mp hc
      obtain ⟨hd, ld⟩ := mem_filter.mp hd
      apply inj hc hd
      apply encode_inj
      apply List.ext_getElem?
      intro i
      by_cases hi : i < k
      · exact congrFun h ⟨i,hi⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
  simpa [Letter, Fintype.card_fun, Nat.add_assoc] using h

theorem counting {S : Finset ℤ} {f : ℤ → List Point} (inj : Set.InjOn f S) (b k : ℕ) :
    k*S.card ≤ horizon b k + ∑ c ∈ S, (encode b (f c)).length := by
  have h : k*S.card ≤ ∑ c ∈ S, ((if (encode b (f c)).length < k then 1 else 0)*k +
      (encode b (f c)).length) := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    split <;> simp; omega
  rw [sum_add_distrib, ← sum_mul, sum_boole, Nat.cast_id] at h
  have a := Nat.mul_le_mul_right k (short_count inj b k)
  have bound : (radix b+3)*2 ≤ 2^width b := by
    rw [width, show b+4 = b+1+3 by omega, pow_add]
    change (radix b+3)*2 ≤ radix b * 8
    have := radix_gt b
    omega
  have aux := a.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=k)).le)
  rw [← mul_pow] at aux
  unfold horizon scales
  rw [pow_mul]
  exact h.trans (Nat.add_le_add_right (aux.trans (Nat.pow_le_pow_left bound _)) _)

theorem digits_charge (b : ℕ) {z : ℤ} {d k j : ℕ} (hd : d ≤ 2^k) (hz : z.natAbs ≤ d) :
    (b+1)*(chunks b z.natAbs).length ≤ j+(b+1)+
    ∑ i ∈ range k, if 2^j*2^i ≤ d then 1 else 0 := by
  unfold chunks
  rw [List.length_map]
  by_cases zero : z.natAbs = 0
  · simp [zero]
  rw [Nat.digits_len _ _ (radix_gt b) zero, sum_boole, Nat.cast_id, Nat.mul_add, Nat.mul_one]
  have hlog := (Nat.pow_log_le_self (radix b) zero).trans hz
  rw [radix, ← pow_mul] at hlog
  have le := Nat.le_log_of_pow_le (by decide : 1 < 2) hlog
  have lk := Nat.log_mono_right (b:=2) hd
  rw [Nat.log_pow (by decide)] at lk
  have sub : range (Nat.log 2 d - j) ⊆ (range k).filter (fun i => 2^j * 2^i ≤ d) := by
    intro i hi
    rw [mem_range] at hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [← pow_add]
    by_contra! hh
    have := Nat.log_lt_of_lt_pow (by omega : d ≠ 0) hh
    omega
  have := card_le_card sub
  rw [card_range] at this
  unfold radix
  omega

theorem put_length (z : ℤ) (l : List (Letter b)) :
    (put b z l).length = (chunks b z.natAbs).length + (1 + l.length) := by
  simp [put, pack, Nat.add_comm]

end Langton.Ingress
