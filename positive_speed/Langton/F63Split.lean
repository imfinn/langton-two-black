import Langton.Core

/-!
# Counting marked dates in the two-sided rank peeling argument

The chronological argument supplies a predicate on working intervals for
each layer.  We charge the last marked date before splitting at the removed
endpoints.  The marks are fixed throughout, so no bound on the number of
marks on other dates or at other layers is needed.
-/

namespace Langton.F63
open Finset

/-- Count marks on half-open intervals by splitting at holes.  A mark on
a hole must still be counted.  The hole set can extend outside the interval. -/
theorem split_bound {S E : Finset ℕ} {a b B : ℕ}
    (sub : ∀ t ∈ S, a ≤ t ∧ t < b)
    (piece : ∀ u v : ℕ, a ≤ u → u ≤ v → v ≤ b →
      (∀ t, u ≤ t → t < v → t ∉ E) → (S ∩ Ico u v).card ≤ B) :
    S.card ≤ E.card + (E.card+1)*B := by
  induction E using Finset.strongInductionOn generalizing S a with
  | _ E ih =>
    by_cases has : (E ∩ Ico a b).Nonempty
    · let c := (E ∩ Ico a b).min' has
      have hc : c ∈ E ∩ Ico a b := min'_mem _ has
      obtain ⟨hcE,hac,hcb⟩ := by
        simpa only [mem_inter,mem_Ico] using hc
      have left : (S ∩ Ico a c).card ≤ B := by
        apply piece a c le_rfl hac hcb.le
        intro t hat htc htE
        have hmin : c ≤ t :=
          min'_le _ _ (mem_inter.mpr ⟨htE,mem_Ico.mpr ⟨hat,htc.trans hcb⟩⟩)
        exact (not_le_of_gt htc) hmin
      have right : (S ∩ Ico (c+1) b).card ≤
          (E.erase c).card + ((E.erase c).card+1)*B := by
        apply ih (E.erase c) (erase_ssubset hcE) (a:=c+1)
        · exact fun t ht => mem_Ico.mp (mem_inter.mp ht).2
        · intro u v hu huv hv gap
          refine le_trans (card_le_card ?_) (piece u v (by omega) huv hv ?_)
          · exact fun t ht => mem_inter.mpr
              ⟨(mem_inter.mp (mem_inter.mp ht).1).1, (mem_inter.mp ht).2⟩
          · intro t hut htv htE
            exact gap t hut htv (mem_erase.mpr ⟨by omega,htE⟩)
      have cover : S ⊆ insert c ((S ∩ Ico a c) ∪ (S ∩ Ico (c+1) b)) := by
        intro t ht
        have := sub t ht
        simp only [mem_insert,mem_union,mem_inter,mem_Ico,ht,true_and]
        omega
      calc
        S.card ≤ _ := card_le_card cover
        _ ≤ _ := card_insert_le _ _
        _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) 1
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add left right) 1
        _ = E.card + (E.card+1)*B := by rw [← card_erase_add_one hcE]; ring
    · by_cases h : a ≤ b
      · have small := piece a b le_rfl h le_rfl (by
          intro t hat htb htE
          exact has ⟨t,mem_inter.mpr ⟨htE,mem_Ico.mpr ⟨hat,htb⟩⟩⟩)
        have cover : S ⊆ S ∩ Ico a b :=
          fun t ht => mem_inter.mpr ⟨ht,mem_Ico.mpr (sub t ht)⟩
        have bound := (card_le_card cover).trans small
        rw [Nat.succ_mul]
        omega
      · have empty : S = ∅ := not_nonempty_iff_eq_empty.mp (by
          rintro ⟨t, ht⟩
          have := sub t ht
          omega)
        simp [empty]

/-- The scalar branch estimate inside a rank layer.  In particular K may
be zero. -/
private theorem budget_step {e K n N : ℕ} (holes : e ≤ 2*K) :
    e + (e+1)*((N+n)*(2*K+1)^n) + 1 ≤ (N+(n+1))*(2*K+1)^(n+1) := by
  calc
    _ = (e+1)*(1 + (N+n)*(2*K+1)^n) := by ring
    _ ≤ (2*K+1)*((2*K+1)^n + (N+n)*(2*K+1)^n) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.one_le_pow _ _ (by omega)) _)
    _ = _ := by ring

/-- `Good j u v` records the hypothesis on a working interval [u,v)
after j layers were peeled.  Between two marked dates at most 2K endpoint
dates must be discarded before applying the next layer. -/
theorem peel_bound {S : Finset ℕ} {K p N a b : ℕ} (Good : ℕ → ℕ → ℕ → Prop)
    (step : ∀ j u v : ℕ, j < p → u ≤ v → Good j u v →
      ∀ x ∈ S, ∀ y ∈ S, u ≤ x → x < y → y < v →
        ∃ E : Finset ℕ, E.card ≤ 2*K ∧ ∀ l r : ℕ, x ≤ l → l ≤ r → r ≤ y →
          (∀ t, l ≤ t → t < r → t ∉ E) → Good (j+1) l r)
    (base : ∀ u v : ℕ, u ≤ v → Good p u v → v-u ≤ N)
    (hab : a ≤ b) (start : Good 0 a b) :
    (S ∩ Ico a b).card ≤ (N+p)*(2*K+1)^p := by
  suffices aux : ∀ n j u v : ℕ, j+n = p → u ≤ v → Good j u v →
      (S ∩ Ico u v).card ≤ (N+n)*(2*K+1)^n from
    aux p 0 a b (by omega) hab start
  intro n
  induction n with
  | zero =>
    intro j u v hj huv h
    have h' : j=p := by omega
    subst j
    have cnt := card_le_card (inter_subset_right (s₁:=S) (s₂:=Ico u v))
    rw [Nat.card_Ico] at cnt
    simpa using cnt.trans (base u v huv h)
  | succ n ih =>
    intro j u v hj huv h
    let T := S ∩ Ico u v
    change T.card ≤ _
    by_cases ne : T.Nonempty
    · let x := T.min' ne
      let y := T.max' ne
      have first : x ∈ T := min'_mem _ ne
      have last : y ∈ T := max'_mem _ ne
      have span : ∀ t ∈ T, x ≤ t ∧ t ≤ y :=
        fun t ht => ⟨min'_le _ _ ht, le_max' _ _ ht⟩
      by_cases lt : x < y
      · have low := (mem_Ico.mp (mem_inter.mp first).2).1
        have high := (mem_Ico.mp (mem_inter.mp last).2).2
        obtain ⟨E,holes,pieces⟩ := step j u v (by omega) huv h x
          (mem_inter.mp first).1 y (mem_inter.mp last).1 low lt high
        have split : (S ∩ Ico x y).card ≤ E.card + (E.card+1)*((N+n)*(2*K+1)^n) := by
          apply split_bound (a:=x) (b:=y)
          · exact fun t ht => mem_Ico.mp (mem_inter.mp ht).2
          · intro l r hl hlr hr gap
            refine le_trans (card_le_card ?_) (ih (j+1) l r (by omega) hlr
              (pieces l r hl hlr hr gap))
            exact fun t ht => mem_inter.mpr
              ⟨(mem_inter.mp (mem_inter.mp ht).1).1, (mem_inter.mp ht).2⟩
        have cover : T ⊆ insert y (S ∩ Ico x y) := by
          intro t ht
          have := span t ht
          have htS := (mem_inter.mp ht).1
          simp only [mem_insert,mem_inter,mem_Ico,htS,true_and]
          omega
        exact (card_le_card cover).trans ((card_insert_le _ _).trans
          ((Nat.add_le_add_right split 1).trans (budget_step holes)))
      · have small : T.card ≤ 1 := card_le_one.mpr (by
          intro t ht z hz
          have := span t ht
          have := span z hz
          omega)
        apply small.trans
        exact Nat.succ_le_of_lt (by positivity)
    · simp [show T = ∅ from not_nonempty_iff_eq_empty.mp ne]

/-- Count marked cuts through all layers and the initial split.  The
extra one in the constant pays for marked calls on the initial holes. -/
theorem peel_with_holes {S E : Finset ℕ} {K p N a b : ℕ} (Good : ℕ → ℕ → ℕ → Prop)
    (step : ∀ j u v : ℕ, j < p → u ≤ v → Good j u v →
      ∀ x ∈ S, ∀ y ∈ S, u ≤ x → x < y → y < v →
        ∃ E : Finset ℕ, E.card ≤ 2*K ∧ ∀ l r : ℕ, x ≤ l → l ≤ r → r ≤ y →
          (∀ t, l ≤ t → t < r → t ∉ E) → Good (j+1) l r)
    (base : ∀ u v : ℕ, u ≤ v → Good p u v → v-u ≤ N)
    (sub : ∀ t ∈ S, a ≤ t ∧ t < b)
    (start : ∀ u v : ℕ, a ≤ u → u ≤ v → v ≤ b → (∀ t, u ≤ t → t < v → t ∉ E) →
      Good 0 u v) :
    S.card ≤ (N+p+1)*(E.card+1)*(2*K+1)^p := by
  have pay : E.card ≤ (E.card+1)*(2*K+1)^p := by
    have h := Nat.mul_le_mul_left (E.card+1) (Nat.one_le_pow p (2*K+1) (by omega))
    omega
  calc
    _ ≤ E.card + (E.card+1)*((N+p)*(2*K+1)^p) := split_bound sub
      (fun u v ha huv hb he => peel_bound Good step base huv (start u v ha huv hb he))
    _ ≤ (E.card+1)*(2*K+1)^p + (E.card+1)*((N+p)*(2*K+1)^p) := Nat.add_le_add_right pay _
    _ = _ := by ring

end Langton.F63
