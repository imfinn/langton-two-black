import Langton.Velocity.SpeedTranslation
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset BigOperators Classical

namespace Langton.Velocity
noncomputable section

def gain (s : State) (F : Int) (n : Nat) : Nat := (roof s F n - F).toNat

theorem gain_cast (s : State) (F : Int) (n : Nat) :
    (gain s F n : Int) = roof s F n - F := by
  have h := roof_mono s F (m:=0) (Nat.zero_le n)
  simp only [roof_zero] at h
  unfold gain
  exact Int.toNat_of_nonneg (by omega)

@[simp] theorem gain_zero (s : State) (F : Int) : gain s F 0 = 0 := by
  simp [gain]

theorem gain_inc {s F} (h : Ceiling s F) (n : Nat) :
    gain s F n ≤ gain s F (n+1) ∧ gain s F (n+1) ≤ gain s F n+1 := by
  have h₁ := roof_mono_step s F n
  have h₂ := record_ceiling_step h n
  have := gain_cast s F n
  have := gain_cast s F (n+1)
  omega

theorem gain_mono (s : State) (F : Int) {m n : Nat} (h : m ≤ n) :
    gain s F m ≤ gain s F n := by
  have h₁ := roof_mono s F h
  have := gain_cast s F m
  have := gain_cast s F n
  omega

theorem gain_add (s : State) (F : Int) (m n : Nat) :
    gain s F (m+n) = gain s F m + gain (run s m) (roof s F m) n := by
  have ha := gain_cast s F (m+n)
  have hb := gain_cast s F m
  have hc := gain_cast (run s m) (roof s F m) n
  rw [roof_add] at ha
  omega

theorem gain_le {s F} (h : Ceiling s F) (n : Nat) : gain s F n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => have := (gain_inc h n).2; omega

theorem interval_gain_le {s F} (h : Ceiling s F) {i j : Nat} (hij : i ≤ j) :
    gain s F j ≤ gain s F i + (j-i) := by
  have hl := gain_le (roof_valid h i) (j-i)
  have hj : i+(j-i)=j := by omega
  have hm := gain_add s F i (j-i)
  rw [hj] at hm
  omega

theorem not_translating_restart {s : State} (h : ¬ Translating s) (t : Nat) :
    ¬ Translating (run s t) := fun a => h (translate_after_restart a)

def First (s : State) (F : Int) (j t : Nat) : Prop :=
  j ≤ gain s F t ∧ ∀ u, u < t → gain s F u < j

theorem first_exists {s F n j} (h : j ≤ gain s F n) :
    ∃ t, t ≤ n ∧ First s F j t := by
  induction n with
  | zero =>
    use 0
    exact ⟨le_rfl,h,fun _ hc => by omega⟩
  | succ n ih =>
    by_cases h' : j ≤ gain s F n
    · obtain ⟨t,ht,hf⟩ := ih h'
      exact ⟨t,by omega,hf⟩
    · refine ⟨n+1,le_rfl,h,?_⟩
      intro u hu
      have hu' : u ≤ n := by omega
      have hm := gain_mono s F hu'
      omega

def hit (s : State) (F : Int) (j : Nat) : Nat :=
  if h : ∃ t, j ≤ gain s F t then Nat.find h else 0

theorem hit_first {s F j n} (h : j ≤ gain s F n) :
    First s F j (hit s F j) := by
  have he : ∃ t, j ≤ gain s F t := ⟨n,h⟩
  rw [hit,dif_pos he]
  refine ⟨Nat.find_spec he,?_⟩
  intro u hu
  exact Nat.lt_of_not_ge (Nat.find_min he hu)

theorem hit_le {s F j n} (h : j ≤ gain s F n) :
    hit s F j ≤ n := by
  have he : ∃ t, j ≤ gain s F t := ⟨n,h⟩
  rw [hit,dif_pos he]
  exact Nat.find_min' he h

theorem first_exact {s F j t} (h : Ceiling s F) (hj : 0 < j)
    (hf : First s F j t) :
    gain s F t = j ∧ (run s t).pos.x = F+j ∧ FreshX (run s t) := by
  have ht : t ≠ 0 := by
    intro he
    have := hf.1
    rw [he,gain_zero] at this
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  simp only [Nat.succ_eq_add_one] at hf ⊢
  have hv := hf.2 v (by omega)
  have hi := gain_inc h v
  have hge := hf.1
  have hcanon : gain s F (v+1) = j := by omega
  have hprev := gain_cast s F v
  have hnow := gain_cast s F (v+1)
  have ho : roof s F v < roof s F (v+1) := by omega
  rw [roof_succ] at ho
  have hu : roof s F v < (run s (v+1)).pos.x := by
    by_contra hh
    have hh' : (run s (v+1)).pos.x ≤ roof s F v := by omega
    rw [max_eq_left hh'] at ho
    omega
  rw [roof_succ, max_eq_right (Int.le_of_lt hu)] at hnow
  exact ⟨hcanon,by omega,first_record_fresh h hu⟩

theorem hit_lt_hit {s F n j l} (h : Ceiling s F) (hj : 0 < j)
    (hl : l ≤ gain s F n) (hjl : j < l) :
    hit s F j < hit s F l := by
  have hj' : j ≤ gain s F n := by omega
  have hl' : 0 < l := by omega
  have h0 := (first_exact h hj (hit_first hj')).1
  have h1 := (first_exact h hl' (hit_first hl)).1
  by_contra! ht
  have hm := gain_mono s F ht
  omega

def headingIndex : Heading → Fin 4
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

theorem headingIndex_injective : Function.Injective headingIndex := by
  intro h h' eq
  cases h <;> cases h' <;> simp [headingIndex] at eq ⊢

def Clean (s : State) (F : Int) (n k j : Nat) : Prop :=
  hit s F j+k ≤ n ∧ ∀ i, hit s F j+k ≤ i → i ≤ n → F+(j:Int) ≤ (run s i).pos.x

def key (s : State) (F : Int) (k j : Nat) : Fin 4 × (Fin k → Bool) :=
  ((headingIndex (run s (hit s F j)).head), bits (run s (hit s F j)) k)

theorem clean_key_bound {s F n k} (hc : Ceiling s F) (hnt : ¬ Translating s)
    {S : Finset Nat} (hs : ∀ j ∈ S, 0 < j ∧ j ≤ gain s F n ∧ Clean s F n k j) :
    #S ≤ 4 * 2^k := by
  apply le_trans (card_le_card_of_injOn (key s F k)
    (t := (univ : Finset (Fin 4 × (Fin k → Bool)))) (fun _ _ => mem_univ _ ) ?_)
  · simp
  · have eqFor : ∀ a b, a ∈ S → b ∈ S → a < b → key s F k a ≠ key s F k b := by
      intro a b ha hb hab he
      obtain ⟨hap,haR,haC⟩ := hs a ha
      obtain ⟨hbp,hbR,hbC⟩ := hs b hb
      have ht := hit_lt_hit hc hap hbR hab
      have ta := first_exact hc hap (hit_first haR)
      have tb := first_exact hc hbp (hit_first hbR)
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      apply hnt
      apply clean_record_key_injective ht (by rw [ta.2.1,tb.2.1]; omega)
        ta.2.2 tb.2.2 (headingIndex_injective he1.symm) he2.symm
      intro i hi his
      rw [ta.2.1]
      exact haC.2 i hi (by have h := hbC.1; omega)
    intro a ha b hb he
    apply Classical.byContradiction
    intro hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (eqFor a b ha hb h) he
    · exact (eqFor b a hb ha h) he.symm

theorem crossing_below (s : State) (L : Int) {a t : Nat} (hat : a ≤ t)
    (ha : L ≤ (run s a).pos.x) (ht : (run s t).pos.x < L) :
    ∃ i, a ≤ i ∧ i < t ∧ (run s i).pos.x = L ∧ (run s (i+1)).pos.x = L-1 := by
  induction t with
  | zero =>
    have e : a=0 := by omega
    subst a
    omega
  | succ t ih =>
    have hle : a ≤ t := by
      by_contra h
      have e : a=t+1 := by omega
      rw [e] at ha
      omega
    by_cases hprev : (run s t).pos.x < L
    · obtain ⟨i,hi1,hi2,he,hf⟩ := ih hle hprev
      exact ⟨i,hi1,by omega,he,hf⟩
    · have hstep := (step_x (run s t)).1
      rw [← run_succ] at hstep
      exact ⟨t,hle,by omega,by omega,by omega⟩

/-- A long backward crossing is charged to at most one record level:
    the level is exactly the head coordinate at its departure. -/
theorem chargeable_record {s F n b k j} (hc : Ceiling s F)
    (hjp : 0 < j) (hjb : j+b ≤ gain s F n)
    (hk : hit s F j + k ≤ n)
    (quick : hit s F (j+b) ≤ hit s F j+k)
    (notClean : ¬ Clean s F n k j) :
    ∃ i, i < n ∧ (run s i).pos.x = F+j ∧
      (run s (i+1)).pos.x = F+(j:Int)-1 ∧
      F+(j+b : Nat) ≤ roof s F i := by
  have huv : ∃ t, hit s F j+k ≤ t ∧ t ≤ n ∧ (run s t).pos.x < F+j := by
    by_contra! h
    apply notClean
    exact ⟨hk,h⟩
  obtain ⟨t,ht1,ht2,ht3⟩ := huv
  have hen := (first_exact hc (j:=j+b) (by omega) (hit_first hjb)).2.1
  obtain ⟨i,hi1,hi2,hi3,hi4⟩ := crossing_below s (F+j)
    (a:=hit s F (j+b)) (by omega) (by omega) ht3
  have hhm := roof_mono s F hi1
  have hmax := (roof_valid hc (hit s F (j+b))).1
  exact ⟨i,by omega,hi3,hi4,by omega⟩

#print axioms clean_key_bound
#print axioms chargeable_record

end
end Langton.Velocity
