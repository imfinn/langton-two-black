import Langton.PairCriterion

/-! # Composing disjoint finite routes with a guaranteed total number of equal pairs
Only pairs internal to each route are needed for the lower bound.
The proof allows additional pairs to straddle a join. -/
namespace Langton.Twin
open Stack PairChronology Finset

def Route (A : Point → Prop) (p : Point) (d : Dir) (q : Point) (e : Dir) (t m : ℕ) : Prop :=
  ∃ b : Point → Bool, ∀ s : State, s.pos = p → s.dir = d →
    (∀ z, A z → s.board z = b z) →
    (∀ i < t, A (run s i).pos) ∧ (run s t).pos = q ∧ (run s t).dir = e ∧
    m ≤ hits s (t-2)

theorem hits_add (s : State) (t u : ℕ) :
    hits s (t+u) = hits s t + hits (run s t) u := by
  simp only [hits,sum_range_add,read,run_add,add_assoc]

theorem hits_mono (s : State) {t u : ℕ} (h : t ≤ u) :
    hits s t ≤ hits s u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [hits_add]
  omega

theorem hits_join (s : State) (t u : ℕ) :
    hits s (t-2) + hits (run s t) (u-2) ≤ hits s (t+u-2) := by
  by_cases h : 2 ≤ u
  · rw [show t+u-2 = t+(u-2) by omega,hits_add]
    exact Nat.add_le_add_right (hits_mono s (by omega)) _
  · rw [show u-2 = 0 by omega,show hits (run s t) 0 = 0 by simp [hits],add_zero]
    exact hits_mono s (by omega)

variable {A B : Point → Prop} {p q r : Point} {d e f : Dir} {t u m n : ℕ}

theorem Route.grow (h : Route A p d q e t m) (sub : ∀ z, A z → B z) :
    Route B p d q e t m := by
  obtain ⟨ink,hr⟩ := h
  refine ⟨ink, fun s hp hd hb => ?_⟩
  obtain ⟨path,last⟩ := hr s hp hd (fun z hz => hb z (sub z hz))
  exact ⟨fun i hi => sub _ (path i hi), last⟩

theorem Route.join (h : Route A p d q e t m) (k : Route B q e r f u n)
    (dis : ∀ z, A z → B z → False) :
    Route (fun z => A z ∨ B z) p d r f (t+u) (m+n) := by
  classical
  obtain ⟨ink,h₁⟩ := h
  obtain ⟨more,h₂⟩ := k
  refine ⟨fun z => if A z then ink z else more z, fun s hp hd hb => ?_⟩
  obtain ⟨path,hq,he,hm⟩ := h₁ s hp hd (fun z hz => by simpa [hz] using hb z (.inl hz))
  have hs : ∀ z, B z → (run s t).board z = more z := by
    intro z hz
    have na : ¬ A z := fun ha => dis z ha hz
    rw [untouched (s:=s) (z:=z) (t:=t) (fun j hj hjz => na (hjz ▸ path j hj))]
    simpa [na] using hb z (.inr hz)
  obtain ⟨path₂,hr,hf,hn⟩ := h₂ _ hq he hs
  refine ⟨?_, by rw [run_add]; exact hr, by rw [run_add]; exact hf,
    (Nat.add_le_add hm hn).trans (hits_join s t u)⟩
  intro i hi
  by_cases hit : i < t
  · exact .inl (path i hit)
  · rw [show i = t + (i-t) by omega, run_add]
    exact .inr (path₂ _ (by omega))

theorem Route.move (h : Route A p d q e t m) (v : Point) :
    Route (fun z => A (z-v)) (p+v) d (q+v) e t m := by
  obtain ⟨ink,hr⟩ := h
  refine ⟨fun z => ink (z-v), fun s hp hd hb => ?_⟩
  obtain ⟨path,final,dir,hl⟩ := hr (shift v s) (by simp [shift, hp]) hd (by
    intro z hz
    simpa [shift] using hb (z+v) (by simpa using hz))
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · have h := path i hi; rw [shift_run] at h; exact h
  · rw [shift_run] at final
    exact sub_eq_iff_eq_add.mp final
  · rw [shift_run] at dir
    exact dir
  · have eq (j : ℕ) : read (shift v s) j = read s j := by
      unfold read; rw [shift_run]; simp [shift]
    simpa only [hits,eq] using hl

end Langton.Twin
