import Langton.F63TrafficMain

/-! C72 §4. Traffic crossing the exterior boundary of two rows. -/

namespace Langton.F63.Traffic
open Finset

/-- Number of nonempty maximal consecutive runs inside P on dates [0,T).
A visit in progress at the initial or final date is included. -/
def runCount (P : Finset ℕ) (T : ℕ) :=
  ((range T).filter (fun t => t ∈ P ∧ (t=0 ∨ t-1 ∉ P))).card

/-- Index an edge by its first date. -/
def switches (P : Finset ℕ) (T : ℕ) :=
  (range (T-1)).filter (fun t => ¬ (t ∈ P ↔ t+1 ∈ P))

theorem twice_runs (P : Finset ℕ) (t : ℕ) :
    2*runCount P (t+1) = (if 0 ∈ P then 1 else 0) + (if t ∈ P then 1 else 0) +
      (switches P (t+1)).card := by
  simp only [runCount,switches,Nat.add_sub_cancel,← Nat.count_eq_card_filter_range]
  induction t with
  | zero =>
    by_cases h : 0 ∈ P <;> simp [h,Nat.count_one]
  | succ t ih =>
    rw [Nat.count_succ _ (t+1), Nat.count_succ (fun i => ¬ (i ∈ P ↔ i+1 ∈ P)) t]
    by_cases h : t ∈ P <;> by_cases e : t+1 ∈ P <;>
      simp [h,e] at ih ⊢ <;> omega

def onRows (c : State) (y : ℤ) (t : ℕ) :=
  (run c t).pos.2 = y ∨ (run c t).pos.2 = y+1

/-- Exactly one endpoint in the two rows, and both dates observed.
The equality of x coordinates makes the vertical restriction explicit. -/
noncomputable def exterior (c : State) (T : ℕ) (y : ℤ) : Finset ℕ := by
  classical
  exact (range (T-1)).filter (fun t => (run c t).pos.1 = (run c (t+1)).pos.1 ∧
    ¬ (onRows c y t ↔ onRows c y (t+1)))

variable {c : State} {T W R G : ℕ} {x y : ℤ}

theorem exterior_bound
    (span : ∀ t < T, x ≤ (run c t).pos.1 ∧ (run c t).pos.1 < x+W) :
    runCount (visits c T x y W) T ≤ 1 + (exterior c T y).card / 2 := by
  classical
  have mem (t : ℕ) (ht : t < T) : t ∈ visits c T x y W ↔ onRows c y t := by
    simp [visits,InRect,onRows,ht,(span t ht).1,(span t ht).2]
  have sub : switches (visits c T x y W) T ⊆ exterior c T y := by
    intro t h
    obtain ⟨ht,bad⟩ := mem_filter.mp h
    have lt := mem_range.mp ht
    rw [mem t (by omega),mem (t+1) (by omega)] at bad
    unfold exterior
    refine mem_filter.mpr ⟨ht,?_,bad⟩
    have ne : (run c t).pos.2 ≠ (run c (t+1)).pos.2 := by
      intro eq
      exact bad (by unfold onRows; rw [eq])
    simp only [run,step,Prod.fst_add,Prod.snd_add] at ne ⊢
    cases e : turn ((run c t).board (run c t).pos) (run c t).dir <;>
      simp [e,vec] at ne ⊢
  have le := card_le_card sub
  cases T with
  | zero => simp [runCount]
  | succ t =>
    have eq := twice_runs (visits c (t+1) x y W) t
    split_ifs at eq <;> omega

end Langton.F63.Traffic
