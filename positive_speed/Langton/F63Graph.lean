import Langton.F63Trace

/-! F63 §1. A path counts edges. Vertex sets identify versions, not sites. -/

namespace Langton.F63
open Finset

def Path (S : Finset V) (R k : ℕ) (f : ℕ → V) :=
  (∀ i, i ≤ k → f i ∈ S) ∧ (∀ i, i < k → Arrow R (f i) (f (i+1)))

def PathSet (S : Finset V) (R k : ℕ) (U : Finset V) :=
  ∃ f, Path S R k f ∧ U = (Finset.range (k+1)).image f

def Packing (S : Finset V) (R k : ℕ) (P : Finset (Finset V)) :=
  (∀ U ∈ P, PathSet S R k U) ∧ ∀ U ∈ P, ∀ W ∈ P, U ≠ W → Disjoint U W

noncomputable def holes (S : Finset V) (T : ℕ) := by
  classical
  exact (Finset.range T).filter (fun t => ¬ Has S t)

def CompletedPath (c : State) (T R k : ℕ) (f : ℕ → V) :=
  (∀ i, i ≤ k → Genuine c T (f i)) ∧ (∀ i, i < k → Arrow R (f i) (f (i+1)))

variable {c : State} {S : Finset V} {R k T : ℕ} {f : ℕ → V}

/-- The middle k+1 vertices of an observed (k+2)-edge path have *both*
    endpoints in the observed prefix, even with founders and open writes. -/
theorem censor (h : Sound c T S) (p : Path S R (k+2) f) :
    CompletedPath c T R k (fun i => f (i+1)) := by
  constructor
  · intro i hi
    have w := (p.2 i (by omega)).1
    have r := (p.2 (i+1) (by omega)).2.2.1
    have lim := (h _ (p.1 (i+1+1) (by omega))).limit
    change Genuine c T (f (i+1))
    exact genuine (h _ (p.1 (i+1) (by omega))) ⟨by omega,by omega⟩
  · exact fun i hi => p.2 (i+1) (by omega)

theorem path_strict (p : Path S R k f) {i j : ℕ} (lt : i < j) (le : j ≤ k) :
    (f i).w < (f j).w ∧ (f i).r < (f j).r := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := p.2 j le
    by_cases h : i = j
    · subst i
      exact ⟨e.1,e.2.2.1⟩
    · obtain ⟨a,b⟩ := ih (by omega) (by omega)
      exact ⟨a.trans e.1,b.trans e.2.2.1⟩

theorem path_size {U : Finset V} (h : PathSet S R k U) : U.card = k+1 := by
  obtain ⟨f,p,rfl⟩ := h
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  simp only [mem_coe,mem_range] at hi hj
  rcases lt_trichotomy i j with a|a|a
  · have := (path_strict p a (by omega)).1
    rw [eq] at this
    omega
  · exact a
  · have := (path_strict p a (by omega)).1
    rw [eq] at this
    omega

theorem holes_empty (all : ∀ t < T, Has S t) : holes S T = ∅ := by
  classical
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨t,ht⟩
  obtain ⟨l,b⟩ := mem_filter.mp ht
  exact b (all t (mem_range.mp l))

theorem full_ledger (h : Sound c T S) (all : ∀ t < T, Has S t) :
    ∀ I, Valid c T I → I ∈ S := by
  intro I v
  have ex : ∃ i < T, EndAt I i := by
    have := v.order
    have := v.limit
    rcases v.seen with w|r
    · exact ⟨I.w-1,by omega,.inl (by omega)⟩
    · exact ⟨I.r-1,by omega,.inr (by omega)⟩
  obtain ⟨i,lt,e⟩ := ex
  obtain ⟨J,j,d⟩ := all i lt
  exact (end_unique v (h J j) lt e d).symm ▸ j

/-- Physical low stock is stated without counting any infinite set by zero. -/
def Low (c : State) (K t : ℕ) :=
  ∃ B : Finset Point, B.card ≤ K ∧ ∀ p, (run c t).board p = true → p ∈ B

theorem depth_le {K t : ℕ} (h : Sound c T S) (b : Low c K t) :
    (active S t).card ≤ K := by
  obtain ⟨B,small,hit⟩ := b
  refine le_trans (card_le_card_of_injOn V.site ?_ ?_) small
  · intro I i
    obtain ⟨i,l⟩ := mem_filter.mp i
    exact hit _ ((h I i).painted t l)
  · intro I i J j eq
    obtain ⟨i,l⟩ := mem_filter.mp i
    obtain ⟨j,m⟩ := mem_filter.mp j
    exact live_unique (h I i) (h J j) l m eq

end Langton.F63
