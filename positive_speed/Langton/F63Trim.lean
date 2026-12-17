import Langton.F63Graph
import Langton.F63Clock

/-! # F63 §1. Allowances for filtering the live stock

At cut t a real encoded writer w has age t+1-w, and a real encoded
eraser r has remaining wait r-1-t. An absent endpoint automatically
passes its own time test. This convention only describes the finite
observation, without asserting that an absent eraser ever occurs.
-/

namespace Langton.F63
open Finset

/-- Live sites more than D away, older than L, with at least L calls
left to wait. Only the two censored endpoints have unlimited ages/waits. -/
def trimmed (c : State) (T : ℕ) (S : Finset V) (t D L : ℕ) : Finset V :=
  (active S t).filter fun I =>
    D < sup I.site (run c t).pos ∧ (I.w = 0 ∨ I.w+L ≤ t) ∧ (T < I.r ∨ t+L < I.r)

theorem box_card (D : ℕ) : (box D).card = (2*D+1)^2 := by
  have line : (Icc (-(D : ℤ)) (D : ℤ)).card = 2*D+1 := by
    rw [Int.card_Icc]
    omega
  simp only [box,card_product,line,pow_two]

variable {c : State} {T : ℕ} {S : Finset V} {t D L K : ℕ}

/-- Recent writers inject into the L dates immediately preceding the cut. -/
private theorem recent_card (h : Sound c T S) (lt : t < T) (L : ℕ) :
    ((active S t).filter (fun I => 0 < I.w ∧ t < I.w+L)).card ≤ L := by
  refine le_trans (card_le_card_of_injOn (fun I : V => t-I.w) ?_ ?_)
    (card_range L).le
  · intro I i
    obtain ⟨a,_,recent⟩ := mem_filter.mp i
    have := (mem_filter.mp a).2.1
    exact mem_range.mpr (by change t-I.w < L; omega)
  · intro I i J j eq
    obtain ⟨a,pos,_⟩ := mem_filter.mp i
    obtain ⟨b,_,_⟩ := mem_filter.mp j
    obtain ⟨u,l,_⟩ := mem_filter.mp a
    obtain ⟨v,m,_⟩ := mem_filter.mp b
    change t-I.w = t-J.w at eq
    exact end_unique (h I u) (h J v) (t:=I.w-1) (by omega) (.inl (by omega)) (.inl (by omega))

/-- Imminent erasers inject into the L dates starting at the cut. -/
private theorem imminent_card (h : Sound c T S) (t L : ℕ) :
    ((active S t).filter (fun I => I.r ≤ T ∧ I.r ≤ t+L)).card ≤ L := by
  refine le_trans (card_le_card_of_injOn (fun I : V => I.r-(t+1)) ?_ ?_)
    (card_range L).le
  · intro I i
    obtain ⟨a,_,soon⟩ := mem_filter.mp i
    have := (mem_filter.mp a).2.2
    exact mem_range.mpr (by change I.r-(t+1) < L; omega)
  · intro I i J j eq
    obtain ⟨a,lim,_⟩ := mem_filter.mp i
    obtain ⟨b,_,_⟩ := mem_filter.mp j
    obtain ⟨u,_,l⟩ := mem_filter.mp a
    obtain ⟨v,_,m⟩ := mem_filter.mp b
    change I.r-(t+1) = J.r-(t+1) at eq
    exact end_unique (h I u) (h J v) (t:=I.r-1) (by omega) (.inr (by omega)) (.inr (by omega))

/-- Simultaneously active versions inject into sites of the near square. -/
private theorem nearby_card (h : Sound c T S) (t D : ℕ) :
    ((active S t).filter (fun I => sup I.site (run c t).pos ≤ D)).card ≤ (2*D+1)^2 := by
  refine le_trans (card_le_card_of_injOn (fun I : V => I.site - (run c t).pos) ?_ ?_)
    (box_card D).le
  · intro I i
    have dist := (mem_filter.mp i).2
    unfold sup at dist
    simp only [box,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub]
    omega
  · intro I i J j eq
    obtain ⟨u,l⟩ := mem_filter.mp (mem_filter.mp i).1
    obtain ⟨v,m⟩ := mem_filter.mp (mem_filter.mp j).1
    exact live_unique (h I u) (h J v) l m (sub_left_inj.mp eq)

/-- Counting only the older, non-imminent, distant versions costs at most
two windows of L endpoint dates and one square of nearby sites. -/
theorem trimmed_bound (h : Sound c T S) (lt : t < T)
    (low : (trimmed c T S t D L).card ≤ K) :
    (active S t).card ≤ K + 2*L + (2*D+1)^2 := by
  let A := (active S t).filter (fun I => 0 < I.w ∧ t < I.w+L)
  let B := (active S t).filter (fun I => I.r ≤ T ∧ I.r ≤ t+L)
  let C := (active S t).filter (fun I => sup I.site (run c t).pos ≤ D)
  let U := trimmed c T S t D L
  have full : active S t ⊆ U ∪ (A ∪ B) ∪ C := by
    intro I i
    simp only [U,A,B,C,trimmed,mem_union,mem_filter,i,true_and]
    omega
  have a : A.card ≤ L := recent_card h lt L
  have b : B.card ≤ L := imminent_card h t L
  have d : C.card ≤ (2*D+1)^2 := nearby_card h t D
  have ab := card_union_le A B
  have uab := card_union_le U (A ∪ B)
  have total := card_union_le (U ∪ (A ∪ B)) C
  change U.card ≤ K at low
  exact (card_le_card full).trans (by omega)

end Langton.F63
