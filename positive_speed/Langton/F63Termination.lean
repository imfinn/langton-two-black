import Langton.F63Count
import Langton.F63Race

/-! ## F63 §2 and A78b §1. Why the compact search terminates

A late, long completed lifetime has a genuinely completed predecessor.
The time threshold is chosen anew at each depth so that the predecessor
cannot be a boundary payment. This proof only uses a qualitative clock.
-/
namespace Langton.F63
open Finset

theorem ink_run (c : State) (hf : FiniteInk c) (n : ℕ) : FiniteInk (run c n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    apply (ih.insert (run c n).pos).subset
    intro p hp
    by_cases e : p = (run c n).pos
    · exact Or.inl e
    · exact Or.inr (by simpa [run,step,e] using hp)

theorem restart_founders (c : State) (hf : FiniteInk c) (a : ℕ) :
    ∃ u ≥ a, ∀ t ≥ u, read c t = true →
      ∃ i, a ≤ i ∧ i < t ∧ (run c i).pos = (run c t).pos := by
  obtain ⟨b,h⟩ := founders_finish _ (ink_run c hf a)
  refine ⟨a+b,by omega,?_⟩
  intro t ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ t by omega)
  intro black
  rw [show read c (a+n) = read (run c a) n by simp only [read,run_add]] at black
  obtain ⟨i,lt,pos⟩ := h n (by omega) black
  exact ⟨a+i,by omega,by omega,by simpa only [run_add] using pos⟩

variable {H : ℕ → ℕ} {c : State}

theorem late_path (clk : Clock H) (hf : FiniteInk c) (R k : ℕ) :
    ∃ U : ℕ, ∀ (T : ℕ) (S : Finset V), Sound c T S → (∀ t < T, Has S t) →
      ∀ I ∈ S, I.r ≤ T → U < I.r → I.w + bound H R k < I.r →
      ∃ f, CompletedPath c T R k f ∧ f k = I := by
  induction k with
  | zero =>
    obtain ⟨U,_,use⟩ := restart_founders c hf 0
    refine ⟨U,?_⟩
    intro T S h _ I i endIn late _
    have vi := h I i
    have ir : I.r=I.r-1+1 := by omega
    obtain ⟨pos,col⟩ := vi.eraser _ ir (by omega)
    obtain ⟨t,_,lt,eq⟩ := use _ (by omega) col
    have full : 0 < I.w := by
      by_contra! no
      exact vi.unused t (by omega) (by omega) (eq.trans pos)
    exact ⟨fun _ => I,⟨fun _ _ => genuine vi ⟨full,endIn⟩,by simp⟩,rfl⟩
  | succ k ih =>
    obtain ⟨U,hU⟩ := ih
    obtain ⟨V₀,_,use⟩ := restart_founders c hf (U + bound H R k)
    refine ⟨V₀,?_⟩
    intro T S h all I i endIn late big
    have vi := h I i
    have ord := vi.order
    have ir : I.r=I.r-1+1 := by omega
    obtain ⟨pos,col⟩ := vi.eraser _ ir (by omega)
    obtain ⟨t,a,lt,eq⟩ := use _ (by omega) col
    have full : U + bound H R k < I.w := by
      by_contra! no
      exact vi.unused t (by omega) (by omega) (eq.trans pos)
    have iw : I.w=I.w-1+1 := by omega
    rw [bound] at big
    obtain ⟨J,s,e,long,q,l,r,jr⟩ := previous_arrow (H:=H) (clk _ _) h (threshold H R k) iw ir i
      (by omega) (fun t _ u => all t (by omega)) (by omega)
    have jlong : J.w + bound H R k < J.r := by
      by_contra! no
      exact long ⟨⟨by omega,by omega⟩,no⟩
    obtain ⟨f,p,last⟩ := hU T S h all J s (by omega) (by omega) jlong
    let g (a : ℕ) := if a ≤ k then f a else I
    refine ⟨g,⟨?_,?_⟩,by simp [g]⟩
    · intro a ha
      unfold g
      split
      · exact p.1 _ (by omega)
      · exact genuine vi ⟨by omega,endIn⟩
    · intro a ha
      by_cases lt : a < k
      · simpa [g,lt.le,show a+1 ≤ k from lt] using p.2 a lt
      · obtain rfl : a = k := by omega
        simpa [g,last] using e

end Langton.F63

namespace Langton.F63

/-- First positive returns at White sites give a genuine vertex in the
    ledger. Nothing after the return is required. -/
theorem actual_return {c : State} {w r T : ℕ} {S : Finset V}
    (h : Sound c T S) (all : Has S w)
    (lt : w < r) (rt : r < T) (eq : (run c w).pos = (run c r).pos)
    (white : read c w = false)
    (gap : ∀ j, w < j → j < r → (run c j).pos ≠ (run c r).pos) :
    ∃ I ∈ S, I.w = w+1 ∧ I.r = r+1 := by
  obtain ⟨I,i,e⟩ := all
  have vi := h I i
  obtain ⟨p,a,_⟩ := atCall vi (lt.trans rt) e
  have iw := a white
  have := vi.order
  refine ⟨I,i,iw,?_⟩
  rcases lt_trichotomy I.r (r+1) with l|m|u
  · exact (gap (I.r-1) (by omega) (by omega)
      (((vi.eraser _ (by omega) (by omega)).1.trans p.symm).trans eq)).elim
  · exact m
  · exact (vi.unused r (by omega) u (eq.symm.trans p)).elim

theorem translation_or_chain (c : State) (hf : FiniteInk c) (R k : ℕ) :
    EventuallyTranslating c ∨ ∃ T f, CompletedPath c T R k f := by
  classical
  by_cases yes : ∃ T f, CompletedPath c T R k f
  · exact Or.inr yes
  left
  obtain ⟨H,clk⟩ := clock_exists
  obtain ⟨U,late⟩ := late_path clk hf R k
  apply translates_of_late_bound c hf (bound H R k) U
  intro i hi w lt eq col first
  obtain ⟨S,h,all⟩ := ledger c (i+1)
  obtain ⟨I,mem,iw,ir⟩ := actual_return h (all w (by omega)) lt (by omega) eq col first
  by_contra! big
  obtain ⟨f,p,_⟩ := late _ S h all I mem (by omega) (by omega) (by omega)
  exact yes ⟨i+1,f,p⟩

/-- Persistent late patterns for every finite seed without a translating
    tail. The chosen observation starts at an arbitrary date a. -/
theorem arbitrarily_late_chains (c : State) (hf : FiniteInk c)
    (nt : ¬ EventuallyTranslating c) (a R k : ℕ) :
    ∃ T f, CompletedPath (run c a) T R k f := by
  apply (translation_or_chain _ (ink_run c hf a) R k).resolve_left
  rintro ⟨t,P,D,tr⟩
  exact nt ⟨a+t,P,D,by rw [run_add];exact tr⟩

end Langton.F63
