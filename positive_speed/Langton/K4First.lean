import Langton.K4Clip
import Langton.K4Landing

/-!
# First distant payments of long middle-rank versions

Work in the original finite recording with no deletion of dates. A first
distant Black in the forward or reversed clock is an extreme-rank endpoint
and the prefix through its landing pose is reproduced by a compact mask.
-/

namespace Langton.F63.B92
open Finset
open scoped Classical
variable {R D L d : ℕ}

private theorem first_payment (s : State) (n : ℕ) (free : Free s n R 4)
    (hit : (run s n).pos = s.pos)
    (gap : ∀ i, 0 < i → i < n → (run s i).pos ≠ s.pos)
    (big : raceClock R 4 d < n) :
    ∃ t, 0 < t ∧ t < n ∧ d < sup (run s t).pos s.pos ∧ read s t = true ∧
      (∀ i, i < t → (run s i).pos ≠ (run s t).pos) ∧ Landing R d (relPos s t) := by
  let P := fun t => s.board (run s t).pos = true ∧ d < sup (run s t).pos s.pos
  have ex : ∃ t, t < n ∧ P t := by
    by_contra! no
    apply not_le_of_gt big
    apply race_at s n R 4 free d (by omega) hit gap
    exact fun i hi black => le_of_not_gt (fun gt => no i hi ⟨black,gt⟩)
  let t := Nat.find ex
  obtain ⟨lt,black,far⟩ := Nat.find_spec ex
  change t < n at lt
  change s.board (run s t).pos = true at black
  change d < sup (run s t).pos s.pos at far
  have before (i) (hi : i < t) : ¬ P i := fun a => Nat.find_min ex hi ⟨hi.trans lt,a⟩
  have clear (i) (hi : i < t) : (run s i).pos ≠ (run s t).pos := by
    intro e
    apply before i hi
    unfold P
    rw [e]
    exact ⟨black,far⟩
  have p := clipped_prefix s t d (fun i hi b => le_of_not_gt fun g => before i hi ⟨b,g⟩)
  refine ⟨t,?_,lt,far,?_,clear,encode d s,t,free_clip _ _ _ _ _ p (free_mono lt.le free),
    (p.1 t le_rfl).1.symm⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at far
    simp [run,sup] at far
  · exact (unchanged s _ (Nat.zero_le t) (fun j _ hj => clear j hj)).trans black

private theorem backward_payment (c : State) (w r : ℕ) (lt : w < r)
    (free : Free (run c (w+1)) (r-w) R 4)
    (hit : (run c r).pos = (run c w).pos)
    (gap : ∀ i, w < i → i < r → (run c i).pos ≠ (run c w).pos)
    (big : raceClock R 4 d < r-w) :
    ∃ t, w < t ∧ t < r ∧ d < sup (run c t).pos (run c r).pos ∧ read c t = false ∧
      (∀ j, t < j → j ≤ r → (run c j).pos ≠ (run c t).pos) ∧
      Landing R d ((run c t).pos - (run c r).pos) := by
  let s := inverse (run (run c w) (r-w+1))
  have p (i) (le : i ≤ r-w) : (run s i).pos = (run c (r-i)).pos := by
    rw [show s = _ from rfl,inverse_run_pos _ _ _ le,← run_add,show w+(r-w-i) = r-i by omega]
  have pose : s.pos = (run c r).pos := p 0 (by omega)
  have clean : Free s (r-w) R 4 := free_reverse (run c w) _ _ _ free
  obtain ⟨u,lo,hi,far,black,clear,land⟩ := first_payment s _ clean
    (by rw [p _ le_rfl,show r-(r-w) = w by omega,pose,hit])
    (fun i l h => by rw [p _ h.le,pose,hit];exact gap _ (by omega) (by omega)) big
  unfold relPos at land
  rw [p _ hi.le,pose] at far land
  refine ⟨r-u,by omega,by omega,far,?_,?_,land⟩
  · have e := (reverse_call (run c w) (r-w) u hi).2
    change read s u = !(read (run c (w+1)) (r-w-1-u)) at e
    unfold read at e black ⊢
    rw [black,← run_add,show w+1+(r-w-1-u) = r-u by omega] at e
    simpa using e.symm
  · intro j jl jh
    have e := clear (r-j) (by omega)
    rw [p _ (by omega),p _ hi.le,show r-(r-j) = j by omega] at e
    exact e

private theorem forward_payment (c : State) (w r : ℕ) (lt : w < r)
    (free : Free (run c w) (r-w) R 4)
    (hit : (run c r).pos = (run c w).pos)
    (gap : ∀ i, w < i → i < r → (run c i).pos ≠ (run c w).pos)
    (big : raceClock R 4 d < r-w) :
    ∃ t, w < t ∧ t < r ∧ d < sup (run c t).pos (run c w).pos ∧ read c t = true ∧
      (∀ j, w ≤ j → j < t → (run c j).pos ≠ (run c t).pos) ∧
      Landing R d ((run c t).pos - (run c w).pos) := by
  obtain ⟨u,lo,hi,far,black,clear,land⟩ := first_payment (run c w) _ free
    (by rw [← run_add,Nat.add_sub_of_le lt.le,hit])
    (fun i l h => by rw [← run_add];exact gap _ (by omega) (by omega)) big
  unfold relPos at land
  unfold read at black
  rw [← run_add] at far black land
  refine ⟨w+u,by omega,by omega,far,black,?_,land⟩
  intro j jl jh
  have e := clear (j-w) (by omega)
  rw [← run_add,← run_add,Nat.add_sub_of_le jl] at e
  exact e

namespace Recording

/-- Both time directions pay on a genuine crossing version. We keep its
native endpoint, rank, lifetime and relative landing displacement. -/
theorem middle_payment (a : Recording R 4 D L) {I : V} (mem : I ∈ a.S)
    (mid : a.ρ I = 1 ∨ a.ρ I = 2)
    (all : ∀ t, I.w ≤ t + 1 → t < I.r → Has a.S t)
    (rd : R ≤ d) (big : I.w + raceClock R 4 d < I.r) :
    ∃ J ∈ a.S, (a.ρ J = 0 ∨ a.ρ J = 3) ∧ J.w + d < J.r ∧ Landing R d (J.site-I.site) ∧
      ∃ t, I.w ≤ t ∧ t+1 < I.r ∧ EndAt J t := by
  obtain ⟨w,r,iw,ir,wr,rt,pw,_,pr,_,unused⟩ := genuine (a.sound _ mem) (a.full _ mem)
  have hit := pr.trans pw.symm
  have gap (i) (l : w < i) (u : i < r) : (run a.c i).pos ≠ (run a.c w).pos := by
    rw [pw];exact unused i l u
  rcases mid with lo|hi
  · have free := free_ranked a.sound a.ranked w (r-w) (by omega)
      (fun t l u => all t (by omega) (by omega))
    obtain ⟨t,l,g,dst,col,first,land⟩ := forward_payment a.c w r wr free hit gap
      (d:=d) (by omega)
    obtain ⟨J,s,e⟩ := all t (by omega) (by omega)
    have vj := a.sound J s
    obtain ⟨pt,_,f⟩ := atCall vj (g.trans rt) e
    have jr := f col
    have jw : J.w ≤ w := by
      by_contra! no
      have := vj.order
      exact first (J.w-1) (by omega) (by omega) ((vj.writer _ (by omega)).1.trans pt.symm)
    have len := dst.trans_le (sup_run a.c w t l.le)
    rw [pt,pw] at dst land
    have arrow : Arrow R J I := ⟨by omega,by omega,by omega,rd.trans_lt dst⟩
    have := a.ranked.2 J s I mem arrow
    exact ⟨J,s,.inl (by omega),by omega,land,t,by omega,by omega,e⟩
  · have free := free_ranked a.sound a.ranked (w+1) (r-w) (by omega)
      (fun t l u => all t (by omega) (by omega))
    obtain ⟨t,l,g,dst,col,last,land⟩ := backward_payment a.c w r wr free hit gap
      (d:=d) (by omega)
    obtain ⟨J,s,e⟩ := all t (by omega) (by omega)
    have vj := a.sound J s
    obtain ⟨pt,f,_⟩ := atCall vj (g.trans rt) e
    have jw := f col
    have jr : r+1 < J.r := by
      by_contra! no
      have := vj.order
      exact last (J.r-1) (by omega) (by omega)
        ((vj.eraser _ (by omega) (by omega)).1.trans pt.symm)
    rw [sup_symm] at dst
    have len := dst.trans_le (sup_run a.c t r g.le)
    rw [pt,pr] at dst land
    have arrow : Arrow R I J := ⟨by omega,by omega,by omega,rd.trans_lt dst⟩
    have := a.ranked.2 I mem J s arrow
    have := a.ranked.1 J s
    exact ⟨J,s,.inr (by omega),by omega,land,t,by omega,by omega,e⟩

end Recording
end Langton.F63.B92
