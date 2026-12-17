import Langton.B92Base
import Langton.B92SourceLetter
import Langton.B92SourceFinite

/-!
# C75 §4. A role with no incoming family is a genuine periodic source

Work with one replay. A finite calendar window has no incoming payment
from a different role, so in sufficiently late representatives every
Black read has its writer in a larger finite window. Peeling backwards
through k such enlargements gives a common mask radius. Every calendar
cut therefore has a genuine finite launch matching its entire future,
and the full two-sided signed motion has a uniformly bounded period.
-/

namespace Langton.F63.B92.Replay
open Filter Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
variable (h : Replay A x)

private theorem some_lag (v : Word) (no : h.role v ≤ h.role (v*star)) :
    ∃ d : ℕ, ∀ᶠ i in atTop, h.time i v < h.time i (v*star) + d := by
  have not_far : ¬ Far x (v*star) v := fun f => not_lt_of_ge no ((h.less _ _).mpr f)
  unfold Far at not_far
  push_neg at not_far
  obtain ⟨d,bad⟩ := not_far
  refine ⟨d,?_⟩
  filter_upwards [h.gap (v*star) v d] with i e
  exact lt_of_not_ge (mt e.mpr bad)

/-- A finite window expands to the left just far enough to include the
writers of all its erasers. Outgoing versions may have arbitrary lengths. -/
private theorem source_dates (w : Word)
    (src : ∀ v, h.role v = h.role w → h.role v ≤ h.role (v*star)) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ ∀ᶠ i in atTop,
      M ≤ h.time i w ∧ h.time i w + M + 1 ≤ (A (h.n i)).T ∧
      ∀ t, h.time i w - M ≤ t → t < h.time i w + M + 1 →
        ∃ I ∈ (A (h.n i)).S, EndAt I t ∧ h.time i w < I.w + N := by
  choose d lag using fun z : ℤ => h.some_lag (w*tick^z) (src _ (h.zrole w z))
  let W := Icc (-(M:ℤ)) M
  let N := M + W.sup d
  refine ⟨N,Nat.le_add_right _ _,?_⟩
  have obs := (eventually_all_finset W).mpr fun z _ =>
    (h.ztime w z).and ((h.good (w*tick^z)).and
      ((h.endpoints (w*tick^z)).and (lag z)))
  filter_upwards [obs] with i fixed
  obtain ⟨l,_,_⟩ := fixed (-(M:ℤ)) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  obtain ⟨r,g,_⟩ := fixed (M:ℤ) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  refine ⟨by omega,by omega,?_⟩
  intro t lo hi
  let z := (t:ℤ) - h.time i w
  have mem : z ∈ W := mem_Icc.mpr ⟨by unfold z;omega,by unfold z;omega⟩
  obtain ⟨date,good,ends,age⟩ := fixed z mem
  have match_date : t = h.time i (w*tick^z) := by unfold z at date ⊢; omega
  obtain ⟨si,hit⟩ := (A (h.n i)).chosen (h.idx i (w*tick^z)) good.1
  have lim := le_sup (f:=d) mem
  rw [match_date]
  refine ⟨h.vert i (w*tick^z),si,hit,?_⟩
  unfold N
  omega

/-- On every prescribed finite calendar interval, all paid versions
below rank j eventually obey the j-th radius bound. -/
private theorem source_young (w : Word)
    (src : ∀ v, h.role v = h.role w → h.role v ≤ h.role (v*star)) (j M : ℕ) :
    ∀ᶠ i in atTop, M ≤ h.time i w ∧
      Young (A (h.n i)).S (A (h.n i)).T R k (A (h.n i)).ρ j
        (h.time i w - M) (h.time i w + M + 1) := by
  induction j generalizing M with
  | zero =>
    obtain ⟨N,_,dates⟩ := h.source_dates w src M
    filter_upwards [dates] with i facts
    obtain ⟨lo,hi,window⟩ := facts
    refine ⟨lo,hi,?_,?_⟩
    · intro t l r
      obtain ⟨I,si,hit,_⟩ := window t l r
      exact ⟨I,si,hit⟩
    · intro I si lt
      omega
  | succ j ih =>
    obtain ⟨N,mn,dates⟩ := h.source_dates w src M
    filter_upwards [dates,ih N] with i facts prior
    obtain ⟨lo,hi,window⟩ := facts
    obtain ⟨left,old⟩ := prior
    refine ⟨lo,hi,?_,?_⟩
    · intro t l r
      obtain ⟨I,si,hit,_⟩ := window t l r
      exact ⟨I,si,hit⟩
    · intro I si low t l r er
      obtain ⟨J,sj,hit,early⟩ := window t l r
      have sound := (A (h.n i)).sound
      obtain rfl := end_unique (sound I si) (sound J sj) (r.trans_le hi) (Or.inr er) hit
      exact old.internal sound (A (h.n i)).ranked si low (by omega) (by omega)

/-- In actual replay coordinates the letter at offset n stabilizes. -/
theorem replay_letter (w : Word) (n : ℕ) :
    ∀ᶠ i in atTop, letter (h.state i w) n = signed x (w*tick^(n:ℤ)) := by
  let v := w*tick^(n:ℤ)
  filter_upwards [h.ztime w (n:ℤ),h.color v,h.direction v] with i date paint dir
  have eq : h.time i w+n = h.time i v := by unfold v; omega
  change ( (run (run (A (h.n i)).c (h.time i w)) n).dir,
    read (run (A (h.n i)).c (h.time i w)) n) = _
  unfold read
  rw [←run_add,eq]
  exact Prod.ext dir paint

/-- The *entire* signed future of any source cut agrees with an
ordinary trajectory from a centered finite mask. -/
theorem source_mask (w : Word)
    (src : ∀ v, h.role v = h.role w → h.role v ≤ h.role (v*star)) :
    ∃ m : Mask (sourceRadius R k), ∀ n : ℕ,
      letter (launch (sourceRadius R k) m) n = signed x (w*tick^(n:ℤ)) := by
  apply one_launch
  intro n
  obtain ⟨i,⟨_,ready⟩,letters⟩ := ((h.source_young w src k n).and
    ((eventually_all_finset (range n)).mpr (fun j _ => h.replay_letter w j))).exists
  let B := A (h.n i)
  let a := h.time i w
  have g : Young B.S B.T R k B.ρ k a (a+n+1) :=
    ⟨ready.limit,fun t l => ready.covered t ((Nat.sub_le a n).trans l),
      fun I si low t l => ready.small I si low t ((Nat.sub_le a n).trans l)⟩
  have eq := g.launch_prefix B.sound B.ranked (n:=n) (by omega)
  refine ⟨encode (sourceRadius R k) (h.state i w),?_⟩
  intro j hj
  exact (prefix_letter eq hj).symm.trans (letters j (mem_range.mpr hj))


/-- Realization by a single physical launch for all future dates. -/
theorem source_run (w : Word)
    (src : ∀ v, h.role v = h.role w → h.role v ≤ h.role (v*star)) :
    ∃ s : State, FiniteInk s ∧ s.pos = 0 ∧ ∀ n : ℕ,
      ((run s n).dir, read s n) = signed x (w*tick^(n:ℤ)) := by
  obtain ⟨m,eq⟩ := h.source_mask w src
  exact ⟨_,finite_launch _ m,rfl,eq⟩

/-- C75 §4. Periodicity is on every integer date, with a bound depending
only on the rank depth and the crossing separation. -/
theorem source_period (w : Word)
    (src : ∀ v, h.role v = h.role w → h.role v ≤ h.role (v*star)) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Q R k ∧ ∀ z : ℤ,
      signed x (w*tick^(z+p)) = signed x (w*tick^z) := by
  have masks (z : ℤ) := h.source_mask (w*tick^z)
    (fun v eq => src v (eq.trans (h.zrole w z)))
  choose code eq using masks
  rw [Q,← card_masks]
  apply finite_futures (fun z => signed x (w*tick^z)) code
  intro a b same n
  have left := eq a n
  have right := eq b n
  rw [same] at left
  simpa only [zpow_add,←mul_assoc] using left.symm.trans right

end Langton.F63.B92.Replay
