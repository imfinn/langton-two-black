import Langton.B92Advance
import Langton.B92Assemble
import Langton.B92OuterStationary
import Langton.B92Spacing
import Langton.B92Period
import Langton.B92Select
import Langton.B92Transfer

/-!
# B92. Deep aligned nests or a literal two-axis grid

The stationary model of B91 only needs a uniform per-line cap until
its last contradiction. Here we use the same type of limit under that
cap. A high enclosing contact can be moved by joint recurrence of a
finite number of exact offsets to pure sources. Thus periodicity is
required only on the sources themselves. All designated endpoints and
padded factors are transferred together to one native recording.
-/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

open MeasureTheory

theorem Replay.grid (h : Replay A x) [LocallyFiniteOrder h.Role]
    (p : h.Priority) (esc : Escapes x) (recurs : Recurs x) (fair : Fair x)
    (joint : Returns x) (hm : 0 < m) (M : ℕ) :
    ∃ (U : Motion) (O s : Fin m → Word) (q : Slots m), U.P ≤ Q R k ∧ h.Frame M U O s q := by
  have edge (w : Word) (ne : h.role w ≠ h.role (w*star)) (N : ℕ) :
      ∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star) := by
    obtain ⟨j,_,a⟩ := h.rank_exists w
    obtain ⟨i,b,c,_⟩ := (h.repeat_rank recurs w ne j a N).1
    exact ⟨i,b,c⟩
  obtain ⟨b,hb,fq⟩ := h.common_sign esc h.marks edge
  have cof := h.cofinal p (by omega : b ≠ 0) fq esc fair
  obtain ⟨U,small,⟨B⟩⟩ := h.blocks p esc cof m M
  obtain ⟨f,steps⟩ := B.sequence hm p hb fq esc joint
  obtain ⟨O,q,F⟩ := B.frame f steps
  exact ⟨U,O,B.s,q,small,F⟩

/-- Sparsity and a fixed cap suffice to see literal grids of arbitrary
fixed depth and margins in arbitrarily long actual recordings. -/
theorem grids (A : ℕ → Recording R k D L) (sp : Sparse A)
    (hm : 0 < m) (d l : ℕ) :
    ∃ n : ℕ → ℕ, Tendsto (fun i => (A (n i)).T) atTop atTop ∧
      ∀ᶠ i in atTop, PatternB (A (n i)).c (A (n i)).T m d l (Q R k) (A (n i)).S := by
  obtain ⟨μ,_,prob,_,pres,_,typical⟩ := stationary_graph A sp
  letI : IsProbabilityMeasure μ := prob
  obtain ⟨x,⟨h,long,fin,p,esc,recurs⟩,fair,joint⟩ :=
    (typical.and ((ae_fair pres).and (ae_returns pres))).exists
  letI : LocallyFiniteOrder h.Role := LocallyFiniteOrder.ofFiniteIcc fin
  obtain ⟨U,O,s,q,small,F⟩ := h.grid p esc recurs fair joint hm (max R (max d l))
  exact ⟨h.n,long,h.transfer_grid F (by omega) (by omega) (by omega) small⟩

theorem clear (R k d l : ℕ) (hm : 0 < m) : Clear R k m d l (Q R k) := by
  intro A sp
  obtain ⟨n,_,g⟩ := grids A sp hm d l
  obtain ⟨i,f⟩ := g.exists
  exact ⟨n i,f⟩

/-- The finite palette of allowable ordinary tilted lifts is independent
of the required separation, the grid depth and the observation. -/
theorem palette (R k : ℕ) : {U : Motion | U.P ≤ Q R k}.Finite :=
  finite_palette _

/-- B92 §1, for every observation length. The two packing numbers
are independent maxima. The second allows both patterns together. -/
theorem linear_all {d l : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      T ≤ C * ((holes S T).card + packingNumber S R k +
        patternNumber c T S m d l (Q R k)) :=
  (clear R k d l (by omega : 0 < m)).linear_all hk hm hl

/-- In particular the same alternative holds with the maximum number
of arbitrary separated chains, dropping alignment and grid requirements. -/
theorem linear_chains {d l : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      T ≤ C * ((holes S T).card + packingNumber S R k + chainNumber S m d l) :=
  (clear R k d l (by omega : 0 < m)).linear_chains hk hm hl

end
end Langton.F63.B92
