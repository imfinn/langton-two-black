import Langton.K4Site
import Langton.K4Column

/-! # Finite boundary data for a prepared role

Use every visit to a boundary column, in its actual order. Equal labels
align the incoming headings and transverse coordinates on every reentry.
Neither the lengths nor the signs of the deleted excursions are stored.
-/
namespace Langton.F63.B92.Replay
open K4 Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)
  {w : Word} {b : Bool} {c d : ℤ} {v : Point} {M W : ℕ}

theorem east_add (b : Bool) (y z : Point) : east b (y+z) = east b y + east b z := by
  cases b <;> simp [east,add_comm]

abbrev Label (M W : ℕ) := Set (Fin (M+1) × Fin (2*W+1) × Dir)

namespace Dates
variable (a : Dates x w b c) (f : Dates x w b d)

def prior (n : ℕ) := (range n).filter fun i => east b (a.site i) = c

theorem prior_unique {i j : ℕ} (u : east b (a.site i) = c) (v : east b (a.site j) = c)
    (eq : (a.prior i).card = (a.prior j).card) : i=j := by
  have lt (r t : ℕ) (hr : east b (a.site r) = c) (l : r < t) :
      (a.prior r).card < (a.prior t).card := by
    refine card_lt_card ⟨filter_subset_filter _ (range_mono l.le),?_⟩
    intro sub
    have m : r ∈ a.prior t := mem_filter.mpr ⟨mem_range.mpr l,hr⟩
    exact (Nat.lt_irrefl _) (mem_range.mp (mem_filter.mp (sub m)).1)
  exact le_antisymm (le_of_not_gt (fun e => (lt j i v e).ne eq.symm))
    (le_of_not_gt (fun e => (lt i j u e).ne eq))

def label (v : Point) (M W : ℕ) : Label M W :=
  {e | ∃ i, east b (a.site i) = c ∧ (a.prior i).card = e.1.val ∧
    normal v (a.site i) - normal v (pos x w) + W = (e.2.1.val : ℤ) ∧ a.dir i = e.2.2}

theorem prior_card
    (calls : ∀ (col : ℤ) (s : Finset ℤ),
      (∀ t ∈ s, (pos x (w*tick^t)).1 = col) → s.card ≤ M)
    (n : ℕ) : (a.prior n).card ≤ M := by
  rw [← card_image_of_injective _ a.strict.injective]
  apply calls (if b then c else -c)
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have eq := (mem_filter.mp hi).2
  cases b <;> simp [east,site] at eq ⊢ <;> omega

theorem boundary (vx : 0 < v.1) {s : Point} (cols : c + east b s = d)
    (flat : normal v s = 0) (eq : a.label v M W = f.label v M W)
    (calls : ∀ (col : ℤ) (t : Finset ℤ),
      (∀ i ∈ t, (pos x (w*tick^i)).1 = col) → t.card ≤ M)
    (width : ∀ t : ℤ, (normal v (pos x (w*tick^t)) - normal v (pos x w)).natAbs ≤ W)
    (n : ℕ) (at_a : east b (a.site n) = c) (at_f : east b (f.site n) = d)
    (past : ∀ i < n, f.site i = a.site i + s) :
    f.site n = a.site n + s ∧ f.dir n = a.dir n := by
  have counts : a.prior n = f.prior n := by
    apply filter_congr
    intro i hi
    rw [past i (mem_range.mp hi),east_add,← cols,add_left_inj]
  let y := normal v (a.site n) - normal v (pos x w) + W
  have bnd : (normal v (a.site n) - normal v (pos x w)).natAbs ≤ W := width _
  have yh : y.toNat < 2*W+1 := by unfold y; omega
  have ye : y = (y.toNat : ℤ) := by unfold y; omega
  let e : Fin (M+1) × Fin (2*W+1) × Dir :=
    (⟨_,Nat.lt_succ_of_le (a.prior_card calls n)⟩,⟨_,yh⟩,a.dir n)
  have mem : e ∈ a.label v M W := ⟨n,at_a,rfl,ye,rfl⟩
  rw [eq] at mem
  obtain ⟨i,hit,cnt,yn,dir⟩ := mem
  change (f.prior i).card = (a.prior n).card at cnt
  have same := f.prior_unique hit at_f (cnt.trans (congrArg card counts))
  subst i
  refine ⟨normal_inj v vx ?_ ?_,dir⟩
  · have e' : east b (f.site n) = east b (a.site n + s) := by rw [east_add,at_a,cols,at_f]
    cases b <;> simp [east] at e' ⊢ <;> omega
  · rw [map_add,flat,add_zero]
    change normal v (f.site n) - normal v (pos x w) + W = (y.toNat : ℤ) at yn
    rw [← ye] at yn
    unfold y at yn
    omega

end Dates
end
end Langton.F63.B92.Replay
