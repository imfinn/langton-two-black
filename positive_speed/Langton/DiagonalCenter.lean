import Langton.DiagonalFold

/-!
# A single central line suffices

The original conjecture allows a different choice of projection for each
run. Up to a constant, it is equivalent to a bound just on the line x=y,
and also to a bound on every diagonal in both directions.
-/
namespace Langton.DiagonalVisits
open Finset Diagonal Reversal Fold

def Center (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    visits N (-1) s (t-1) 0 ≤ C*N^2

def Both (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    ∀ b, Sign 1 b → ∀ j, visits N b s (t-1) j ≤ C*N^2

variable {N M C n t : ℕ} {s r : State} {a b j l : ℤ}

theorem mono (N : ℕ) (b : ℤ) (s : State) {i k : ℕ} (h : i ≤ k) (j : ℤ) :
    visits N b s i j ≤ visits N b s k j :=
  sum_le_sum_of_subset (range_mono h)

private theorem embed {k : ℕ} (f : ℕ → ℕ) (within : ∀ i < n, f i < k)
    (unique : Set.InjOn f (↑(range n) : Set ℕ))
    (agree : ∀ i < n, z N b (run s i).pos = j → z M a (run r (f i)).pos = l) :
    visits N b s n j ≤ visits M a r k l := by
  unfold visits
  have into : (range n).image f ⊆ range k := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (within _ (mem_range.mp hi))
  refine le_trans ?_ (sum_le_sum_of_subset into)
  rw [sum_image unique]
  apply sum_le_sum
  intro i hi
  split
  · rename_i hit
    rw [if_pos (agree i (mem_range.mp hi) hit)]
  · exact Nat.zero_le _

theorem peak_of_center (h : Center C) : Peak (4*C) := by
  intro N s t hs ht
  refine ⟨-1,by simp [Sign],fun j => ?_⟩
  by_cases small : |j| ≤ (N:ℤ)-1
  · let w : Point := (max 0 (-j),max 0 j)
    have sub (p : Point) (hp : InBoard N N p) : InBoard (2*N) (2*N) (p+w) := by
      rw [abs_le] at small
      simp only [InBoard,w,Prod.fst_add,Prod.snd_add] at *
      omega
    obtain ⟨r,T,hr,hT,ge,path⟩ := relocate hs ht w sub
    calc
      _ ≤ visits (2*N) (-1) r (T-1) 0 := by
        apply embed id (by intro i hi; simp only [id]; omega) (fun _ _ _ _ h => h)
        intro i hi eq
        rw [id,path i (by omega)]
        simp [z,k,w] at eq ⊢
        omega
      _ ≤ C*(2*N)^2 := h _ _ _ hr hT
      _ = _ := by ring
  · have zero : visits N (-1) s (t-1) j = 0 := by
      apply sum_eq_zero
      intro i hi
      refine if_neg (fun eq => small ?_)
      rw [← eq]
      exact level_bound (by simp [Sign]) (Fold.prior ht i (by have := mem_range.mp hi; omega))
    rw [zero]
    exact Nat.zero_le _

private theorem forward_level (N : ℕ) (d : Dir) (b j : ℤ) :
    ∃ l, ∀ p : Point, z N b p = j → z (2*N) b (p + off N d) = l := by
  refine ⟨z (2*N) b ((j-(if b = 1 then 1-(N:ℤ) else 0),0) + off N d),?_⟩
  intro p eq
  simp only [z,k,one_mul,mul_zero,Prod.fst_add,Prod.snd_add,mul_add] at eq ⊢
  linarith

private theorem mirror_level (N : ℕ) (d : Dir) {a b : ℤ} (ha : Sign 1 a) (hb : Sign 1 b)
    (ne : a ≠ b) (j : ℤ) :
    ∃ l, ∀ p : Point, z N b p = j → z (2*N) a (reflect N d p + off N d) = l := by
  refine ⟨z (2*N) a (reflect N d (j-(if b = 1 then 1-(N:ℤ) else 0),0) + off N d),?_⟩
  intro p eq
  rcases ha.2 with rfl|rfl <;> rcases hb.2 with rfl|rfl <;> try contradiction
  all_goals cases d <;> simp [z,k,reflect,off] at eq ⊢ <;> omega

/-- Every original diagonal appears on a diagonal in either projection of
the new run, at the cost of at most the one turn excluded at first exit. -/
theorem both_of_peak (h : Peak C) : Both (4*C+1) := by
  intro N s t hs ht b hb j
  obtain ⟨r,T,hr,hT,big,path⟩ := doubled hs ht
  obtain ⟨a,ha,bound⟩ := h _ _ _ hr hT
  have pos : 0 < N := by have hi := hs.1; unfold InBoard at hi; omega
  have cap (l : ℤ) : visits (2*N) a r (2*t) l ≤ (4*C+1)*N^2 := by
    have add : visits (2*N) a r (T-1+1) l ≤ visits (2*N) a r (T-1) l + 1 := by
      rw [visits, sum_range_succ, visits]
      split <;> omega
    have sq : 1 ≤ N^2 := Nat.one_le_pow _ _ pos
    calc
      _ ≤ visits (2*N) a r (T-1+1) l := mono _ _ _ (by omega) _
      _ ≤ visits (2*N) a r (T-1) l + 1 := add
      _ ≤ C*(2*N)^2+N^2 := Nat.add_le_add (bound l) sq
      _ = _ := by ring
  by_cases e : a = b
  · subst a
    obtain ⟨l,hl⟩ := forward_level N (run s t).dir b j
    refine le_trans ?_ (cap l)
    apply embed id (by intro i hi; simp only [id]; omega) (fun _ _ _ _ h => h)
    intro i hi eq
    rw [id,(path i (by omega)).1]
    exact hl _ eq
  · obtain ⟨l,hl⟩ := mirror_level N (run s t).dir ha hb e j
    refine le_trans ?_ (cap l)
    apply embed (fun i => t+(t-1-i)) (by intro i hi; dsimp; omega)
    · intro i hi u hu eq
      change i ∈ range (t-1) at hi
      change u ∈ range (t-1) at hu
      rw [mem_range] at hi hu
      dsimp at eq
      omega
    · intro i hi eq
      rw [(path (t-1-i) (by omega)).2,show t-1-(t-1-i) = i by omega]
      exact hl _ eq

theorem center_of_both (h : Both C) : Center C :=
  fun N s t hs ht => h N s t hs ht (-1) (by simp [Sign]) 0

theorem peak_iff_center : (∃ C, Peak C) ↔ ∃ C, Center C :=
  ⟨fun ⟨_,h⟩ => ⟨_,center_of_both (both_of_peak h)⟩,
   fun ⟨_,h⟩ => ⟨_,peak_of_center h⟩⟩

theorem peak_iff_both : (∃ C, Peak C) ↔ ∃ C, Both C :=
  ⟨fun ⟨_,h⟩ => ⟨_,both_of_peak h⟩,
   fun ⟨_,h⟩ => ⟨_,peak_of_center (center_of_both h)⟩⟩

theorem cubic_of_center (h : Center C) (N : ℕ) :
    unrestrictedSquareExit N ≤ 1 + 8*C*N^3 := by
  convert cubic_of_peak (peak_of_center h) N using 1
  ring


theorem main_diagonal (N : ℕ) (s : State) (n : ℕ) :
    visits N (-1) s n 0 =
      ∑ i ∈ range n, if (run s i).pos.1 = (run s i).pos.2 then 1 else 0 := by
  simp [visits,z,k,← sub_eq_add_neg,sub_eq_zero]

/-- Even if the only line counted is x=y, a quadratic bound would be sharp. -/
theorem center_lower (N : ℕ) (hn : 152 ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧
      (N-1)^2 ≤ 64 * visits N (-1) s (t-1) 0 := by
  let m := N/2
  obtain ⟨s,t,hs,ht,h⟩ := quadratic_needed m (by unfold m; omega)
  obtain ⟨j,hj⟩ := h (-1) (by simp [Sign])
  have small : |j| ≤ (m:ℤ)-1 := by
    by_contra neg
    have zero : visits m (-1) s (t-1) j = 0 := by
      apply sum_eq_zero
      intro i hi
      refine if_neg (fun eq => neg ?_)
      rw [← eq]
      exact level_bound (by simp [Sign]) (Fold.prior ht i (by have := mem_range.mp hi; omega))
    have pos : 0 < m := by unfold m; omega
    rw [zero] at hj
    nlinarith
  let w : Point := (max 0 (-j),max 0 j)
  have sub (p : Point) (hp : InBoard m m p) : InBoard N N (p+w) := by
    have : 2*m ≤ N := by unfold m; omega
    rw [abs_le] at small
    simp only [InBoard,w,Prod.fst_add,Prod.snd_add] at *
    omega
  obtain ⟨r,T,hr,hT,ge,path⟩ := relocate hs ht w sub
  have le : visits m (-1) s (t-1) j ≤ visits N (-1) r (T-1) 0 := by
    apply embed id (by intro i hi; simp only [id]; omega) (fun _ _ _ _ h => h)
    intro i hi eq
    rw [id,path i (by omega)]
    simp [z,k,w] at eq ⊢
    omega
  refine ⟨r,T,hr,hT,?_⟩
  have bnd := Nat.pow_le_pow_left (by unfold m; omega : N-1 ≤ 2*m) 2
  nlinarith

end Langton.DiagonalVisits
