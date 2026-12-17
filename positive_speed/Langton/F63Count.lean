import Langton.F63Peel
import Langton.F63Pack

/-! ## F63. A finite observation bound

The bound uses a qualitative maximum of actual finite returns on each
compact roster. Its cardinality assertion needs no evaluation of that
maximum. A selected ledger may include either kind of censored version.
No extension of the observation is postulated.
-/

namespace Langton.F63
open Finset

variable {c : State} {S : Finset V} {M : Finset ℕ} {T R k K : ℕ} {H : ℕ → ℕ}

/-- A packing is exhibited. Taking a larger packing number only increases the RHS. -/
theorem packing_count (clk : RankedClock H R k) (hk : 0 < k) (h : Sound c T S)
    (marks : ∀ t ∈ M, t < T ∧ (active S t).card ≤ K) :
    ∃ P, Packing S R k P ∧ M.card ≤
      constant H R k * ((holes S T).card + 1 + 2*(k+1)*P.card) * (2*K+1)^layers k := by
  obtain ⟨P,A,ρ,pack,sub,rk,cost⟩ := pack_rank S R k T hk
  refine ⟨P,pack,?_⟩
  have good : Sound c T A := fun I i => h _ (sub i)
  have lo (t) (ht : t ∈ M) : t < T ∧ (active A t).card ≤ K := by
    refine ⟨(marks t ht).1,le_trans (card_le_card ?_) (marks t ht).2⟩
    exact fun I i => mem_filter.mpr ⟨sub (mem_filter.mp i).1,(mem_filter.mp i).2⟩
  exact (ranked_count clk good rk M lo).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

theorem finite_packing (R k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (c : State) (T K : ℕ) (S : Finset V) (M : Finset ℕ),
      Sound c T S → (∀ t ∈ M, t < T ∧ (active S t).card ≤ K) →
      ∃ P, Packing S R k P ∧
        M.card ≤ C * ((holes S T).card + 1 + 2*(k+1)*P.card) * (2*K+1)^layers k := by
  obtain ⟨H,clk⟩ := clock_exists
  exact ⟨constant H R k,fun _ _ _ _ _ h m => packing_count (clk.ranked R k) hk h m⟩

theorem observed (clk : RankedClock H R k) (hk : 0 < k) (h : Sound c T S)
    (all : ∀ t < T, Has S t) (marks : ∀ t ∈ M, t < T ∧ Low c K t)
    (many : constant H R k * (2*K+1)^layers k < M.card) :
    ∃ f, Path S R k f := by
  by_contra no
  obtain ⟨ρ,rk⟩ := ranked_of_no_path hk no
  have e := ranked_count (K:=K) clk h rk M
    (fun t m => ⟨(marks t m).1,depth_le h (marks t m).2⟩)
  rw [holes_empty all,card_empty,zero_add,mul_one] at e
  exact (not_lt_of_ge e) many

theorem observed_to_completed (clk : RankedClock H R (k+2))
    (marks : ∀ t ∈ M, t < T ∧ Low c K t)
    (many : constant H R (k+2) * (2*K+1)^(layers k + 1) < M.card) :
    ∃ f, CompletedPath c T R k f := by
  obtain ⟨S,h,all⟩ := ledger c T
  rw [show layers k + 1 = layers (k+2) by unfold layers; omega] at many
  obtain ⟨f,p⟩ := observed clk (by omega) h all marks many
  exact ⟨_,censor h p⟩

/-- Low-stock dates force a path with every write and next read observed.
    The clock and the ledger do not appear among the assumptions. -/
theorem finite_observable (R k : ℕ) :
    ∃ C : ℕ, ∀ (c : State) (T K : ℕ) (M : Finset ℕ),
       (∀ t ∈ M, t < T ∧ Low c K t) →
       C * (2*K+1)^(layers k + 1) < M.card →
       ∃ f, CompletedPath c T R k f := by
  obtain ⟨H,clk⟩ := clock_exists
  exact ⟨constant H R (k+2),fun _ _ _ _ => observed_to_completed (clk.ranked R (k+2))⟩

/-- Explicit arbitrary offset and stock counted on the physical board. -/
theorem finite_observable_window (R k : ℕ) :
    ∃ C : ℕ, ∀ (c : State) (a T K : ℕ) (M : Finset ℕ),
      (∀ t ∈ M, t < T ∧ Low c K (a+t)) →
      C * (2*K+1)^((k+1)/2+1) < M.card →
      ∃ f, CompletedPath (run c a) T R k f := by
  obtain ⟨C,h⟩ := finite_observable R k
  refine ⟨C,fun c a T K M marks => h (run c a) T K M ?_⟩
  simpa only [Low,run_add c a] using marks

end Langton.F63
