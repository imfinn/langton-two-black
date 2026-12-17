import Langton.F63Effective

/-! # F63 §1. Successive completed paths

Sort the marked cuts and split the first n blocks into equal numbers of
marks, allowing arbitrary gaps between them. A block's time window runs
from its first marked date through its last marked date, both inclusive.
-/

namespace Langton.F63
open Finset

/-- Each of n successive disjoint windows contains a completed k-edge path.
The path endpoints are local dates in that window, so every paid call in
one witness is strictly earlier than every paid call in the next one. -/
theorem successive_windows (c : State) (a T K R k n : ℕ) (M : Finset ℕ)
    (marks : ∀ t ∈ M, t < T ∧ Low c K (a+t))
    (many : n * (effectiveC R (k+2) * (2*K+1)^((k+1)/2+1) + 1) ≤ M.card) :
    ∃ lo hi : Fin n → ℕ,
      (∀ i, lo i ∈ M ∧ hi i ∈ M ∧ lo i ≤ hi i ∧ hi i < T ∧
        ∃ f, CompletedPath (run c (a+lo i)) (hi i+1-lo i) R k f) ∧
      (∀ i j, i < j → hi i < lo j) := by
  let B := effectiveC R (k+2) * (2*K+1)^((k+1)/2+1) + 1
  have pos : 0 < B := Nat.succ_pos _
  change n*B ≤ M.card at many
  let e := M.orderEmbOfFin rfl
  have bound (i : Fin n) (j : Fin B) : i.val*B+j.val < M.card := by
    have h := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
    rw [Nat.succ_mul] at h
    omega
  let date (i : Fin n) (j : Fin B) := e ⟨i.val*B+j.val,bound i j⟩
  have mem (i : Fin n) (j : Fin B) : date i j ∈ M := M.orderEmbOfFin_mem rfl _
  have inc (i : Fin n) : StrictMono (date i) := by
    intro u v uv
    exact e.strictMono (show i.val*B+u.val < i.val*B+v.val from Nat.add_lt_add_left uv _)
  let first : Fin B := ⟨0,pos⟩
  let last : Fin B := ⟨B-1,by omega⟩
  let lo (i : Fin n) := date i first
  let hi (i : Fin n) := date i last
  have low (i : Fin n) (j : Fin B) : lo i ≤ date i j :=
    (inc i).monotone (show first ≤ j from Nat.zero_le _)
  have high (i : Fin n) (j : Fin B) : date i j ≤ hi i :=
    (inc i).monotone (show j.val ≤ B-1 by omega)
  refine ⟨lo,hi,?_,?_⟩
  · intro i
    refine ⟨mem i first,mem i last,low i last,(marks _ (mem i last)).1,?_⟩
    let relative (j : Fin B) := date i j - lo i
    have inj : Function.Injective relative := by
      intro u v eq
      apply (inc i).injective
      unfold relative at eq
      have := low i u
      have := low i v
      omega
    have count : (univ.image relative).card = B := by
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    apply effective_observable c _ _ K _ _ (univ.image relative)
    · intro t ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      have := low i j
      have := high i j
      unfold relative
      exact ⟨by omega,by rw [Nat.add_assoc,Nat.add_sub_of_le (low i j)]; exact (marks _ (mem i j)).2⟩
    · rw [count]
      exact Nat.lt_succ_self _
  · intro i j ij
    have sep := Nat.mul_le_mul_right B (show i.val+1 ≤ j.val from ij)
    rw [Nat.succ_mul] at sep
    apply e.strictMono
    change i.val*B + (B-1) < j.val*B + 0
    omega

end Langton.F63
