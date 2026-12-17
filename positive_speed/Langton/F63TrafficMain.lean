import Langton.F63Traffic
import Langton.F63TrafficTrace

/-! # C72. Rectangle calls, omitted endpoints and the floor inequality -/

namespace Langton.F63.Traffic
open Finset

variable {G n R T W q : ℕ}

/-- Calls in windows of length m with starting dates in E. -/
def windows (E : Finset ℕ) (m : ℕ) : Finset ℕ :=
  E.biUnion (fun e => Ico e (e+m))

/-- Calls in the supplied whole traversals of full tiles. -/
def whole (d : Lists G n) : Finset ℕ :=
  (range G).biUnion (fun a => windows ((range (d.g a)).image (d.start a)) (2*n))

/-- The W by 2 rectangle whose lower left corner is (x,y). -/
def InRect (x y : ℤ) (W : ℕ) (p : Point) : Prop :=
  x ≤ p.1 ∧ p.1 < x + W ∧ (p.2 = y ∨ p.2 = y+1)

noncomputable def visits (c : State) (T : ℕ) (x y : ℤ) (W : ℕ) : Finset ℕ := by
  classical
  exact (range T).filter (fun t => InRect x y W (run c t).pos)

/-- Arithmetic of the first-active-floor application. The counts P=4IW+V
and q≤3I+V are the additional input from the floor argument. The first
conclusion writes (2) without truncated subtraction on its right side. -/
theorem floor_pressure {I v k m n : ℕ} (hn : 2 ≤ n)
    (vis : q ≤ 3*I + v)
    (bound : 4*I*W+v ≤ 2*(k+1)*W + 4*(k+1)*m + cost k n*q) :
    4*I*W ≤ (cost k n-1)*v + 4*(k+1)*m + 2*(k+1)*W + 3*cost k n*I ∧
    (k+1 ≤ I → 3*cost k n ≤ W → I*W ≤ (cost k n-1)*v + 4*(k+1)*m) := by
  have charge := Nat.mul_le_mul_left (cost k n) vis
  have one : 1 ≤ cost k n := by
    unfold cost
    have : 7 ≤ (20*k+32)*n := by nlinarith
    omega
  have basic : 4*I*W ≤ (cost k n-1)*v + 4*(k+1)*m + 2*(k+1)*W + 3*cost k n*I := by
    rw [Nat.sub_mul,one_mul]
    have : v ≤ cost k n*v := by simpa using Nat.mul_le_mul_right v one
    zify [this] at *
    linarith only [charge,bound]
  refine ⟨basic,?_⟩
  intro hi hw
  nlinarith only [basic,Nat.mul_le_mul_right W hi,Nat.mul_le_mul_right I hw]

/-- An omitted call costs at most one packed path. A retained ledger A
must contain every original vertex with both endpoints retained. -/
theorem discard_calls {c : State} {S A : Finset V} {k : ℕ} {M : Finset (Finset V)}
    {O : Finset ℕ} (sound : Sound c T S) (pack : Packing S R k M) (lag : Lag R k S M)
    (lost : ∀ I ∈ S, I ∉ A → ∃ t ∈ O, t < T ∧ EndAt I t) :
    ∃ N ⊆ M, Packing A R k N ∧ Lag R k A N ∧ M.card ≤ N.card + O.card := by
  let D := M.filter (fun U => ¬ U ⊆ A)
  let N := M \ D
  have charge (U : Finset V) : ∃ t : ℕ, U ∈ D →
      t ∈ O ∧ t < T ∧ ∃ I ∈ U, I ∈ S ∧ EndAt I t := by
    by_cases hu : U ∈ D
    · obtain ⟨m,bad⟩ := mem_filter.mp hu
      obtain ⟨I,i,n⟩ := not_subset.mp bad
      obtain ⟨f,p,eq⟩ := pack.1 U m
      have s : I ∈ S := by
        rw [eq] at i
        obtain ⟨j,hj,rfl⟩ := mem_image.mp i
        exact p.1 j (Nat.le_of_lt_succ (mem_range.mp hj))
      obtain ⟨t,ht,lt,e⟩ := lost I s n
      exact ⟨t,fun _ => ⟨ht,lt,I,i,s,e⟩⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  choose f hf using charge
  have count : D.card ≤ O.card := by
    apply card_le_card_of_injOn f (fun U u => (hf U u).1)
    intro U u W w eq
    obtain ⟨_,lt,I,i,hi,ei⟩ := hf U u
    obtain ⟨_,_,J,j,hj,ej⟩ := hf W w
    rw [← eq] at ej
    have same := end_unique (sound I hi) (sound J hj) lt ei ej
    apply Classical.byContradiction
    intro ne
    exact disjoint_left.mp (pack.2 U (mem_filter.mp u).1 W (mem_filter.mp w).1 ne) i
      (same.symm ▸ j)
  have sub : N ⊆ M := sdiff_subset
  have good : Lag R k A N := by
    intro U u
    obtain ⟨f,p,eq,delay⟩ := lag U (sub u)
    have keep : U ⊆ A := by
      by_contra bad
      exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨sub u,bad⟩)
    refine ⟨f,⟨?_,p.2⟩,eq,delay⟩
    intro i hi
    apply keep
    rw [eq]
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  refine ⟨N,sub,⟨?_,fun U u W w => pack.2 U (sub u) W (sub w)⟩,good,?_⟩
  · intro U u
    obtain ⟨f,p,e,_⟩ := good U u
    exact ⟨f,p,e⟩
  · have eq := card_sdiff_add_card_inter M D
    have le := (card_le_card (inter_subset_right (s₁:=M) (s₂:=D))).trans count
    unfold N
    omega

end Langton.F63.Traffic
