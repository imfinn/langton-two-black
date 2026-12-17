import Langton.F63Effective
import Langton.F63Trim
import Langton.F63NestPack

/-! # From the finite F63 bound to the B91 and B92 line tests

The residual linear estimate below is a named proposition. The equivalence
separates the finite deletions from the outstanding uniform estimate on
recordings without the patterns. With a fixed number of rows OR columns,
the estimate is proved directly, with a computable constant.
-/

namespace Langton.F63
open Finset

variable {c : State} {S : Finset V} {T R k K h D L : ℕ} {M : Finset ℕ}

theorem trimmed_packing (hk : 0 < k) (s : Sound c T S)
    (marks : ∀ t ∈ M, t < T ∧ (trimmed c T S t D L).card ≤ K) :
    ∃ P, Packing S R k P ∧ M.card ≤ effectiveC R k *
      ((holes S T).card + 1 + 2*(k+1)*P.card) *
      (2*(K + 2*L + (2*D+1)^2)+1)^((k+1)/2) :=
  effective_packing hk s fun t m =>
    ⟨(marks t m).1,trimmed_bound s (marks t m).1 (marks t m).2⟩

/-- The first threshold in F63 gives an observed path. Endpoints at the
    outer two vertices can still be missing. -/
theorem effective_observed (hk : 0 < k) (s : Sound c T S) (all : ∀ t < T, Has S t)
    (marks : ∀ t ∈ M, t < T ∧ Low c K t)
    (many : effectiveC R k * (2*K+1)^((k+1)/2) < M.card) :
    ∃ f, Path S R k f := observed (effective_clock R k) hk s all marks many

def cap (R k h D L : ℕ) := L + k*(max R D+1)*(L*(h-1))

/-- This statement with h = 2 is B91 up to equivalent linear constants.
    For larger h this tests the line alternative alone. -/
def LineEstimate (R k h D L : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (c : State) (T : ℕ) (S : Finset V), Sound c T S → (∀ I ∈ S, Full T I) →
    ∃ P Q, Packing S R k P ∧ NestPacking S h D L Q ∧
      T ≤ C * ((holes S T).card + 1 + P.card + Q.card)

def Residual (R k h D L : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (c : State) (T : ℕ) (S : Finset V) (ρ : V → ℕ),
    Sound c T S → (∀ I ∈ S, Full T I) → Ranked S R k ρ → ¬ LineNest S h D L →
    (∀ t col z, (lineAt S t col z).card ≤ cap R k h D L) →
    T ≤ C * ((holes S T).card + 1)

def factor (k h : ℕ) := 1 + 2*(k+1) + 2*h

theorem price (e p q k h : ℕ) :
    e + 2*(k+1)*p + 2*h*q + 1 ≤ factor k h * (e+1+p+q) := by
  unfold factor
  rw [add_mul,add_mul,one_mul]
  have := Nat.mul_le_mul_left (2*(k+1)) (show p ≤ e+1+p+q by omega)
  have := Nat.mul_le_mul_left (2*h) (show q ≤ e+1+p+q by omega)
  omega

theorem ranked_no_path {ρ : V → ℕ} (rk : Ranked S R k ρ) :
    ¬ ∃ f, Path S R k f := by
  rintro ⟨f,p,e⟩
  have lower (i) (hi : i ≤ k) : i ≤ ρ (f i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (rk.2 _ (p _ (by omega)) _ (p _ hi) (e i hi)))
  exact (not_lt_of_ge (lower k le_rfl)) (rk.1 _ (p k le_rfl))

/-- Exact finite reduction to a uniform bound on the residual ledger. -/
theorem reduce_lines (hk : 0 < k) (hh : 0 < h) (hl : 0 < L) :
    LineEstimate R k h D L ↔ Residual R k h D L := by
  constructor
  · rintro ⟨C,est⟩
    refine ⟨C,?_⟩
    intro c T S ρ s full rk no _
    obtain ⟨P,Q,p,q,u⟩ := est c T S s full
    have ep : P = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨A,i⟩
      obtain ⟨f,a,_⟩ := p.1 A i
      exact ranked_no_path rk ⟨f,a⟩
    have eq : Q = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨A,i⟩
      obtain ⟨sub,_,f,col,z,m,n⟩ := q.1 A i
      exact no ⟨f,col,z,fun j => ⟨sub (m j).1,(m j).2⟩,n⟩
    simpa [ep,eq] using u
  · rintro ⟨C,est⟩
    refine ⟨C * factor k h,?_⟩
    intro c T S s full
    obtain ⟨P,Q,U,ρ,p,q,sub,rk,no,cost,lines⟩ := pack_lines s full R k h D L hk hh hl
    refine ⟨P,Q,p,q,?_⟩
    rw [mul_assoc]
    apply (est c T U ρ (fun I i => s I (sub i)) (fun I i => full I (sub i)) rk no lines).trans
    exact Nat.mul_le_mul_left _ ((Nat.add_le_add_right cost 1).trans (price _ _ _ _ _))

theorem axis_total (S : Finset V) (t : ℕ) (col : Bool) (Z : Finset ℤ) (B : ℕ)
    (inside : ∀ I ∈ active S t, axis col I.site ∈ Z)
    (limit : ∀ z, (lineAt S t col z).card ≤ B) :
    (active S t).card ≤ Z.card * B := by
  have sub : active S t ⊆ Z.biUnion (lineAt S t col) := by
    intro I i
    exact mem_biUnion.mpr ⟨_,inside I i,mem_filter.mpr ⟨i,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum fun z (_ : z ∈ Z) => limit z).trans_eq (by simp)))

def lineC (R k h D L W : ℕ) :=
  effectiveC R k * (2*(W * cap R k h D L)+1)^layers k * factor k h

/-- Finite quantitative line alternative. At each marked cut either
    projection can be chosen afresh. Only live sites need to be covered. -/
theorem few_lines (hk : 0 < k) (hh : 0 < h) (hl : 0 < L)
    (s : Sound c T S) (full : ∀ I ∈ S, Full T I) (W : ℕ)
    (marks : ∀ t ∈ M, t < T ∧ ∃ (col : Bool) (Z : Finset ℤ), Z.card ≤ W ∧
      ∀ I ∈ active S t, axis col I.site ∈ Z) :
    ∃ P Q, Packing S R k P ∧ NestPacking S h D L Q ∧
      M.card ≤ lineC R k h D L W * ((holes S T).card + 1 + P.card + Q.card) := by
  obtain ⟨P,Q,U,ρ,p,q,sub,rk,_,cost,lines⟩ := pack_lines s full R k h D L hk hh hl
  refine ⟨P,Q,p,q,?_⟩
  have low (t) (m : t ∈ M) : t < T ∧ (active U t).card ≤ W * cap R k h D L := by
    obtain ⟨lt,col,Z,le,inside⟩ := marks t m
    refine ⟨lt,(axis_total U t col Z _ ?_ (lines t col)).trans (Nat.mul_le_mul_right _ le)⟩
    exact fun I i => inside I (mem_filter.mpr ⟨sub (mem_filter.mp i).1,(mem_filter.mp i).2⟩)
  have count := ranked_count (effective_clock R k) (fun I i => s I (sub i)) rk M low
  rw [mul_right_comm] at count
  unfold lineC
  rw [mul_assoc _ (factor k h)]
  exact count.trans (Nat.mul_le_mul_left _ ((Nat.add_le_add_right cost 1).trans (price _ _ _ _ _)))

theorem bounded_axis (hk : 0 < k) (hh : 0 < h) (hl : 0 < L)
    (s : Sound c T S) (full : ∀ I ∈ S, Full T I)
    (col : Bool) (Z : Finset ℤ) (inside : ∀ i < T, axis col (run c i).pos ∈ Z) :
    ∃ P Q, Packing S R k P ∧ NestPacking S h D L Q ∧
      T ≤ lineC R k h D L Z.card * ((holes S T).card + 1 + P.card + Q.card) := by
  have marks (t) (m : t ∈ range T) : t < T ∧ ∃ (col : Bool) (A : Finset ℤ),
      A.card ≤ Z.card ∧ ∀ I ∈ active S t, axis col I.site ∈ A := by
    refine ⟨mem_range.mp m,col,Z,le_rfl,?_⟩
    intro I i
    have j := (mem_filter.mp i).1
    obtain ⟨w,r,_,_,l,u,pos,_⟩ := genuine (s I j) (full I j)
    rw [← pos]
    exact inside w (l.trans u)
  simpa using few_lines (R:=R) (D:=D) hk hh hl s full Z.card marks

end Langton.F63
