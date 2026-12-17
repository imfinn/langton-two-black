import Langton.B91All

/-!
# B91 §1. Maximum packings and mixed maximal packings

The two maxima are taken independently, so a path and a nest counted
in different maxima may share versions. In the mixed variant all chosen
objects are disjoint, and any maximal choice suffices.
-/

namespace Langton.F63
open Finset

noncomputable def nestPackings (S : Finset V) (h D L : ℕ) : Finset (Finset (Finset V)) := by
  classical
  exact S.powerset.powerset.filter (NestPacking S h D L)

noncomputable def nestPackingNumber (S : Finset V) (h D L : ℕ) :=
  (nestPackings S h D L).sup Finset.card

variable {S : Finset V} {h R k D L : ℕ}

theorem mem_nestPackings {Q : Finset (Finset V)} :
    Q ∈ nestPackings S h D L ↔ NestPacking S h D L Q := by
  classical
  rw [nestPackings,mem_filter,mem_powerset]
  exact ⟨fun p => p.2,fun p => ⟨fun U u => mem_powerset.mpr (p.1 U u).1,p⟩⟩

theorem nest_maximum_exists (S : Finset V) (h D L : ℕ) :
    ∃ Q, NestPacking S h D L Q ∧ Q.card = nestPackingNumber S h D L := by
  have ne : (nestPackings S h D L).Nonempty :=
    ⟨∅,mem_nestPackings.mpr (by simp [NestPacking])⟩
  obtain ⟨Q,q,top⟩ := exists_max_image _ Finset.card ne
  exact ⟨Q,mem_nestPackings.mp q,le_antisymm (le_sup (f:=Finset.card) q)
    (Finset.sup_le top)⟩

namespace B91

/-- B91 in terms of the two separate maximum packing numbers. -/
theorem maxima (hk : 0 < k) (hl : 0 < L) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      T ≤ C * ((holes S T).card + packingNumber S R k + nestPackingNumber S 2 D L) := by
  obtain ⟨C,hc,le⟩ := linear_all (R:=R) (D:=D) hk hl
  refine ⟨C,hc,?_⟩
  intro c T S g
  obtain ⟨P,Q,p,q,bd⟩ := le c T S g
  have u : P.card ≤ packingNumber S R k := le_sup (f:=Finset.card) (mem_packings.mpr p)
  have v : Q.card ≤ nestPackingNumber S 2 D L :=
    le_sup (f:=Finset.card) (mem_nestPackings.mpr q)
  exact bd.trans (Nat.mul_le_mul_left _ (by omega))

/-- The packed two-element supports are exactly the aligned nested
pairs with all three temporal margins. -/
theorem pair_set_iff {U : Finset V} :
    NestSet S 2 D L U ↔
      ∃ I ∈ S, ∃ J ∈ S, NestPair D L I J ∧ U = {I,J} := by
  have distinct (I J : V) (p : NestPair D L I J) : I ≠ J := by
    rintro rfl
    have := p.2.1
    simp [sep] at this
  constructor
  · rintro ⟨sub,card,nest⟩
    obtain ⟨I,u,J,v,p⟩ := line_pair.mp nest
    refine ⟨I,sub u,J,sub v,p,?_⟩
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr v⟩)
    simp [card,distinct I J p]
  · rintro ⟨I,u,J,v,p,rfl⟩
    exact ⟨insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr v⟩,by simp [distinct I J p],
      line_pair.mpr ⟨I,by simp,J,by simp,p⟩⟩

def Object (S : Finset V) (R k D L : ℕ) (U : Finset V) : Prop :=
  PathSet S R k U ∨ NestSet S 2 D L U

def MixedPacking (S : Finset V) (R k D L : ℕ) (M : Finset (Finset V)) : Prop :=
  (∀ U ∈ M, Object S R k D L U) ∧
  ∀ U ∈ M, ∀ W ∈ M, U ≠ W → Disjoint U W

/-- No further path or pair can be added disjointly. -/
def MaximalMixed (S : Finset V) (R k D L : ℕ) (M : Finset (Finset V)) : Prop :=
  MixedPacking S R k D L M ∧
    ∀ U, Object S R k D L U → ∃ I ∈ U, I ∈ M.biUnion id

private theorem object_inside {U : Finset V} (o : Object S R k D L U) : U ⊆ S := by
  rcases o with ⟨f,hf,rfl⟩|h
  · intro I hi
    obtain ⟨i,ri,rfl⟩ := mem_image.mp hi
    exact hf.1 i (Nat.le_of_lt_succ (mem_range.mp ri))
  · exact h.1

private theorem object_size {U : Finset V} (o : Object S R k D L U) :
    0 < U.card ∧ U.card ≤ k+1 ∨ U.card = 2 := by
  rcases o with p|q
  · exact Or.inl (by rw [path_size p];omega)
  · exact Or.inr q.2.1

variable {M : Finset (Finset V)}

/-- Meeting every eligible object is equivalent to maximality under
inclusion, since each eligible object has at least one version. -/
theorem maximal_iff :
    MaximalMixed S R k D L M ↔ MixedPacking S R k D L M ∧
      ∀ N, MixedPacking S R k D L N → M ⊆ N → N = M := by
  constructor
  · rintro ⟨p,hit⟩
    refine ⟨p,?_⟩
    intro N n sub
    apply Subset.antisymm _ sub
    intro U u
    obtain ⟨I,i,s⟩ := hit U (n.1 U u)
    obtain ⟨W,w,j⟩ := mem_biUnion.mp s
    have eq : U = W := by
      by_contra ne
      exact disjoint_left.mp (n.2 _ u _ (sub w) ne) i j
    exact eq.symm ▸ w
  rintro ⟨p,top⟩
  refine ⟨p,?_⟩
  intro U o
  by_contra! away
  have dis (W : Finset V) (i : W ∈ M) : Disjoint U W :=
    disjoint_left.mpr fun I u w => away I u (mem_biUnion.mpr ⟨W,i,w⟩)
  have fresh : U ∉ M := by
    intro g
    have := object_size o
    obtain ⟨I,i⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    exact disjoint_left.mp (dis U g) i i
  have larger : MixedPacking S R k D L (insert U M) := by
    refine ⟨?_,?_⟩
    · intro V v
      rcases mem_insert.mp v with rfl|i
      · exact o
      · exact p.1 V i
    · intro V v W w ne
      rcases mem_insert.mp v with rfl|i <;> rcases mem_insert.mp w with rfl|j
      · exact (ne rfl).elim
      · exact dis W j
      · exact (dis V i).symm
      · exact p.2 V i W j ne
  have eq := top _ larger (subset_insert _ _)
  exact fresh (eq ▸ mem_insert_self U M : U ∈ M)

/-- Mixed maximal packings exist even if no objects are present. -/
theorem mixed_exists (S : Finset V) (R k D L : ℕ) :
    ∃ M, MaximalMixed S R k D L M := by
  classical
  let A := S.powerset.powerset.filter (MixedPacking S R k D L)
  have mem (M : Finset (Finset V)) : M ∈ A ↔ MixedPacking S R k D L M := by
    unfold A
    rw [mem_filter,mem_powerset]
    exact ⟨fun p => p.2,
      fun p => ⟨fun U u => mem_powerset.mpr (object_inside (p.1 U u)),p⟩⟩
  have ne : A.Nonempty := ⟨∅,(mem _).mpr (by simp [MixedPacking])⟩
  obtain ⟨M,h,top⟩ := exists_max_image A Finset.card ne
  have p := (mem M).mp h
  refine ⟨M,maximal_iff.mpr ⟨p,?_⟩⟩
  intro N n sub
  exact (eq_of_subset_of_card_le sub (top N ((mem N).mpr n))).symm

/-- Each competing object chooses one version of the mixed packing.
Distinct objects of a disjoint packing must choose distinct versions. -/
private theorem charge (m : MaximalMixed S R k D L M)
    {P : Finset (Finset V)} (p : MixedPacking S R k D L P) :
    P.card ≤ (M.biUnion id).card := by
  classical
  have hit (U : P) : ∃ I ∈ U.val, I ∈ M.biUnion id := m.2 _ (p.1 _ U.property)
  choose f inside used using hit
  let g : P → ↥(M.biUnion id) := fun U => ⟨f U,used U⟩
  have inj : Function.Injective g := by
    intro U W eq
    have same : f U = f W := congrArg Subtype.val eq
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (p.2 _ U.property _ W.property ne) (inside U)
      (same.symm ▸ inside W)
  simpa using Fintype.card_le_of_injective g inj

theorem mixed_charge (hk : 0 < k) (m : MaximalMixed S R k D L M) :
    packingNumber S R k + nestPackingNumber S 2 D L ≤ 2 * (k+1) * M.card := by
  have size : (M.biUnion id).card ≤ (k+1) * M.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ M, (k+1) := by
        apply sum_le_sum
        intro U u
        have := object_size (m.1.1 U u)
        change U.card ≤ _
        omega
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨P,p,e⟩ := maximum_exists S R k
  obtain ⟨Q,q,d⟩ := nest_maximum_exists S 2 D L
  have a := charge m (P:=P) ⟨fun U u => Or.inl (p.1 U u),p.2⟩
  have b := charge m (P:=Q) ⟨fun U u => Or.inr (q.1 U u),q.2⟩
  rw [Nat.mul_assoc]
  omega

/-- A single mixed maximal packing pays for a positive fraction of
the observation together with the omitted calls. -/
theorem mixed (hk : 0 < k) (hl : 0 < L) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) → ∀ M, MaximalMixed S R k D L M →
      T ≤ C * ((holes S T).card + M.card) := by
  obtain ⟨C,hc,le⟩ := maxima (R:=R) (D:=D) hk hl
  refine ⟨C*(2*(k+1)),by positivity,?_⟩
  intro c T S g M m
  rw [Nat.mul_assoc]
  apply (le c T S g).trans
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add]
  have u := mixed_charge hk m
  have v : (holes S T).card ≤ 2*(k+1)*(holes S T).card :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end B91
end Langton.F63
