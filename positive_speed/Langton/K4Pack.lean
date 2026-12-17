import Langton.B92Core
import Langton.B91All
import Langton.F63Observable

/-!
# Four ranks, finite consequences

The only stationary input here is absence of sparse capped recordings
with four ranks. This gives the fixed-cap alternative as well as a
bound for every depth of aligned nests with no initial cap. Both count
maximum vertex-disjoint packings and hold from length zero onwards.
-/

namespace Langton.F63.B92.Four
open Finset
noncomputable section
open Classical

abbrev NoSparse : Prop :=
  ∀ (R D L : ℕ) (A : ℕ → Recording R 4 D L), ¬ Sparse A

/-- Packings of pattern A alone, with the original margin and separation. -/
def nestPackings (S : Finset V) (m d l : ℕ) : Finset (Finset (Finset V)) :=
  S.powerset.powerset.filter (NestPacking S m d l)

def nestNumber (S : Finset V) (m d l : ℕ) := (nestPackings S m d l).sup Finset.card

theorem mem_nestPackings {S : Finset V} {m d l : ℕ} {P : Finset (Finset V)} :
    P ∈ nestPackings S m d l ↔ NestPacking S m d l P := by
  rw [nestPackings,mem_filter,mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨fun U u => mem_powerset.mpr (h.1 U u).1,h⟩⟩

theorem nest_maximum (S : Finset V) (m d l : ℕ) :
    ∃ P, NestPacking S m d l P ∧ P.card = nestNumber S m d l := by
  have ne : (nestPackings S m d l).Nonempty :=
    ⟨∅,mem_nestPackings.mpr (by simp [NestPacking])⟩
  obtain ⟨P,p,h⟩ := exists_max_image _ Finset.card ne
  exact ⟨P,mem_nestPackings.mp p,le_antisymm (le_sup (f:=Finset.card) p) (Finset.sup_le h)⟩

/-- A fixed cap K can be embedded in the recording family with D=0, L=K.
There is no dependence on the state, times, or choice of versions. -/
theorem ranked (clear : NoSparse) (R K : ℕ) :
    ∃ C : ℕ, ∀ (c : State) (T : ℕ) (S : Finset V) (ρ : V → ℕ),
      Sound c T S → (∀ I ∈ S, Full T I) → Ranked S R 4 ρ →
      (∀ t col z, (lineAt S t col z).card ≤ K) →
      T ≤ C * ((holes S T).card + 1) := by
  have uniform : ∃ C : ℕ, ∀ a : Recording R 4 0 K,
      a.T ≤ C * ((holes a.S a.T).card + 1) := by
    by_contra! no
    choose A bad using no
    exact clear R 0 K A bad
  obtain ⟨C,hC⟩ := uniform
  refine ⟨C,fun c T S ρ sound full rk bound => hC ⟨c,T,S,ρ,sound,full,rk,?_⟩⟩
  exact fun t col z => (bound t col z).trans (Nat.le_add_right _ _)

private theorem absorb {C T H : ℕ} (est : T ≤ C * (H+1)) (pos : 0 < T → 0 < H) :
    T ≤ (2*C+1)*H := by
  by_cases ht : 0 < T
  · have := pos ht
    apply est.trans
    apply le_trans (Nat.mul_le_mul_left C (show H+1 ≤ 2*H by omega))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · omega

/-- The capped estimate in the introduction. Paths have four arrows
and five distinct completed versions. Each deletion costs at most ten
additional uncovered calls and weakens all occupancy constraints. -/
theorem capped (clear : NoSparse) (R K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      Sound c T S → (∀ I ∈ S, Full T I) →
      (∀ t col z, (lineAt S t col z).card ≤ K) →
      T ≤ C * ((holes S T).card + packingNumber S R 4) := by
  obtain ⟨C,est⟩ := ranked clear R K
  refine ⟨2*(C*10)+1,by omega,?_⟩
  intro c T S sound full limit
  obtain ⟨P,U,ρ,p,sub,rk,cost⟩ := pack_rank S R 4 T (by decide)
  have maxp : P.card ≤ packingNumber S R 4 :=
    le_sup (f:=Finset.card) (mem_packings.mpr p)
  have capU (t col z) : (lineAt U t col z).card ≤ K := by
    apply le_trans _ (limit t col z)
    apply card_le_card
    intro I hi
    obtain ⟨m,r⟩ := mem_lineAt.mp hi
    exact mem_lineAt.mpr ⟨sub m,r⟩
  have bound := est c T U ρ (fun I i => sound I (sub i)) (fun I i => full I (sub i)) rk capU
  apply absorb
  · rw [mul_assoc]
    exact bound.trans (Nat.mul_le_mul_left _ (by omega))
  · intro ht
    have := B91.hole_pos ht (fun I (i : I ∈ S) => genuine (sound I i) (full I i))
    omega

/-- The recording formulation with genuine versions. -/
theorem capped_all (clear : NoSparse) (R K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      (∀ t col z, (lineAt S t col z).card ≤ K) →
      T ≤ C * ((holes S T).card + packingNumber S R 4) := by
  obtain ⟨C,pos,est⟩ := capped clear R K
  exact ⟨C,pos,fun c T S g => est c T S (fun I i => (genuine_iff.mp (g I i)).1)
    (fun I i => (genuine_iff.mp (g I i)).2)⟩

/-- After deleting a path packing and an aligned nest packing the
survivors have cap l + 4*(max R d+1)*(l*(m-1)). The finite reduction
preserves all remaining ranks and uses the original chronology. -/
theorem estimate (clear : NoSparse) (R m d l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    LineEstimate R 4 m d l := by
  apply (reduce_lines (by decide : 0 < 4) hm hl).mpr
  obtain ⟨C,est⟩ := ranked clear R (cap R 4 m d l)
  exact ⟨C,fun c T S ρ s f r _ => est c T S ρ s f r⟩

/-- Section 7, arbitrary initial boards and observation lengths, no
line cap. The line and path maxima are taken independently. -/
theorem linear_full (clear : NoSparse) (R m d l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      Sound c T S → (∀ I ∈ S, Full T I) →
      T ≤ C * ((holes S T).card + packingNumber S R 4 + nestNumber S m d l) := by
  obtain ⟨C,est⟩ := estimate clear R m d l hm hl
  refine ⟨2*C+1,by omega,?_⟩
  intro c T S sound full
  obtain ⟨P,H,p,h,loss⟩ := est c T S sound full
  have maxp : P.card ≤ packingNumber S R 4 := le_sup (f:=Finset.card) (mem_packings.mpr p)
  have maxh : H.card ≤ nestNumber S m d l := le_sup (f:=Finset.card) (mem_nestPackings.mpr h)
  apply absorb
  · exact loss.trans (Nat.mul_le_mul_left _ (by omega))
  · intro ht
    have := B91.hole_pos ht (fun I (i : I ∈ S) => genuine (sound I i) (full I i))
    omega

/-- The pattern-A-only all-length theorem in the same counting notation
as B92. -/
theorem linear_all (clear : NoSparse) (R m d l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      T ≤ C * ((holes S T).card + packingNumber S R 4 + nestNumber S m d l) := by
  obtain ⟨C,pos,est⟩ := linear_full clear R m d l hm hl
  exact ⟨C,pos,fun c T S g => est c T S (fun I i => (genuine_iff.mp (g I i)).1)
    (fun I i => (genuine_iff.mp (g I i)).2)⟩

/-- Discard founders and versions still open at the right boundary. -/
def completed (S : Finset V) (T : ℕ) := S.filter (Full T)

def boundary (S : Finset V) (T : ℕ) := S.filter (fun I => ¬ Full T I)

private def singleDate (I : V) : ℕ := if I.w = 0 then I.r-1 else I.w-1

private theorem lone {I : V} {c : State} {T : ℕ} (h : Valid c T I) (a : ¬ Full T I) :
    singleDate I < T ∧ EndAt I (singleDate I) ∧
      ∀ t < T, EndAt I t → singleDate I = t := by
  have := h.seen
  have := h.limit
  have := h.order
  unfold singleDate EndAt Full at *
  split <;> refine ⟨by omega,by omega,fun t lt e => by omega⟩

/-- Censoring a sound ledger costs exactly one additional hole
per boundary version. Each such version has one observed endpoint, and
no two versions share an endpoint date. -/
theorem holes_completed {c : State} {T : ℕ} {S : Finset V} (sound : Sound c T S) :
    (holes (completed S T) T).card = (holes S T).card + (boundary S T).card := by
  have only (I) (hi : I ∈ boundary S T) := lone (sound _ (mem_filter.mp hi).1) (mem_filter.mp hi).2
  have desc : holes (completed S T) T = holes S T ∪ (boundary S T).image singleDate := by
    ext t
    constructor
    · intro ht
      obtain ⟨rangeT,no⟩ := mem_filter.mp ht
      by_cases h : Has S t
      · obtain ⟨I,m,e⟩ := h
        have cut : I ∈ boundary S T :=
          mem_filter.mpr ⟨m,fun full => no ⟨I,mem_filter.mpr ⟨m,full⟩,e⟩⟩
        exact mem_union_right _ (mem_image.mpr ⟨I,cut,(only _ cut).2.2 t (mem_range.mp rangeT) e⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨rangeT,h⟩)
    · intro ht
      rcases mem_union.mp ht with old|new
      · obtain ⟨rangeT,no⟩ := mem_filter.mp old
        refine mem_filter.mpr ⟨rangeT,?_⟩
        rintro ⟨I,m,e⟩
        exact no ⟨I,(mem_filter.mp m).1,e⟩
      · obtain ⟨I,m,rfl⟩ := mem_image.mp new
        obtain ⟨lt,e,_⟩ := only _ m
        refine mem_filter.mpr ⟨mem_range.mpr lt,?_⟩
        rintro ⟨J,n,f⟩
        have eq := end_unique (sound _ (mem_filter.mp m).1) (sound _ (mem_filter.mp n).1) lt e f
        exact (mem_filter.mp m).2 (eq.symm ▸ (mem_filter.mp n).2)
  have disj : Disjoint (holes S T) ((boundary S T).image singleDate) := by
    apply disjoint_left.mpr
    intro t ht hit
    obtain ⟨I,m,rfl⟩ := mem_image.mp hit
    exact (mem_filter.mp ht).2 ⟨I,(mem_filter.mp m).1,(only _ m).2.1⟩
  rw [desc,card_union_of_disjoint disj,card_image_of_injOn]
  intro I m J n eq
  exact end_unique (sound _ (mem_filter.mp m).1) (sound _ (mem_filter.mp n).1)
    (only I m).1 (only I m).2.1 (eq.symm ▸ (only J n).2.1)

/-- For ledgers with boundary half-versions, the two packing numbers
use completed versions only. No constraint is placed on boundary stock. -/
theorem linear_censored (clear : NoSparse) (R m d l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V), Sound c T S →
      T ≤ C * ((holes S T).card + (boundary S T).card +
        packingNumber (completed S T) R 4 + nestNumber (completed S T) m d l) := by
  obtain ⟨C,pos,est⟩ := linear_full clear R m d l hm hl
  refine ⟨C,pos,fun c T S sound => ?_⟩
  rw [← holes_completed sound]
  exact est c T _ (fun I i => sound I (mem_filter.mp i).1) (fun _ i => (mem_filter.mp i).2)

/-- Capped counterpart. The line cap need hold only for complete versions. -/
theorem capped_censored (clear : NoSparse) (R K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V), Sound c T S →
      (∀ t col z, (lineAt (completed S T) t col z).card ≤ K) →
      T ≤ C * ((holes S T).card + (boundary S T).card +
        packingNumber (completed S T) R 4) := by
  obtain ⟨C,pos,est⟩ := capped clear R K
  refine ⟨C,pos,fun c T S sound bound => ?_⟩
  rw [← holes_completed sound]
  exact est c T _ (fun I i => sound I (mem_filter.mp i).1) (fun _ i => (mem_filter.mp i).2) bound

end
end Langton.F63.B92.Four
