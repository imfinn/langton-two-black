import Langton.F63Finite
import Langton.F63Windows

/-! # F63 in the counting notation of the source
The maximum below is over the actual disjoint packings on S. The proof of
the main bound exhibits a packing, so does not compute that maximum.
The final test computes the low cuts from queried paint only.
-/

namespace Langton.F63
open Finset

def shallow (S : Finset V) (T K : ℕ) :=
  (range T).filter fun t => (active S t).card ≤ K

noncomputable def packings (S : Finset V) (R k : ℕ) : Finset (Finset (Finset V)) := by
  classical
  exact S.powerset.powerset.filter (Packing S R k)

noncomputable def packingNumber (S : Finset V) (R k : ℕ) :=
  (packings S R k).sup Finset.card

variable {c : State} {S : Finset V} {T R k K : ℕ}

theorem mem_packings {P : Finset (Finset V)} :
    P ∈ packings S R k ↔ Packing S R k P := by
  classical
  rw [packings,mem_filter,mem_powerset]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro U u
  obtain ⟨f,p,rfl⟩ := h.1 U u
  apply mem_powerset.mpr
  intro I i
  obtain ⟨j,g,rfl⟩ := mem_image.mp i
  exact p.1 j (Nat.le_of_lt_succ (mem_range.mp g))

theorem maximum_exists (S : Finset V) (R k : ℕ) :
    ∃ P, Packing S R k P ∧ P.card = packingNumber S R k := by
  have ne : (packings S R k).Nonempty := ⟨∅,mem_packings.mpr (by simp [Packing])⟩
  obtain ⟨P,p,h⟩ := exists_max_image (packings S R k) Finset.card ne
  exact ⟨P,mem_packings.mp p,le_antisymm (le_sup (f:=Finset.card) p) (Finset.sup_le h)⟩

/-- Equation (1) with p = ceil(k/2), m the maximum packing size, and e
    the number of omitted calls. The starting state can be arbitrary. -/
theorem equation_one (hk : 0 < k) (s : Sound c T S) (R K : ℕ) :
    (shallow S T K).card ≤ effectiveC R k *
      ((holes S T).card + 1 + 2*(k+1)*packingNumber S R k) * (2*K+1)^((k+1)/2) := by
  have marks (t) (h : t ∈ shallow S T K) : t < T ∧ (active S t).card ≤ K :=
    ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  obtain ⟨P,p,h⟩ := effective_packing (R:=R) hk s marks
  have le : P.card ≤ packingNumber S R k := le_sup (f:=Finset.card) (mem_packings.mpr p)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)))

/-- Black sites among sites queried somewhere in the finite recording. -/
def queriedBlack (c : State) (T t : ℕ) : Finset Point :=
  ((range T).image fun i => (run c i).pos).filter fun p => (run c t).board p = true

theorem ledger_image (h : Sound c T S) (all : ∀ t < T, Has S t) {t : ℕ} (le : t ≤ T) :
    (active S t).image V.site = queriedBlack c T t := by
  ext p
  constructor
  · intro i
    obtain ⟨I,m,rfl⟩ := mem_image.mp i
    obtain ⟨j,l⟩ := mem_filter.mp m
    have v := h I j
    refine mem_filter.mpr ⟨mem_image.mpr ?_,v.painted t l⟩
    have := v.limit
    have := v.order
    rcases v.seen with w|r
    · exact ⟨I.w-1,mem_range.mpr (by omega),(v.writer _ (by omega)).1⟩
    · exact ⟨I.r-1,mem_range.mpr (by omega),(v.eraser _ (by omega) (by omega)).1⟩
  · intro m
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨i,hi,e⟩ := mem_image.mp a
    obtain ⟨I,v,l,x⟩ := queried_live le b ⟨i,mem_range.mp hi,e⟩
    exact mem_image.mpr ⟨I,mem_filter.mpr ⟨full_ledger h all I v,l⟩,x⟩

theorem exact_depth (h : Sound c T S) (all : ∀ t < T, Has S t) {t : ℕ} (le : t ≤ T) :
    (active S t).card = (queriedBlack c T t).card := by
  rw [← ledger_image h all le]
  symm
  apply card_image_of_injOn
  intro I i J j e
  obtain ⟨p,a⟩ := mem_filter.mp i
  obtain ⟨q,b⟩ := mem_filter.mp j
  exact live_unique (h I p) (h J q) a b e

def cheap (c : State) (T K : ℕ) :=
  (range T).filter fun t => (queriedBlack c T t).card ≤ K

/-- Both sides are finite tests. No upper bound on the total initial
    ink, and no information about paint outside the queried sites. -/
theorem observable_test (c : State) (T K R k : ℕ)
    (many : effectiveC R (k+2) * (2*K+1)^((k+1)/2+1) < (cheap c T K).card) :
    checkPath c T R k = true := by
  obtain ⟨S,h,all⟩ := ledger c T
  rw [checkPath_iff]
  by_contra no
  have none : ¬ ∃ f, Path S R (k+2) f := fun ⟨_,p⟩ => no ⟨_,censor h p⟩
  obtain ⟨ρ,rk⟩ := ranked_of_no_path (by omega) none
  have marks (t) (i : t ∈ cheap c T K) : t < T ∧ (active S t).card ≤ K := by
    obtain ⟨m,x⟩ := mem_filter.mp i
    have lt := mem_range.mp m
    exact ⟨lt,by rw [exact_depth h all lt.le];exact x⟩
  have lim := ranked_count (effective_clock R (k+2)) h rk _ marks
  rw [holes_empty all,card_empty,zero_add,mul_one,
    show layers (k+2) = (k+1)/2+1 by unfold layers;omega] at lim
  exact not_lt_of_ge lim many

theorem genuine_iff {c : State} {T : ℕ} {I : V} :
    Genuine c T I ↔ Valid c T I ∧ Full T I := by
  refine ⟨fun g => ?_,fun h => genuine h.1 h.2⟩
  obtain ⟨S,h,all⟩ := ledger c T
  have mem := detected h 0 T (by omega) (fun t _ u => all t (by omega)) I g
  have i : I ∈ S := by simpa [offset] using mem
  obtain ⟨w,r,e,f,_,lt,_⟩ := g
  exact ⟨h I i,by unfold Full;omega⟩

end Langton.F63
