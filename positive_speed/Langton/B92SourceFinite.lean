import Langton.F63Effective
import Langton.F63Trim

/-!
# C75 §4. A compact family of genuine source futures

For a covered interval with no remote incoming payments we peel ranks
from the input side only. The effective return clock bounds the age
of every paid version after k such steps. At a cut this puts all opening
Black sites queried by the suffix in a fixed finite square.

We use finite masks as codes for entire signed futures. Different cuts
need not choose their masks consistently, since equality of two codes
already gives equality of the two resulting futures.
-/

namespace Langton.F63.B92
open Filter Finset

/-- Effective radius after peeling all k input ranks. -/
def sourceRadius (R k : ℕ) := bound (raceClock R k) R k

/-- The number of centered masks with an incoming direction. -/
def Q (R k : ℕ) := 4 * 2^((2 * sourceRadius R k + 1)^2)

theorem card_masks (b : ℕ) : Fintype.card (Mask b) = 4 * 2^((2*b+1)^2) := by
  have d : Fintype.card Dir = 4 := by decide
  simp [Mask,Fintype.card_fun,d,box_card]

/-- Log the heading before the turn and the color actually read. -/
def letter (s : State) (i : ℕ) : Dir × Bool := ((run s i).dir,read s i)

/-- Every opening Black site used by the observed suffix is close if
every Black read has some earlier visit within b dates. -/
theorem clip_paid (c : State) (a n b : ℕ)
    (paid : ∀ r, a ≤ r → r < a+n → read c r = true →
      ∃ w, w < r ∧ r ≤ w+b ∧ (run c w).pos = (run c r).pos) :
    Prefix (run c a) (launch b (encode b (run c a))) n := by
  apply clipped_prefix
  intro i hi black
  rw [← run_add] at black ⊢
  obtain ⟨r,lo,up,eq,clear⟩ := first_in c a (a+i) (by omega)
  rw [←eq] at black ⊢
  have br : read c r = true := (unchanged c _ lo clear).trans black
  obtain ⟨w,lt,age,site⟩ := paid r lo (by omega) br
  have before : w < a := lt_of_not_ge fun ge => clear w ge lt site
  exact (sup_run c a r lo).trans (by omega)

/-- The agreement needed by the finite-code argument follows from
relative prefix agreement. -/
theorem prefix_letter {s u : State} {n i : ℕ} (agree : Prefix s u n) (hi : i < n) :
    letter s i = letter u i := Prod.ext (agree.1 i hi.le).2 (agree.2 i hi)

/-- A single mask suffices for all lengths, although the finite
observations may have used unrelated initial boards. -/
theorem one_launch (b : ℕ) (f : ℕ → Dir × Bool)
    (approx : ∀ n : ℕ, ∃ m : Mask b, ∀ i < n, letter (launch b m) i = f i) :
    ∃ m : Mask b, ∀ i, letter (launch b m) i = f i := by
  classical
  by_contra! bad
  choose t ht using bad
  let N := univ.sup t
  obtain ⟨m,agree⟩ := approx (N+1)
  have le : t m ≤ N := le_sup (f:=t) (mem_univ m)
  exact ht m (agree _ (by omega))

/-- If a bi-infinite calendar has at most q distinct future codes,
its whole signed word has a positive period at most q.

If all these periods failed, choose one failure for each. Place q+1 cuts
before the earliest failure. Two codes coincide there, so their distance
is a period extending past the very failure chosen for it. -/
theorem finite_futures {ι α : Type*} [Fintype ι] (word : ℤ → α)
    (code : ℤ → ι) (same : ∀ a b, code a = code b →
      ∀ n : ℕ, word (a+n) = word (b+n)) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card ι ∧ ∀ z : ℤ, word (z+p) = word z := by
  classical
  let q := Fintype.card ι
  by_contra! no
  have fail (p : ℕ) : ∃ z : ℤ, 0 < p → p ≤ q → word (z+p) ≠ word z := by
    by_cases ok : 0 < p ∧ p ≤ q
    · obtain ⟨z,h⟩ := no p ok.1 ok.2
      exact ⟨z,fun _ _ => h⟩
    · exact ⟨0,fun a b => (ok ⟨a,b⟩).elim⟩
  choose z hz using fail
  let H := (range (q+1)).sup (fun p => (z p).natAbs)
  let start : ℤ := -(H:ℤ) - q
  let g (i : Fin (q+1)) := code (start + i.val)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp [q])
  obtain ⟨a,b,ab,bq,repeatCode⟩ :
      ∃ a b : ℕ, a < b ∧ b ≤ q ∧ code (start+a) = code (start+b) := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨i.val,j.val,lt,Nat.le_of_lt_succ j.isLt,eq⟩
    · exact ⟨j.val,i.val,lt,Nat.le_of_lt_succ i.isLt,eq.symm⟩
  let p := b-a
  have hp : 0 < p := by unfold p; omega
  have lt : p ≤ q := by unfold p; omega
  have lower : (z p).natAbs ≤ H := le_sup (f:=fun n => (z n).natAbs) (mem_range.mpr (Nat.lt_succ_of_le lt))
  let n := (z p - (start + a)).toNat
  have hit := same _ _ repeatCode n
  have offset : (p:ℤ) = (b:ℤ) - a := by unfold p; omega
  have es : (start+a) + (n:ℤ) = z p := by unfold n start; omega
  have et : (start+b) + (n:ℤ) = z p+p := by omega
  rw [es,et] at hit
  exact hz p hp lt hit.symm

/-- A repeated signed future of a genuine ant translates with nonzero
displacement by the square escape bound. -/
theorem translates_of_letter (s : State) {p : ℕ} (positive : 0 < p)
    (period : ∀ n, letter s (p+n) = letter s n) :
    TranslatesFrom s p (relPos s p) := by
  refine translates_of_prefix s p positive ?_
  intro n
  apply prefix_of_word
  · simpa [letter] using (congrArg Prod.fst (period 0)).symm
  · intro i _
    simpa only [letter,read,run_add] using (congrArg Prod.snd (period i)).symm


/-- A finite window in which erasers of rank less than j have uniformly
bounded age. No length restriction is placed on outgoing writes. -/
structure Young (S : Finset V) (T R k : ℕ) (ρ : V → ℕ) (j a b : ℕ) : Prop where
  limit : b ≤ T
  covered : ∀ t, a ≤ t → t < b → Has S t
  small : ∀ I ∈ S, ρ I < j → ∀ t, a ≤ t → t < b → I.r = t+1 →
    Short T (bound (raceClock R k) R j) I

variable {c : State} {T R k j a b : ℕ} {S : Finset V} {ρ : V → ℕ} {I : V}

/-- If both endpoints lie in the old window, a long erasure at the
next rank would need a long predecessor erased within that window. -/
theorem Young.internal (g : Young S T R k ρ j a b)
    (h : Sound c T S) (rk : Ranked S R k ρ) (i : I ∈ S)
    (low : ρ I < j+1) (l : a < I.w) (r : I.r ≤ b) :
    Short T (bound (raceClock R k) R (j+1)) I := by
  have := g.limit
  have := (h I i).order
  have iw : I.w = I.w-1+1 := by omega
  have ir : I.r = I.r-1+1 := by omega
  refine ⟨⟨by omega,by omega⟩,?_⟩
  rw [bound]
  by_contra! big
  have clock := effective_clock R k c T S ρ h rk (I.w-1) (I.r-1) (by omega) (by omega)
    (fun t p q => g.covered t (by omega) (by omega))
  obtain ⟨J,s,e,long,t,u,v,jr⟩ :=
    previous_arrow clock.1 h (threshold (raceClock R k) R j) iw ir i
      (by omega) (fun t p q => g.covered t (by omega) (by omega)) (by omega)
  have := rk.2 J s I i e
  exact long (g.small J s (by omega) t (by omega) (by omega) jr)

/-- At full depth the actual future in this window can be launched from
a fixed finite square centered on the ant at the first cut. -/
theorem Young.launch_prefix (g : Young S T R k ρ k a b)
    (h : Sound c T S) (rk : Ranked S R k ρ) {n : ℕ} (size : a+n ≤ b) :
    Prefix (run c a) (launch (sourceRadius R k) (encode (sourceRadius R k) (run c a))) n := by
  apply clip_paid
  intro r ar rb black
  have lt : r < T := rb.trans_le (size.trans g.limit)
  obtain ⟨J,s,e⟩ := g.covered r ar (rb.trans_le size)
  have hJ := h J s
  obtain ⟨pos,_,paid⟩ := atCall hJ lt e
  have er := paid black
  obtain ⟨full,age⟩ := g.small J s (rk.1 _ s) r ar (rb.trans_le size) er
  have := full.1
  have := hJ.order
  have eq := (hJ.writer (J.w-1) (by omega)).1.trans pos.symm
  exact ⟨J.w-1,by omega,by unfold sourceRadius; omega,eq⟩

end Langton.F63.B92
