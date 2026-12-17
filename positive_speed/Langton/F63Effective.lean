import Langton.F63Test
import Langton.F63Transfer

/-! # F63 §§1–3. A terminating bound for shallow dates

Run the finite test on every clipped mask. If a forbidden path wins the
race, the clipped landing in question must already have occurred. If a seal
wins, its nonzero displacement bounds every later return to the origin.
Neither branch requires a decision procedure for unrestricted returns.
-/

namespace Langton.F63
open Finset

theorem race_at (s : State) (n R k : ℕ) (free : Free s n R k) :
    AtClock (raceClock R k) s n := by
  intro b _ he _ small
  let m := encode b s
  let u := launch b m
  have p := clipped_prefix s n b small
  have clean := free_clip s u n R k p free
  have hit : (run u n).pos = u.pos := by
    rw [← sub_eq_zero]
    change relPos u n = 0
    rw [← (p.1 n le_rfl).1]
    exact sub_eq_zero.mpr he
  let q := stoppingTime b R k m
  have stop : success u b R k q = true :=
    Nat.find_spec (terminates (launch b m) b R k (finite_launch b m) (enclosed_launch b m))
  refine le_trans ?_ (Finset.le_sup (f:=fun m : Mask b =>
    horizon (stoppingTime b R k m)) (mem_univ m))
  change n ≤ horizon q
  rw [success,Bool.or_eq_true,decide_eq_true_eq] at stop
  rcases stop with yes|⟨t,P,ok⟩
  · have lt : n < q := lt_of_not_ge fun le =>
      free_mono le clean ((checkPath_iff _ _ _ _).mp yes)
    unfold horizon
    omega
  · have h := return_bound_of_seal u b t.val P.val n (enclosed_launch b m) ok hit
    have := Nat.mul_le_mul (show P.val+t.val+1 ≤ q+q+1 by omega) (show P.val ≤ q by omega)
    unfold horizon
    omega

def offset (a : ℕ) (I : V) : V := ⟨I.site,a+I.w,a+I.r⟩

variable {c : State} {S : Finset V} {T R k : ℕ} {ρ : V → ℕ}

theorem detected (h : Sound c T S) (a n : ℕ) (lt : a+n ≤ T)
    (all : ∀ t, a ≤ t → t < a+n → Has S t)
    (I : V) (g : Genuine (run c a) n I) : offset a I ∈ S := by
  obtain ⟨w,r,iw,ir,wr,rt,wp,wc,rp,_,gap⟩ := g
  simp only [read, ← run_add] at wp wc rp gap
  obtain ⟨J,j,jw,jr⟩ := actual_return (w:=a+w) (r:=a+r) h
    (all _ (by omega) (by omega)) (by omega) (by omega) (wp.trans rp.symm) wc
    (fun t l u e => gap (t-a) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le (by omega : a ≤ t)];exact e.trans rp))
  have pos := ((h J j).writer _ jw).1.symm.trans wp
  have eq : offset a I = J := by
    unfold offset
    rw [iw,ir,← pos,← Nat.add_assoc,← Nat.add_assoc,← jw,← jr]
  exact eq.symm ▸ j

theorem free_ranked (h : Sound c T S) (rk : Ranked S R k ρ)
    (a n : ℕ) (lt : a+n ≤ T) (all : ∀ t, a ≤ t → t < a+n → Has S t) :
    Free (run c a) n R k := by
  rintro ⟨f,g,e⟩
  have mem (i) (hi : i ≤ k) := detected h a n lt all _ (g i hi)
  have lower (i) (hi : i ≤ k) : i ≤ ρ (offset a (f i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have edge : Arrow R (offset a (f i)) (offset a (f (i+1))) := by
        obtain ⟨x,y,z,d⟩ := e i hi
        exact ⟨Nat.add_lt_add_left x a,Nat.add_lt_add_left y a,Nat.add_lt_add_left z a,d⟩
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (rk.2 _ (mem _ (by omega)) _ (mem _ hi) edge))
  exact (not_lt_of_ge (lower k le_rfl)) (rk.1 _ (mem k le_rfl))

theorem effective_clock (R k : ℕ) : RankedClock (raceClock R k) R k := by
  intro c T S ρ h rk w r wr rt all
  constructor
  · exact race_at _ _ _ _ (free_ranked h rk w (r-w) (by omega)
      (fun t l u => all t l (by omega)))
  · apply race_at
    apply free_reverse
    exact free_ranked h rk (w+1) (r-w) (by omega) (fun t l u => all t (by omega) (by omega))

/-- A computable uniform constant. The exhaustive enumeration is large. -/
def effectiveC (R k : ℕ) := constant (raceClock R k) R k

theorem effective_packing {K : ℕ} {M : Finset ℕ} (hk : 0 < k) (h : Sound c T S)
    (marks : ∀ t ∈ M, t < T ∧ (active S t).card ≤ K) :
    ∃ P, Packing S R k P ∧ M.card ≤ effectiveC R k *
      ((holes S T).card + 1 + 2*(k+1)*P.card) * (2*K+1)^((k+1)/2) :=
  packing_count (effective_clock R k) hk h marks

theorem effective_observable (c : State) (a T K R k : ℕ) (M : Finset ℕ)
    (marks : ∀ t ∈ M, t < T ∧ Low c K (a+t))
    (many : effectiveC R (k+2) * (2*K+1)^((k+1)/2 + 1) < M.card) :
    ∃ f, CompletedPath (run c a) T R k f := by
  apply observed_to_completed (effective_clock R (k+2)) _ many
  simpa only [Low,run_add c a] using marks

end Langton.F63
