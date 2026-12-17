import Langton.F63Graph
import Langton.F63Clock
import Langton.F63Short
import Langton.F63Split

/-! F63 §3, using a compact first-return bound in both time directions.
All ranks are kept fixed during the deletion of expensive endpoints. -/

namespace Langton.F63
open Finset

variable {c : State} {S : Finset V} {H : ℕ → ℕ} {ρ : V → ℕ}
  {T R k u v j w r b : ℕ} {I : V}

/-- A compact return bound can be used to find an earlier crossing.
    The earlier vertex may have a missing writer. -/
theorem previous_arrow (clk : AtClock H (run c w) (r-w)) (h : Sound c T S) (rb : R ≤ b)
    (iw : I.w = w+1) (ir : I.r = r+1) (i : I ∈ S) (lt : r < T)
    (all : ∀ t, w < t → t < r → Has S t) (big : H b < r-w) :
    ∃ J ∈ S, Arrow R J I ∧ ¬ Short T b J ∧
      ∃ t, w < t ∧ t < r ∧ J.r = t+1 := by
  have vi := h I i
  have := vi.order
  have pw := (vi.writer _ iw).1
  have pr := (vi.eraser _ ir lt).1
  obtain ⟨t,l,g,d,col,first⟩ := far_before c w r b clk (by omega) (pr.trans pw.symm)
    (fun y a b => fun eq => vi.unused y (by omega) (by omega) (eq.trans pw)) big
  obtain ⟨J,s,e⟩ := all t l g
  have vj := h J s
  obtain ⟨pt,_,f⟩ := atCall vj (g.trans lt) e
  have jr := f col
  have jw : J.w ≤ w := by
    by_contra! no
    have := vj.order
    exact first (J.w-1) (by omega) (by omega) ((vj.writer _ (by omega)).1.trans pt.symm)
  have gap := d.trans_le (sup_run c w t l.le)
  rw [pt,pw] at d
  exact ⟨J,s,⟨by omega,by omega,by omega,rb.trans_lt d⟩,
    fun a => by have := a.2;omega,t,l,g,jr⟩

/-- The inverse uses the actual Black eraser as the reverse writer.
    The later vertex may have a missing eraser. -/
theorem next_arrow (clk : AtClock H (inverse (run (run c w) ((r-w)+1))) (r-w)) (h : Sound c T S) (rb : R ≤ b)
    (iw : I.w = w+1) (ir : I.r = r+1) (i : I ∈ S) (lt : r < T)
    (all : ∀ t, w < t → t < r → Has S t) (big : H b < r-w) :
    ∃ J ∈ S, Arrow R I J ∧ ¬ Short T b J ∧
      ∃ t, w < t ∧ t < r ∧ J.w = t+1 := by
  have vi := h I i
  have := vi.order
  have pw := (vi.writer _ iw).1
  have pr := (vi.eraser _ ir lt).1
  obtain ⟨t,l,g,d,col,last⟩ := far_after c w r b clk (by omega) (pr.trans pw.symm)
    (fun y a b => fun eq => vi.unused y (by omega) (by omega) (eq.trans pw)) big
  obtain ⟨J,s,e⟩ := all t l g
  have vj := h J s
  obtain ⟨pt,f,_⟩ := atCall vj (g.trans lt) e
  have jw := f col
  have jr : r+1 < J.r := by
    by_contra! no
    have := vj.order
    exact last (J.r-1) (by omega) (by omega)
      ((vj.eraser _ (by omega) (by omega)).1.trans pt.symm)
  rw [sup_symm,pw,← pr] at d
  have gap := d.trans_le (sup_run c t r g.le)
  rw [pt,pr] at d
  exact ⟨J,s,⟨by omega,by omega,by omega,rb.trans_lt d⟩,
    fun a => by have := a.2;have := a.1.2;omega,t,l,g,jw⟩

def bound (H : ℕ → ℕ) (R : ℕ) : ℕ → ℕ
  | 0 => R
  | j+1 => max (bound H R j) (H (bound H R j))

theorem threshold (H : ℕ → ℕ) (R j : ℕ) : R ≤ bound H R j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (le_max_left _ _)

def Peeled (k : ℕ) (ρ : V → ℕ) (j : ℕ) (I : V) := ρ I < j ∨ k ≤ ρ I + j

structure Good (S : Finset V) (T R k : ℕ) (ρ : V → ℕ) (H : ℕ → ℕ) (j u v : ℕ) : Prop where
  limit : v ≤ T
  covered : ∀ t, u ≤ t → t < v → Has S t
  small : ∀ I ∈ S, Peeled k ρ j I → ∀ t, u ≤ t → t < v → EndAt I t →
    Short T (bound H R j) I

/-- Only the two clocks for a covered interval in a ranked ledger are used.
The right clock runs backwards from the actual last call. -/
def RankedClock (H : ℕ → ℕ) (R k : ℕ) : Prop :=
  ∀ (c : State) (T : ℕ) (S : Finset V) (ρ : V → ℕ), Sound c T S → Ranked S R k ρ →
    ∀ w r : ℕ, w < r → r < T → (∀ t, w ≤ t → t ≤ r → Has S t) →
      AtClock H (run c w) (r-w) ∧ AtClock H (inverse (run (run c w) ((r-w)+1))) (r-w)

theorem Clock.ranked (h : Clock H) (R k : ℕ) : RankedClock H R k :=
  fun _ _ _ _ _ _ _ _ _ _ _ => ⟨h _ _,h _ _⟩

theorem internal (clk : RankedClock H R k) (h : Sound c T S) (rk : Ranked S R k ρ)
    (g : Good S T R k ρ H j u v)
    (i : I ∈ S) (p : Peeled k ρ (j+1) I) (a : u < I.w) (z : I.r ≤ v) :
    Short T (bound H R (j+1)) I := by
  have := g.limit
  have := (h I i).order
  have iw : I.w = I.w-1+1 := by omega
  have ir : I.r = I.r-1+1 := by omega
  have all : ∀ t, I.w-1 < t → t < I.r-1 → Has S t :=
    fun t l r => g.covered _ (by omega) (by omega)
  refine ⟨⟨by omega,by omega⟩,?_⟩
  rw [bound]
  by_contra! bad
  have big : H (bound H R j) < I.r-1-(I.w-1) := by omega
  have clocks := clk c T S ρ h rk (I.w-1) (I.r-1) (by omega) (by omega)
    (fun t l r => g.covered t (by omega) (by omega))
  unfold Peeled at p
  rcases p with left|right
  · obtain ⟨J,s,e,long,t,l,r,w⟩ :=
      previous_arrow clocks.1 h (threshold H R j) iw ir i (by omega) all big
    have := rk.2 J s I i e
    exact long (g.small _ s (.inl (by omega)) t (by omega) (by omega) (.inr w))
  · obtain ⟨J,s,e,long,t,l,r,w⟩ :=
      next_arrow clocks.2 h (threshold H R j) iw ir i (by omega) all big
    have := rk.2 I i J s e
    exact long (g.small _ s (.inr (by omega)) t (by omega) (by omega) (.inl w))

end Langton.F63

namespace Langton.F63
open Finset

variable {c : State} {S : Finset V} {H : ℕ → ℕ} {ρ : V → ℕ}
  {T R k u v j x y K : ℕ} {I : V}

/-- A long endpoint in the half-open interval [x,y) is either an erasure
    of a version active at x or a write of one active at y. -/
theorem peel_step (clk : RankedClock H R k) (h : Sound c T S) (rk : Ranked S R k ρ)
    (g : Good S T R k ρ H j u v) (ux : u ≤ x) (_xy : x < y) (yv : y < v)
    (lo : (active S x).card ≤ K) (hi : (active S y).card ≤ K) :
    ∃ E : Finset ℕ, E.card ≤ 2*K ∧ ∀ l r : ℕ, x ≤ l → l ≤ r → r ≤ y →
       (∀ t, l ≤ t → t < r → t ∉ E) → Good S T R k ρ H (j+1) l r := by
  let A := (active S x).image (fun I => I.r-1)
  let B := (active S y).image (fun I => I.w-1)
  have a : A.card ≤ K := card_image_le.trans lo
  have b : B.card ≤ K := card_image_le.trans hi
  refine ⟨A ∪ B,(card_union_le _ _).trans (by omega),?_⟩
  intro l r xl lr ry clean
  have := g.limit
  refine ⟨by omega,fun t m n => g.covered _ (by omega) (by omega),?_⟩
  intro I i p t m n e
  have := (h I i).order
  by_cases both : u < I.w ∧ I.r ≤ v
  · exact internal clk h rk g i p both.1 both.2
  apply False.elim
  apply clean t m n
  rw [mem_union]
  rcases e with w|z
  · right
    exact mem_image.mpr ⟨I,mem_filter.mpr ⟨i,by omega⟩,by omega⟩
  · left
    exact mem_image.mpr ⟨I,mem_filter.mpr ⟨i,by omega⟩,by omega⟩

def layers (k : ℕ) := (k+1)/2

theorem peel_last (h : Sound c T S)
    (g : Good S T R k ρ H (layers k) u v) (uv : u ≤ v) :
    v-u ≤ shortLimit (bound H R (layers k)) := by
  apply short_run c _ _ _ uv
  intro t l r
  obtain ⟨I,i,e⟩ := g.covered _ l r
  have s := g.small I i (by unfold Peeled layers;omega) t l r e
  obtain ⟨w,z,iw,iz,wz,_,wp,wc,zp,zc,_⟩ := genuine (h I i) s.1
  have := s.2
  obtain ⟨pos,a,b⟩ := atCall (h I i) (r.trans_le g.limit) e
  constructor
  · intro col
    have := a col
    exact ⟨z,by omega,by omega,zp.trans pos.symm⟩
  · intro col
    have := b col
    exact ⟨w,by omega,by omega,wp.trans pos.symm⟩

def constant (H : ℕ → ℕ) (R k : ℕ) :=
  shortLimit (bound H R (layers k)) + layers k + 1

theorem ranked_count (clk : RankedClock H R k) (h : Sound c T S) (rk : Ranked S R k ρ)
    (M : Finset ℕ) (marks : ∀ t ∈ M, t < T ∧ (active S t).card ≤ K) :
    M.card ≤ constant H R k * ((holes S T).card+1) * (2*K+1)^layers k := by
  classical
  refine peel_with_holes (K:=K) (a:=0) (b:=T) (p:=layers k)
    (N:=shortLimit (bound H R (layers k))) (Good S T R k ρ H) ?_ ?_ ?_ ?_
  · intro j u v _ _ good x mx y my ux xy yv
    exact peel_step clk h rk good ux xy yv (marks x mx).2 (marks y my).2
  · exact fun _ _ le good => peel_last h good le
  · exact fun t ht => ⟨Nat.zero_le _,(marks t ht).1⟩
  · intro u v _ _ hi clean
    refine ⟨hi,?_,?_⟩
    · intro t l r
      by_contra bad
      exact clean t l r (mem_filter.mpr ⟨mem_range.mpr (r.trans_le hi),bad⟩)
    · intro I i j
      have := (rk.1 I i)
      unfold Peeled at j
      omega

end Langton.F63
