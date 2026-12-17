import Langton.B91Replay

/-!
# B91. Every replayed calendar has an external mate

Assume every call in a fixed role has a partner at finite signed temporal
offset. On any finite window in this role, the interval spanning all its
versions is eventually contained in some larger fixed window. Repeat that
expansion once for each rank peeling layer. The F63 return clock then bounds
the length of the original window independently of its size.
-/

namespace Langton.F63.B91
open Filter Finset

variable {R k D L : ℕ} {B : ℕ → Recording R k D L} {t : ℕ → ℕ}

/-- Every fixed relative date is observed and has a version contained
in a fixed centered window, eventually along the recording sequence. -/
private def Tight (B : ℕ → Recording R k D L) (t : ℕ → ℕ) : Prop :=
  ∀ z : ℤ, ∃ b : ℕ, ∀ᶠ i in atTop,
    ∃ u : ℕ, u < (B i).T ∧ (u:ℤ) = t i + z ∧
      ∃ I ∈ (B i).S, EndAt I u ∧ t i < I.w + b ∧ I.r ≤ t i + b + 1

/-- Expand an arbitrary finite window once. The enlarged radius is not
required to be independent of the original window. -/
private theorem expand_window (all : Tight B t) (M : ℕ) :
    ∃ N : ℕ, ∀ᶠ i in atTop,
      M ≤ t i ∧ t i+M+1 ≤ (B i).T ∧
      ∀ u : ℕ, t i-M ≤ u → u < t i+M+1 →
        ∃ I ∈ (B i).S, EndAt I u ∧ t i < I.w + N ∧ I.r ≤ t i+N+1 := by
  unfold Tight at all
  choose b hb using all
  let W := Icc (-(M:ℤ)) M
  refine ⟨W.sup b,?_⟩
  filter_upwards [(eventually_all_finset W).mpr (fun z _ => hb z)] with i ok
  obtain ⟨l,_,el,_⟩ := ok (-(M:ℤ)) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  obtain ⟨r,hi,er,_⟩ := ok M (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  refine ⟨by omega,by omega,?_⟩
  intro u lo up
  have mem : (u:ℤ) - t i ∈ W := mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨v,_,eq,I,si,hit,lw,ur⟩ := ok _ mem
  have bound := Finset.le_sup (f:=b) mem
  obtain rfl : v = u := by omega
  exact ⟨I,si,hit,by omega,by omega⟩

/-- Internal rank peeling inside the larger window pays for all newly
peeled endpoints in the original window. -/
private theorem good_window (all : Tight B t) {H : ℕ → ℕ}
    (clk : RankedClock H R k) (j M : ℕ) :
    ∀ᶠ i in atTop, M ≤ t i ∧
      Good (B i).S (B i).T R k (B i).ρ H j (t i-M) (t i+M+1) := by
  induction j generalizing M with
  | zero =>
    obtain ⟨N,enlarge⟩ := expand_window all M
    filter_upwards [enlarge] with i e
    obtain ⟨lo,hi,w⟩ := e
    refine ⟨lo,hi,?_,?_⟩
    · intro u l r
      obtain ⟨I,s,hit,_⟩ := w u l r
      exact ⟨I,s,hit⟩
    · intro I si p
      have := (B i).ranked.1 I si
      unfold Peeled at p
      omega
  | succ j ih =>
    obtain ⟨N,enlarge⟩ := expand_window all M
    filter_upwards [enlarge,ih N] with i e old
    obtain ⟨lo,hi,w⟩ := e
    refine ⟨lo,hi,?_,?_⟩
    · intro u l r
      obtain ⟨I,s,hit,_⟩ := w u l r
      exact ⟨I,s,hit⟩
    · intro I si p u l r hit
      obtain ⟨J,sj,e',lw,ur⟩ := w u l r
      obtain rfl := end_unique ((B i).sound I si) ((B i).sound J sj)
        (r.trans_le hi) hit e'
      exact internal clk (B i).sound (B i).ranked old.2 si p (by omega) ur

/-- No sequence of ranked sound ledgers can stabilize all mate lags at
one center. This form does not require stationarity or any line bound. -/
private theorem not_tight (B : ℕ → Recording R k D L) (t : ℕ → ℕ) :
    ¬ Tight B t := by
  intro all
  obtain ⟨H,clk⟩ := clock_exists
  let M := shortLimit (bound H R (layers k))
  obtain ⟨i,lo,g⟩ := (good_window all (clk.ranked R k) (layers k) M).exists
  have contra := peel_last (B i).sound g (by omega)
  change t i+M+1-(t i-M) ≤ M at contra
  omega


variable {A : ℕ → Recording R k D L} {x : Film}

/-- Every calendar has an incident inter-role family. A finite set of
rank layers suffices for the contradiction, so this does not require
a uniform bound on the putative internal mate lags. -/
theorem Replay.no_isolated (h : Replay A x) (w : Word) :
    ∃ z : ℤ, Far x (w*tick^z) (w*tick^z*star) ∨ Far x (w*tick^z*star) (w*tick^z) := by
  by_contra! isolated
  apply not_tight (fun i => A (h.n i)) (fun i => h.time i w)
  intro z
  let u := w*tick^z
  obtain ⟨r,lag⟩ := (h.same_iff u (u*star)).mp (isolated z)
  refine ⟨z.natAbs + r.natAbs,?_⟩
  filter_upwards [h.ztime w z,h.good u,lag] with i eq g er
  change (h.time i u : ℤ) = h.time i w + z at eq
  obtain ⟨si,hit⟩ := (A (h.n i)).chosen (h.idx i u) g.1
  have ends := (A (h.n i)).ends (h.idx i u) g.1
  rw [← h.star_time] at ends
  refine ⟨h.time i u,by omega,eq,_,si,hit,?_⟩
  unfold Replay.time at *
  dsimp only at ends
  omega

end Langton.F63.B91
