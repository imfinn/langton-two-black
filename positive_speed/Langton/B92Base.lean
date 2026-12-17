import Langton.B92Core

/-! # B92. The B91 limit construction without pair exclusion

These versions of the B91 lemmas use the line occupancy cap alone and
share the compact law, marked events, recurrence and visit estimates.
-/

/-! ## B91Support under an arbitrary line cap -/
namespace Langton.F63.B92
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {R k D L : ℕ}

/-- Empirical tail estimate. If the date is unpaired its dummy version
has no strictly intermediate calls and is never heavy for positive N. -/
theorem Recording.selected_heavy_count (B : Recording R k D L) (col : Bool) (N : ℕ) :
    (univ.filter (fun i : Fin B.T => B.root i (1,.heavy col N) = true)).card * N ≤
      (2*cap R k 2 D L)*B.dates.card := by
  classical
  by_cases hz : N = 0
  · simp [hz]
  let C := B.S.filter fun I => N ≤ (B.selectedLine col I).card
  let W := C.image (fun I => I.w-1)
  let Z := C.image (fun I => I.r-1)
  have count : (univ.filter (fun i : Fin B.T => B.root i (1,.heavy col N) = true)).card ≤
      (W ∪ Z).card := by
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    have heavy := (mem_filter.mp hi).2
    simp only [Recording.root,Recording.move_one,Recording.asks,decide_eq_true_eq] at heavy
    have has : Has B.S i := by
      by_contra no
      have bad : B.vertex i = ⟨(0,0),0,0⟩ := by rw [Recording.vertex,dif_neg no]; rfl
      rw [bad] at heavy
      simp [selectedLine,lineDates,hz] at heavy
    obtain ⟨m,e⟩ := B.chosen i has
    have costly_i : B.vertex i ∈ C := mem_filter.mpr ⟨m,heavy⟩
    rcases e with a|a
    · exact mem_union_left _ (mem_image.mpr ⟨_,costly_i,by simp [a]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,costly_i,by simp [a]⟩)
  have total : (W ∪ Z).card ≤ 2*C.card := by
    rw [two_mul]
    exact (card_union_le W Z).trans (Nat.add_le_add card_image_le card_image_le)
  have price : C.card * N ≤ cap R k 2 D L * B.dates.card := by
    let P (I : V) (t : ℕ) :=
      I.w < t+1 ∧ t+1 < I.r ∧ axis col I.site = axis col (run B.c t).pos
    calc
      _ = ∑ _ ∈ C, N := by simp
      _ ≤ ∑ I ∈ C, (B.selectedLine col I).card :=
        sum_le_sum fun I h => (mem_filter.mp h).2
      _ ≤ ∑ I ∈ B.S, (B.selectedLine col I).card :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ I ∈ B.S, ∑ t ∈ B.dates, if P I t then 1 else (0 : ℕ) := by
        simp [sum_boole,selectedLine,lineDates,dates,P,filter_filter,and_comm]
      _ = ∑ t ∈ B.dates, (B.S.filter (fun I => P I t)).card := by
        rw [sum_comm]
        simp [sum_boole,P]
      _ ≤ ∑ _ ∈ B.dates, cap R k 2 D L := by
        refine sum_le_sum fun t _ => le_trans (card_le_card ?_)
          (B.cap_at t col (axis col (run B.c t).pos))
        intro I hi
        obtain ⟨m,l,r,e⟩ := mem_filter.mp hi
        exact mem_lineAt.mpr ⟨m,⟨by omega,by omega⟩,e⟩
      _ = _ := by simp [mul_comm]
  exact (Nat.mul_le_mul_right N (count.trans total)).trans (by
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left 2 price)

theorem Recording.heavy_count (B : Recording R k D L) (col : Bool) (N : ℕ) :
    (univ.filter (fun i : Fin B.T => B.root i (1,.heavy col N) = true)).card * N ≤
      2*cap R k 2 D L*B.T := by
  classical
  apply (B.selected_heavy_count col N).trans
  apply Nat.mul_le_mul_left
  exact (card_le_card (filter_subset _ _)).trans_eq (card_range B.T)

/-- The one-bit event at the root. -/
def bitEvent (u : Test) : Set Film := {x | x (1,u) = true}

theorem bit_clopen (u : Test) : IsClopen (bitEvent u) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (1,u))

private theorem freq_bound {t N K : ℕ} (r : Fin t → Film) (u : Test) (pos : 0 < t)
    (count : (univ.filter (fun i => r i (1,u) = true)).card * N ≤ K*t) :
    freq r (bitEvent u) * N ≤ (K : ℝ≥0∞) := by
  classical
  have eq : freq r (bitEvent u) =
      ((univ.filter (fun i => r i (1,u) = true)).card : ℝ≥0∞) / t := by
    apply congrArg (fun s : Finset (Fin t) => (s.card : ℝ≥0∞) / t)
    ext i
    simp [bitEvent]
  rw [eq,div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
  apply (ENNReal.div_le_iff (by exact_mod_cast pos.ne') (ENNReal.natCast_ne_top t)).mpr
  exact_mod_cast count

private theorem zero_of_all {v : ℝ≥0∞} {K : ℕ}
    (bound : ∀ N : ℕ, v * N ≤ (K : ℝ≥0∞)) : v = 0 := by
  by_contra ne
  have h : v * ⊤ ≤ (K : ℝ≥0∞) := by
    rw [← ENNReal.iSup_natCast,ENNReal.mul_iSup]
    exact iSup_le bound
  rw [ENNReal.mul_top ne] at h
  exact ENNReal.natCast_ne_top K (top_unique h)

variable {μ : Measure Film} {φ : ℕ → ℕ} {A : ℕ → Recording R k D L}

private theorem limit_bound (sparse : Sparse A) (mono : StrictMono φ)
    (lim : ∀ U, IsClopen U → Tendsto (fun j => freq (A (φ j)).root U) atTop (𝓝 (μ U)))
    (u : Test) {N K : ℕ}
    (count : ∀ᶠ n in atTop,
      (univ.filter (fun i : Fin (A n).T => (A n).root i (1,u) = true)).card * N ≤ K*(A n).T) :
    μ (bitEvent u) * N ≤ (K : ℝ≥0∞) := by
  refine le_of_tendsto (ENNReal.Tendsto.mul_const (lim _ (bit_clopen u))
    (Or.inr (ENNReal.natCast_ne_top N))) ?_
  filter_upwards [mono.tendsto_atTop.eventually count] with j hj
  exact freq_bound _ _ ((Nat.zero_le _).trans_lt (sparse _)) hj

theorem defect_null (sparse : Sparse A) (mono : StrictMono φ)
    (lim : ∀ U, IsClopen U → Tendsto (fun j => freq (A (φ j)).root U) atTop (𝓝 (μ U))) :
    μ (bitEvent .defect) = 0 := by
  apply zero_of_all (K:=1)
  intro N
  apply limit_bound sparse mono lim
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [one_mul,mul_comm]
  exact (Nat.mul_le_mul hn (A n).defects).trans (sparse n).le

theorem heavy_mass (sparse : Sparse A) (mono : StrictMono φ)
    (lim : ∀ U, IsClopen U → Tendsto (fun j => freq (A (φ j)).root U) atTop (𝓝 (μ U)))
    (col : Bool) (N : ℕ) :
    μ (bitEvent (.heavy col N)) * N ≤ ((2*cap R k 2 D L : ℕ) : ℝ≥0∞) :=
  limit_bound sparse mono lim _ (Eventually.of_forall fun n => (A n).heavy_count col N)

theorem heavy_null (sparse : Sparse A) (mono : StrictMono φ)
    (lim : ∀ U, IsClopen U → Tendsto (fun j => freq (A (φ j)).root U) atTop (𝓝 (μ U)))
    (col : Bool) : μ (⋂ N : ℕ, bitEvent (.heavy col N)) = 0 := by
  apply zero_of_all (K:=2*cap R k 2 D L)
  intro N
  exact (mul_le_mul_right' (measure_mono (μ:=μ) (Set.iInter_subset (fun m => bitEvent (.heavy col m)) N)) (N : ℝ≥0∞)).trans
    (heavy_mass sparse mono lim col N)

/-- Both estimates hold at once at every root reached by a generator
word. The bound depends on the sample, the word and the axis. -/
theorem ae_regular (sparse : Sparse A) (mono : StrictMono φ)
    (lim : ∀ U, IsClopen U → Tendsto (fun j => freq (A (φ j)).root U) atTop (𝓝 (μ U)))
    (pres : ∀ w, MeasurePreserving (shift w) μ μ) :
    ∀ᵐ x ∂μ, ∀ w, x (w,.defect) = false ∧ ∀ col, ∃ N, x (w,.heavy col N) = false := by
  have clean := measure_zero_iff_ae_nmem.mp (defect_null sparse mono lim)
  have bounds : ∀ᵐ x ∂μ, ∀ col, ∃ N, x (1,.heavy col N) = false := by
    apply ae_all_iff.mpr
    intro col
    filter_upwards [measure_zero_iff_ae_nmem.mp (heavy_null sparse mono lim col)] with x hx
    by_contra! all
    apply hx
    exact Set.mem_iInter.mpr (fun i => by simpa [bitEvent] using all i)
  apply ae_all_iff.mpr
  intro w
  filter_upwards [(pres w).quasiMeasurePreserving.ae (clean.and bounds)] with x h
  simpa [bitEvent,shift,rebase] using h

/-- Pick one date per approximation so that any finite family of tests
eventually agrees on the same date. The observation indices tend to infinity. -/
theorem replay_of_support {x : Film}
    (support : ∀ U, IsOpen U → x ∈ U → ∀ N : ℕ, ∃ n ≥ N, ∃ i, (A n).root i ∈ U)
    (good : ∀ w, x (w,.defect) = false ∧ ∀ col, ∃ N, x (w,.heavy col N) = false) :
    ∃ h : Replay A x, ∀ i, i ≤ h.n i := by
  letI : Nonempty Index := ⟨(1,.defect)⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Index
  let B (m : ℕ) : Set Film := ⋂ i ∈ range (m+1), {y | y (f i) = x (f i)}
  have op (m) : IsOpen (B m) := isOpen_biInter_finset fun i _ =>
    (isOpen_discrete ({x (f i)} : Set Bool)).preimage (show Continuous (fun y : Film => y (f i)) from continuous_apply _)
  have mem (m) : x ∈ B m := Set.mem_iInter₂.mpr (fun _ _ => rfl)
  have ex (m : ℕ) : ∃ n : ℕ, ∃ i, m ≤ n ∧ (A n).root i ∈ B m := by
    obtain ⟨n,l,i,b⟩ := support _ (op m) (mem m) m
    exact ⟨n,i,l,b⟩
  choose n r hr using ex
  have agrees (w t) : ∀ᶠ m in atTop, (A (n m)).root (r m) (w,t) = x (w,t) := by
    obtain ⟨i,e⟩ := hf (w,t)
    filter_upwards [eventually_ge_atTop i] with m l
    rw [← e]
    exact Set.mem_iInter₂.mp (hr m).2 i (mem_range.mpr (by omega))
  exact ⟨⟨n,r,agrees,fun w => (good w).1,fun w col _ => (good w).2 col⟩,fun i => (hr i).1⟩

/-- A sparse sequence admits a single shift-invariant probability law
supported on defect-free replayable samples with finite contact charges. -/
theorem stationary (A : ℕ → Recording R k D L) (h : Sparse A) :
    ∃ (μ : Measure Film) (φ : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono φ ∧
      (∀ w, MeasurePreserving (shift w) μ μ) ∧
      (∀ U, IsClopen U → Tendsto (fun i => freq (A (φ i)).root U) atTop (𝓝 (μ U))) ∧
      ∀ᵐ x ∂μ, ∃ h : Replay A x, ∀ i, i ≤ h.n i := by
  obtain ⟨μ,φ,prob,mono,pres,lim,support⟩ :=
    compact_law (T:=fun n => (A n).T) (fun n => (Nat.zero_le _).trans_lt (h n))
      (fun n => (A n).root) rebase rebase_cont (fun w n => (A n).move w)
      (fun w n i => (A n).action w i)
  refine ⟨μ,φ,prob,mono,pres,lim,?_⟩
  filter_upwards [support,ae_regular h mono lim pres] with x hx g
  exact replay_of_support hx g

end Langton.F63.B92

/-! ## B91Cap under an arbitrary line cap -/
namespace Langton.F63.B92.Replay
open Filter Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

private theorem future_time (j : ℕ) :
    ∀ᶠ i in atTop, h.time i (tick^j) = h.time i 1+j := by
  filter_upwards [h.ztime 1 (j : ℤ)] with i eq
  rw [zpow_natCast,one_mul] at eq
  omega

private theorem same_axis (col : Bool) (w : Word) (zero : axis col (pos x w) = 0) :
    ∀ᶠ i in atTop,
      h.vert i w ∈ (A (h.n i)).S ∧
      axis col (h.vert i w).site = axis col (h.state i 1).pos := by
  filter_upwards [h.at_vertex w,h.position w] with i v p
  refine ⟨v.1,?_⟩
  rw [← v.2,p]
  cases col <;> simp [axis] at zero ⊢ <;> exact zero

private theorem common_cut (col b : Bool) (N j : ℕ) (hj : j ≤ N)
    (zero : axis col (pos x (tick^j)) = 0) (cross : External x (tick^j) b) :
    ∀ᶠ i in atTop,
      h.vert i (tick^j) ∈ lineAt (A (h.n i)).S
        (if b then h.time i 1 else h.time i 1 + N + 1) col (axis col (h.state i 1).pos) ∧
      (if b then (h.vert i (tick^j)).r else (h.vert i (tick^j)).w) = h.time i 1+j+1 := by
  cases b
  · change Far x (tick^j) (tick^j*star) at cross
    filter_upwards [h.same_axis col _ zero,h.future_time j,h.outgoing _ cross,
      h.far_time _ _ cross (N+1)] with i v t endpoints far
    simp only [Bool.false_eq_true,ite_false,mem_lineAt,Live]
    exact ⟨⟨v.1,⟨by omega,by omega⟩,v.2⟩,by omega⟩
  · change Far x (tick^j*star) (tick^j) at cross
    filter_upwards [h.same_axis col _ zero,h.future_time j,h.incoming _ cross,
      h.far_time _ _ cross (N+1)] with i v t endpoints far
    simp only [ite_true,mem_lineAt,Live]
    exact ⟨⟨v.1,⟨by omega,by omega⟩,v.2⟩,by omega⟩

include h in
theorem columnCap : ColumnCap x (cap R k 2 D L) := by
  intro col b s marked
  let N := s.sup id
  have all := eventually_all.mpr (fun j : s =>
    h.common_cut col b N j.val (Finset.le_sup (f:=id) j.property)
      (marked j j.property).1 (marked j j.property).2)
  obtain ⟨i,good⟩ := all.exists
  refine le_trans ?_ ((A (h.n i)).cap_at
    (if b then h.time i 1 else h.time i 1+N+1) col (axis col (h.state i 1).pos))
  apply card_le_card_of_injOn (fun j => h.vert i (tick^j))
    (fun j hj => (good ⟨j,hj⟩).1)
  intro j hj m hm e
  have a := (good ⟨j,hj⟩).2
  have c := (good ⟨m,hm⟩).2
  change h.vert i (tick^j) = h.vert i (tick^m) at e
  rw [e] at a
  exact Nat.add_left_cancel (Nat.add_right_cancel (a.symm.trans c))

end Langton.F63.B92.Replay

/-! ## B91Isolated under an arbitrary line cap -/
namespace Langton.F63.B92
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

end Langton.F63.B92

/-! ## B91Calendar under an arbitrary line cap -/
namespace Langton.F63.B92
open MeasureTheory Filter
noncomputable section

open Langton.F63.B91 (back Cap)
open Langton.F63.B91.Calendar hiding travel_eq increment_eq back_eq cap_at
variable {μ : Measure Film} [IsFiniteMeasure μ]
namespace Calendar
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

/-- On a replay, the B91 increment is the actual change in coordinate. -/
theorem increment_eq (h : Replay A x) (col : Bool) (w : Word) :
    increment col (rebase w x) = axis col (pos x (w*tick)) - axis col (pos x w) := by
  have test (p : Point) : rebase w x (1,.atSite tick p) = true ↔
      vec (Replay.hd x (w*tick)) = p := by
    obtain ⟨i,a,b⟩ := ((h.position' w tick).and (h.query w tick p)).exists
    rwa [a,h.recenter,h.step_eq,add_sub_cancel_left] at b
  rw [h.step_eq]
  simp only [increment,test]
  cases col <;> cases Replay.hd x (w*tick) <;> simp [axis,vec]

theorem travel_eq (h : Replay A x) (col : Bool) (w : Word) (n : ℕ) :
    travel col (rebase w x) n = axis col (pos x (w*tick^n)) - axis col (pos x w) := by
  induction n with
  | zero => simp [travel]
  | succ n ih =>
    unfold travel at ih ⊢
    rw [Finset.sum_range_succ,ih,future,increment_eq h,pow_succ,← mul_assoc]
    omega

theorem back_eq (h : Replay A x) (col : Bool) (w : Word) (n : ℕ) :
    back (shift tick) (travel col) (rebase w x) n =
      axis col (pos x (w*(tick^n)⁻¹)) - axis col (pos x w) := by
  rw [back,past,travel_eq h,inv_mul_cancel_right]
  omega

theorem cap_at {K : ℕ} (h : Replay A x) (cap : ColumnCap x K) (col b : Bool) :
    Cap (shift tick) (travel col) {y | External y 1 b} K x := by
  intro s hits
  apply cap col b s
  intro i hi
  obtain ⟨zero,hit⟩ := hits i hi
  have eq := travel_eq h col 1 i
  rw [rebase_one,one_mul,h.pos_one,show axis col (0 : Point) = 0 by cases col <;> rfl] at eq
  have e := future x 1 i
  rw [rebase_one,one_mul] at e
  rw [e] at hit
  exact ⟨by omega,(external_mark _ _ _).mp hit⟩

end Calendar
open Calendar

variable {R k D L K : ℕ} {A : ℕ → Recording R k D L}

/-- At every external call both coordinates escape in opposite time
directions. Either sign is allowed for each coordinate. The only cap
assumption concerns one-sided dates at the original root coordinate. -/
theorem ae_escapes (pres : ∀ w, MeasurePreserving (shift w) μ μ)
    (rep : ∀ᵐ x ∂μ, Nonempty (Replay A x))
    (cap : ∀ᵐ x ∂μ, ColumnCap x K) : ∀ᵐ x ∂μ, Escapes x := by
  have ends (col b : Bool) := opposite_ends (shift tick) (pres tick)
    (external_meas 1 b) (travel_meas col) (travel_add col)
    (K:=K) (by
      filter_upwards [rep,cap] with x h hc
      exact cap_at h.some hc col b) (travel_unit col)
  unfold Escapes
  apply ae_all_iff.mpr
  intro w
  apply ae_all_iff.mpr
  intro b
  have both := ae_all_iff.mpr (fun col => (pres w).quasiMeasurePreserving.ae (ends col b))
  filter_upwards [rep,both] with x h hx
  intro event col
  let p := axis col (pos x w)
  let f := travel col (rebase w x)
  let g := back (shift tick) (travel col) (rebase w x)
  have ef : (fun i : ℕ => axis col (pos x (w*tick^i))) = fun i => f i + p := by
    funext i
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + p) (travel_eq h.some col w i).symm)
  have eg : (fun i : ℕ => axis col (pos x (w*(tick^i)⁻¹))) = fun i => g i + p := by
    funext i
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + p) (back_eq h.some col w i).symm)
  rw [ef,eg]
  rcases hx col ⟨0,.inl ((external_mark x w b).mpr event)⟩ with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨tendsto_atTop_add_const_right _ p u,tendsto_atBot_add_const_right _ p v⟩
  · exact .inr ⟨tendsto_atBot_add_const_right _ p u,tendsto_atTop_add_const_right _ p v⟩

end
end Langton.F63.B92

/-! ## B91Contact under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

/-- A finite line crossing cannot have all its line calls in
versions with both endpoints strictly inside the observation cuts. -/
private theorem cross_unpaired (B : Recording R k D L) {a b : ℕ} (ab : a ≤ b)
    (bt : b ≤ B.T) (col : Bool) (z : ℤ)
    (cross : LinePaint.separates z (axis col (run B.c a).pos) (axis col (run B.c b).pos))
    (all : ∀ t, a ≤ t → t < b → (axis col (run B.c t).pos) = z →
      ∃ I ∈ B.S, EndAt I t ∧ a < I.w ∧ I.r ≤ b) : False := by
  have shifted : run (run B.c a) (b-a) = run B.c b := by
    rw [←run_add,Nat.add_sub_of_le ab]
  obtain ⟨y,_,_,changed,_⟩ := LinePaint.two_paint_changes col z (run B.c a) (b-a)
    (by rw [shifted]; cases col <;> exact cross)
  rw [shifted] at changed
  let p := LinePaint.cell col y z
  have proj : axis col p = z := by cases col <;> rfl
  have used : ∃ t, a ≤ t ∧ t < b ∧ (run B.c t).pos = p := by
    by_contra! none
    exact changed (unchanged _ _ ab none)
  obtain ⟨t,l,r,e⟩ := used
  obtain ⟨u,au,ut,eu,first⟩ := first_in B.c a t l
  obtain ⟨v,tv,vb,ev,last⟩ := last_in B.c t (b-1) (by omega)
  rw [e] at eu ev
  obtain ⟨I,si,hit,lo,_⟩ := all u au (by omega) ((congrArg (axis col) eu).trans proj)
  obtain ⟨J,sj,pay,_,hi⟩ := all v (by omega) (by omega) ((congrArg (axis col) ev).trans proj)
  have vi := B.sound I si
  have vj := B.sound J sj
  have oi := vi.order
  have oj := vj.order
  obtain ⟨ip,_,erase⟩ := atCall vi (by omega) hit
  obtain ⟨jp,write,_⟩ := atCall vj (by omega) pay
  have start : read B.c u = false := by
    by_contra! bad
    have := erase (Bool.eq_true_of_not_eq_false bad)
    exact first (I.w-1) (by omega) (by omega)
      ((vi.writer _ (by omega)).1.trans ip.symm)
  have finish : read B.c v = true := by
    by_contra! bad
    have := write (Bool.eq_false_of_not_eq_true bad)
    exact last (J.r-1) (by omega) (by omega)
      ((vj.eraser _ (by omega) (by omega)).1.trans jp.symm)
  have initial := unchanged B.c _ au first
  have final := unchanged B.c _ (show v+1 ≤ b by omega)
    (fun i i₁ i₂ => last i (by omega) (by omega))
  unfold read at start finish
  rw [eu] at initial start
  rw [ev] at final finish
  apply changed
  change (run B.c b).board p = (run B.c a).board p
  rw [final,←initial,start]
  simp [run,step,ev,finish]

/-- Transience gives one finite window containing every contact. -/
private theorem crossing_window (esc : Escapes x) (w : Word) (b : Bool)
    (e : External x w b) (col : Bool) (z : ℤ) :
    ∃ N : ℕ,
      LinePaint.separates z (axis col (pos x (w*tick^(-(N:ℤ))))) (axis col (pos x (w*tick^(N:ℤ)))) ∧
      ∀ r : ℤ, (axis col (pos x (w*tick^r))) = z → -(N:ℤ) ≤ r ∧ r < N := by
  have sides : ∀ᶠ i : ℕ in atTop,
      LinePaint.separates z (axis col (pos x (w*tick^(-(i:ℤ))))) (axis col (pos x (w*tick^(i:ℤ)))) := by
    simp only [zpow_neg,zpow_natCast]
    rcases esc w b e col with ⟨fw,bw⟩|⟨fw,bw⟩
    · filter_upwards [fw.eventually (eventually_gt_atTop z),
        bw.eventually (eventually_lt_atBot z)] with i a d
      exact Or.inl ⟨d,a⟩
    · filter_upwards [fw.eventually (eventually_lt_atBot z),
        bw.eventually (eventually_gt_atTop z)] with i a d
      exact Or.inr ⟨a,d⟩
  obtain ⟨N,h⟩ := eventually_atTop.mp sides
  refine ⟨N,h N le_rfl,?_⟩
  intro r hit
  by_cases yes : -(N:ℤ) ≤ r ∧ r < N
  · exact yes
  have s := h r.natAbs (by omega)
  unfold LinePaint.separates at s
  rcases show r = -(r.natAbs:ℤ) ∨ r = r.natAbs by omega with eq|eq <;>
    rw [eq] at hit <;> omega


namespace Replay
variable (h : Replay A x)

private theorem internal_date (w : Word) (m : ℤ)
    (same : Same x (w*tick^m) (w*tick^m*star)) :
    ∃ r : ℤ, (pos x (w*tick^r)) = pos x (w*tick^m) ∧
      ∀ᶠ i in atTop, (h.time i (w*tick^m*star):ℤ) = h.time i w + r := by
  obtain ⟨z,lag⟩ := (h.same_iff _ _).mp same
  have date : ∀ᶠ i in atTop, (h.time i (w*tick^m*star):ℤ) = h.time i w + (m+z) := by
    filter_upwards [lag,h.ztime w m] with i a d
    omega
  refine ⟨m+z,?_,date⟩
  obtain ⟨i,⟨a,d⟩,g,p,q⟩ := ((date.and (h.ztime w (m+z))).and
    ((h.partner_site (w*tick^m)).and
      ((h.position (w*tick^m)).and (h.position (w*tick^(m+z)))))).exists
  have same_time : h.time i (w*tick^m*star) = h.time i (w*tick^(m+z)) := by omega
  have states : h.state i (w*tick^m*star) = h.state i (w*tick^(m+z)) := by
    unfold state; rw [same_time]
  rw [states,q,p] at g
  exact add_right_cancel g

private theorem line_endpoints (w : Word) (col : Bool) (z : ℤ) (m : ℤ) (N : ℕ)
    (span : ∀ r : ℤ, (axis col (pos x (w*tick^r))) = z → -(N:ℤ) ≤ r ∧ r < N)
    (none : ∀ v, Same x w v → axis col (pos x v) = z → Same x v (v*star)) :
    ∀ᶠ i in atTop, (h.time i (w*tick^m):ℤ) = h.time i w + m ∧
      (axis col (h.state i (w*tick^m)).pos) = (axis col (pos x (w*tick^m))) + axis col (h.state i 1).pos ∧
      ((axis col (pos x (w*tick^m))) = z →
        Has (A (h.n i)).S (h.time i (w*tick^m)) ∧
        (h.time i w:ℤ) - N ≤ h.time i (w*tick^m*star) ∧
        (h.time i (w*tick^m*star):ℤ) < h.time i w + N) := by
  have base := (h.ztime w m).and (h.position (w*tick^m))
  by_cases eq : (axis col (pos x (w*tick^m))) = z
  · have role := (h.same_iff w (w*tick^m)).mpr ⟨m,h.ztime w m⟩
    obtain ⟨r,site,date⟩ := h.internal_date w m (none _ role eq)
    have range := span r (by rw [site,eq])
    filter_upwards [base,h.good (w*tick^m),date] with i a g d
    exact ⟨a.1,by cases col <;> exact congrArg _ a.2,fun _ => ⟨g.1,by omega,by omega⟩⟩
  · filter_upwards [base] with i a
    exact ⟨a.1,by cases col <;> exact congrArg _ a.2,fun e => (eq e).elim⟩


include h in
/-- The same role supplies a genuine inter-role contact on every row and column.
All comparisons are checked on a single finite replay. -/
theorem contact_axis (esc : Escapes x) (w : Word) (b : Bool) (e : External x w b) (col : Bool) (z : ℤ) :
    ∃ v, Same x w v ∧ axis col (pos x v) = z ∧ ¬ Same x v (v*star) := by
  by_contra! none
  obtain ⟨N,cross,span⟩ := crossing_window esc w b e col z
  let W := Icc (-(N:ℤ)) N
  obtain ⟨i,ok⟩ := ((eventually_all_finset W).mpr
    (fun m _ => h.line_endpoints w col z m N span none)).exists
  obtain ⟨first,site₁,_⟩ := ok (-(N:ℤ)) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  obtain ⟨last,site₂,_⟩ := ok (N:ℤ) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  let a := h.time i (w*tick^(-(N:ℤ)))
  let d := h.time i (w*tick^(N:ℤ))
  have ab : a ≤ d := by unfold a d; omega
  have lim : d ≤ (A (h.n i)).T := (h.idx i _).isLt.le
  have straddle : LinePaint.separates (z + axis col (h.state i 1).pos)
      (axis col (h.state i (w*tick^(-(N:ℤ)))).pos) (axis col (h.state i (w*tick^(N:ℤ))).pos) := by
    unfold LinePaint.separates at cross ⊢
    omega
  apply cross_unpaired (A (h.n i)) ab lim col _ straddle
  intro t l r incol
  unfold a at l
  unfold d at r
  let m := (t:ℤ) - h.time i w
  obtain ⟨date,site,paired⟩ := ok m (mem_Icc.mpr ⟨by unfold m;omega,by unfold m;omega⟩)
  have matchDate : t = h.time i (w*tick^m) := by unfold m at date ⊢; omega
  have hit : (axis col (pos x (w*tick^m))) = z := by
    rw [matchDate] at incol
    change (axis col (h.state i (w*tick^m)).pos) = _ at incol
    omega
  obtain ⟨seen,lo,hi⟩ := paired hit
  have ends := (A (h.n i)).ends (h.idx i (w*tick^m)) seen
  rw [← h.star_time] at ends
  obtain ⟨mem,ev⟩ := (A (h.n i)).chosen _ seen
  rw [matchDate]
  refine ⟨_,mem,ev,?_⟩
  unfold a d
  unfold time at *
  dsimp only at ends
  omega

include h in
theorem contact (esc : Escapes x) (w : Word) (b : Bool) (e : External x w b) (z : ℤ) :
    ∃ v, Same x w v ∧ (pos x v).1 = z ∧ ¬ Same x v (v*star) :=
  h.contact_axis esc w b e true z

end Replay
end Langton.F63.B92

/-! ## B91Local under an arbitrary line cap -/
namespace Langton.F63.B92.Replay
open Filter Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

include h

/-- In one sufficiently late observation we see all the distinct dates
strictly between the two endpoints, contradicting the false heavy bit. -/
theorem fewer_contacts {w : Word} (out : Far x w (w*star))
    {N : ℕ} (light : x (w,.heavy true N) = false)
    (f : Fin N → Word)
    (inside : ∀ j, Far x w (f j) ∧ Far x (f j) (w*star) ∧ (pos x (f j)).1 = (pos x w).1)
    (apart : ∀ a b, a ≠ b → Far x (f a) (f b) ∨ Far x (f b) (f a)) : False := by
  classical
  have occurrence (j : Fin N) : ∀ᶠ i in atTop,
      h.time i (f j) ∈ (A (h.n i)).selectedLine true (h.vert i w) := by
    obtain ⟨early,late,col⟩ := inside j
    filter_upwards [h.far_time _ _ early 1,h.far_time _ _ late 1,h.outgoing _ out,
      h.position (f j),h.position w,h.at_vertex w,h.good (f j)] with i p q edge a b v active
    refine mem_filter.mpr ⟨?_, active.1⟩
    refine mem_filter.mpr ⟨mem_range.mpr (h.idx i (f j)).isLt,by omega,by omega,?_⟩
    change (h.vert i w).site.1 = (h.state i (f j)).pos.1
    rw [← v.2,a,b,Prod.fst_add,Prod.fst_add,col]
  have different (a b : Fin N) : ∀ᶠ i in atTop,
      h.time i (f a) = h.time i (f b) → a = b := by
    by_cases e : a = b
    · exact Eventually.of_forall (fun _ _ => e)
    rcases apart a b e with ab|ba
    · filter_upwards [h.far_time _ _ ab 1] with i lt
      omega
    · filter_upwards [h.far_time _ _ ba 1] with i lt
      omega
  have all := eventually_all.mpr (fun a => eventually_all.mpr (different a))
  obtain ⟨i,seen,inj,bit⟩ := ((eventually_all.mpr occurrence).and
    (all.and (h.agrees w (.heavy true N)))).exists
  have small : ((A (h.n i)).selectedLine true (h.vert i w)).card < N := by
    rw [light] at bit
    simpa [Recording.root,Recording.asks,vert,idx] using bit
  have count := card_le_card_of_injOn (s:=univ) (fun j => h.time i (f j))
    (fun j _ => seen j) (fun a _ b _ => inj a b)
  rw [card_univ,Fintype.card_fin] at count
  exact not_le_of_gt small count

variable (contact : ∀ w z, ∃ v, Same x w v ∧ (pos x v).1 = z)
include contact

/-- Pick one same-column date in each intervening role. -/
theorem finite_between (w : Word) (out : h.role w < h.role (w*star)) :
    (Set.Ioo (h.role w) (h.role (w*star))).Finite := by
  classical
  have edge := (h.less _ _).mp out
  obtain ⟨N,light⟩ := h.bounded w true (h.white w edge)
  by_contra infinite
  let g := Set.Infinite.natEmbedding _ infinite
  have ex (i : Fin N) : ∃ v, h.role v = (g i).val ∧ (pos x v).1 = (pos x w).1 := by
    obtain ⟨u,hu⟩ := h.surj (g i).val
    obtain ⟨v,same,col⟩ := contact u (pos x w).1
    exact ⟨v,((h.same u v).mpr same).symm.trans hu,col⟩
  choose f spec using ex
  apply h.fewer_contacts edge light f
  · intro i
    rw [← h.less,← h.less,(spec i).1]
    exact ⟨(g i).property.1,(g i).property.2,(spec i).2⟩
  · intro a b ne
    rw [← h.less,← h.less,(spec a).1,(spec b).1]
    exact lt_or_gt_of_ne (fun eq => ne (Fin.ext (g.injective (Subtype.ext eq))))

private theorem finite_star_forward (w : Word) (out : h.role w < h.role (w*star)) :
    (Set.Icc (h.role w) (h.role (w*star))).Finite := by
  have mid := h.finite_between contact w out
  refine ((mid.insert (h.role (w*star))).insert (h.role w)).subset ?_
  rintro t ⟨l,r⟩
  rcases l.eq_or_lt with a|a
  · exact Or.inl a.symm
  rcases r.eq_or_lt with b|b
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr ⟨a,b⟩)

theorem finite_star (w : Word) : (Set.uIcc (h.role w) (h.role (w*star))).Finite := by
  rcases lt_trichotomy (h.role w) (h.role (w*star)) with lt|eq|gt
  · rw [Set.uIcc_of_le lt.le]
    exact h.finite_star_forward contact w lt
  · rw [eq,Set.uIcc_self]
    exact Set.finite_singleton _
  · rw [Set.uIcc_comm,Set.uIcc_of_le gt.le]
    have turn := h.finite_star_forward contact (w*star) (by rw [h.double]; exact gt)
    rwa [h.double] at turn

/-- A finite path of generator words covers the entire interval between
its endpoints by the union of the intervals of its successive steps. -/
private theorem finite_walk (v : Word) : ∀ u,
    (Set.uIcc (h.role u) (h.role (u*v))).Finite := by
  induction v using FreeGroup.induction_on with
  | C1 =>
    intro u
    simp
  | Cp b =>
    intro u
    cases b
    · change (Set.uIcc (h.role u) (h.role (u*tick))).Finite
      have eq : h.role (u*tick) = h.role u := by simpa using h.zrole u 1
      simp [eq]
    · exact h.finite_star contact u
  | Ci b ih =>
    intro u
    have back := ih (u*(pure b : Word)⁻¹)
    rw [Set.uIcc_comm] at back
    simpa only [inv_mul_cancel_right] using back
  | Cm v w left right =>
    intro u
    rw [← mul_assoc]
    exact ((left u).union (right (u*v))).subset Set.uIcc_subset_uIcc_union_uIcc

theorem local_finite (u v : Word) : (Set.Icc (h.role u) (h.role v)).Finite := by
  have line := h.finite_walk contact (u⁻¹*v) u
  rw [mul_inv_cancel_left] at line
  exact line.subset Set.Icc_subset_uIcc

theorem finite_Icc (a b : h.Role) : (Set.Icc a b).Finite := by
  obtain ⟨u,rfl⟩ := h.surj a
  obtain ⟨v,rfl⟩ := h.surj b
  exact h.local_finite contact u v

end Langton.F63.B92.Replay

/-! ## B91Span under an arbitrary line cap -/
namespace Langton.F63.B92.Replay
open Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
variable (h : Replay A x) [LocallyFiniteOrder h.Role]

theorem span_count (u v : Word) (m : ℕ) :
    Span x u v m ↔ m ≤ (Ioo (h.role u) (h.role v)).card := by
  let S := Ioo (h.role u) (h.role v)
  constructor
  · rintro ⟨f,p⟩
    have inj : Function.Injective (fun i => h.role (f i)) := by
      intro i j eq
      exact by_contra fun ne => (p i).2.2 j ne ((h.same _ _).mp eq)
    have sub : univ.image (fun i => h.role (f i)) ⊆ S := by
      intro a mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact mem_Ioo.mpr ⟨(h.less _ _).mpr (p i).1,(h.less _ _).mpr (p i).2.1⟩
    have := card_le_card sub
    rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at this
  · intro size
    let d (i : Fin m) : Fin S.card := ⟨i,lt_of_lt_of_le i.isLt size⟩
    let g := S.orderEmbOfFin rfl
    choose rep witness using h.surj
    refine ⟨fun i => rep (g (d i)),?_⟩
    intro i
    have mem : g (d i) ∈ S := S.orderEmbOfFin_mem rfl _
    obtain ⟨l,r⟩ := mem_Ioo.mp mem
    rw [←h.less,←h.less,witness]
    refine ⟨l,r,?_⟩
    intro j ne eq
    have same := (h.same _ _).mpr eq
    rw [witness,witness] at same
    exact ne (Fin.ext (congrArg (Fin.val (n:=S.card)) (g.injective same)))

private theorem grow_right {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    {a b d : α} (ab : a < b) (bd : b < d) : (Ioo a b).card < (Ioo a d).card := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨l,r⟩ := mem_Ioo.mp hz
    exact mem_Ioo.mpr ⟨l,r.trans bd⟩
  · intro sub
    exact lt_irrefl b (mem_Ioo.mp (sub (mem_Ioo.mpr ⟨ab,bd⟩))).2

private theorem grow_left {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    {a b d : α} (ab : a < b) (bd : b < d) : (Ioo b d).card < (Ioo a d).card := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨l,r⟩ := mem_Ioo.mp hz
    exact mem_Ioo.mpr ⟨ab.trans l,r⟩
  · intro sub
    exact lt_irrefl b (mem_Ioo.mp (sub (mem_Ioo.mpr ⟨ab,bd⟩))).1

include h in
private theorem exact_mark (w : Word) (ne : h.role w ≠ h.role (w*star))
    (j : ℕ) (rank : x (w,.rank j) = true) :
    ∃ b m, SpanMark x w b j m := by
  rcases lt_or_gt_of_ne ne with a|a
  · refine ⟨false,(Ioo (h.role w) (h.role (w*star))).card,?_⟩
    simp [SpanMark,External,Bool.false_eq_true,ite_false,h.span_count,
      (h.less _ _).mp a,rank]
  · refine ⟨true,(Ioo (h.role (w*star)) (h.role w)).card,?_⟩
    simp [SpanMark,External,ite_true,h.span_count,(h.less _ _).mp a,rank]


private theorem same_mark {w v : Word} (eq : h.role v = h.role w)
    {b : Bool} {j m : ℕ} (first : SpanMark x w b j m) (second : SpanMark x v b j m) :
    h.role (v*star) = h.role (w*star) := by
  cases b
  · simp only [SpanMark,External,Bool.false_eq_true,ite_false,h.span_count,←h.less,eq]
      at first second
    rcases lt_trichotomy (h.role (v*star)) (h.role (w*star)) with lt|e|gt
    · have := grow_right second.1 lt
      omega
    · exact e
    · have := grow_right first.1 gt
      omega
  · simp only [SpanMark,External,ite_true,h.span_count,←h.less,eq] at first second
    rcases lt_trichotomy (h.role (v*star)) (h.role (w*star)) with lt|e|gt
    · have := grow_left lt first.1
      omega
    · exact e
    · have := grow_left gt second.1
      omega

/-- A contact recurs with its actual partner role and rank, arbitrarily
far both before and after its date in this calendar. -/
theorem repeat_rank (recurs : Recurs x) (w : Word) (ne : h.role w ≠ h.role (w*star))
    (j : ℕ) (rank : x (w,.rank j) = true) (N : ℕ) :
    (∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star) ∧
      x (w*tick^i,.rank j) = true) ∧
    (∃ i : ℕ, N ≤ i ∧ h.role (w*(tick^i)⁻¹*star) = h.role (w*star) ∧
      x (w*(tick^i)⁻¹,.rank j) = true) := by
  obtain ⟨b,m,mark⟩ := h.exact_mark w ne j rank
  obtain ⟨⟨i,hi,u⟩,⟨l,hl,v⟩⟩ := recurs w b j m mark N
  exact ⟨⟨i,hi,h.same_mark (h.nrole w i) mark u,u.2.1⟩,
    ⟨l,hl,h.same_mark (h.prole w l) mark v,v.2.1⟩⟩

end Langton.F63.B92.Replay

/-! ## B91Cross under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)


def Before (h : Replay A x) (u v : Word) := ∀ᶠ i in atTop, h.time i u < h.time i v

theorem before {u v : Word} (e : h.role u < h.role v) : h.Before u v :=
  h.far_time _ _ ((h.less _ _).mp e) 1

include h
theorem rank_star (w : Word) (j : ℕ) (r : x (w,.rank j) = true) :
    x (w*star,.rank j) = true := by
  obtain ⟨i,a,b,c⟩ := ((h.good w).and ((h.rank w r).and
    (h.agrees (w*star) (.rank j)))).exists
  rw [← c]
  simp only [Recording.root,Recording.asks,decide_eq_true_eq]
  change (A (h.n i)).ρ ((A (h.n i)).vertex (h.idx i (w*star))) = j
  rw [h.star_time,((A (h.n i)).partner_spec _ a.1).2]
  exact b

theorem cross {u v : Word} {j l : ℕ} (r : x (u,.rank j) = true) (s : x (v,.rank l) = true)
    (p : h.role u < h.role (u*star)) (q : h.role v < h.role (v*star))
    (a : h.Before u v) (b : h.Before v (u*star)) (c : h.Before (u*star) (v*star))
    (d : R < ((pos x u).1 - (pos x v).1).natAbs) : j < l := by
  have test : ∀ᶠ i in atTop, Arrow R (h.vert i u) (h.vert i v) := by
    filter_upwards [h.outgoing u ((h.less _ _).mp p),h.outgoing v ((h.less _ _).mp q),
        h.site_diff u v,a,b,c] with i e f g a' b' c'
    have dx := congrArg Prod.fst g
    simp only [Prod.fst_sub] at dx
    unfold Arrow
    omega
  obtain ⟨i,g,t,z,m,n⟩ := (test.and ((h.rank u r).and ((h.rank v s).and
    ((h.at_vertex u).and (h.at_vertex v))))).exists
  rw [← t,← z]
  exact (A (h.n i)).ranked.2 _ m.1 _ n.1 g

theorem separate (esc : Escapes x) (w : Word) (ne : h.role w ≠ h.role (w*star))
    (z : ℤ) : ∀ᶠ i : ℕ in atTop,
      R < (z - (pos x (w*tick^i)).1).natAbs ∧ R < (z - (pos x (w*(tick^i)⁻¹)).1).natAbs := by
  have ext : ∃ b, External x w b := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact ⟨false,(h.less _ _).mp e⟩
    · exact ⟨true,(h.less _ _).mp e⟩
  obtain ⟨b,e⟩ := ext
  rcases esc w b e true with ⟨f,g⟩|⟨f,g⟩
  · filter_upwards [f.eventually (eventually_ge_atTop (z+R+1)),
        g.eventually (eventually_le_atBot (z-R-1))] with i p q
    simp only [axis,ite_true] at p q
    omega
  · filter_upwards [g.eventually (eventually_ge_atTop (z+R+1)),
        f.eventually (eventually_le_atBot (z-R-1))] with i p q
    simp only [axis,ite_true] at p q
    omega

theorem time_margin (w u : Word) (e : h.role w = h.role u) :
    ∀ᶠ n : ℕ in atTop, h.Before u (w*tick^n) ∧ h.Before (w*(tick^n)⁻¹) u := by
  obtain ⟨z,t⟩ := (h.same_iff _ _).mp ((h.same _ _).mp e)
  filter_upwards [eventually_ge_atTop (z.natAbs+1)] with n b
  have f := h.ztime w n
  have g := h.ztime w (-(n:ℤ))
  rw [zpow_natCast] at f
  rw [zpow_neg,zpow_natCast] at g
  constructor <;> unfold Before <;> filter_upwards [t,f,g] with i a c d <;> omega

end Replay
end
end Langton.F63.B92

/-! ## B91Degree under an arbitrary line cap -/
namespace Langton.F63.B92.Replay

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

/-- A priority comparison of two distinct families includes the cases
of a shared source, a shared target and a shared intermediate role. -/
def Priority :=
  ∀ u v : Word, ∀ j l : ℕ, x (u,.rank j) = true → x (v,.rank l) = true →
    h.role u ≤ h.role v → h.role v ≤ h.role (u*star) →
    h.role (u*star) ≤ h.role (v*star) → h.role u < h.role (u*star) →
    h.role v < h.role (v*star) →
    (h.role u < h.role v ∨ h.role (u*star) < h.role (v*star)) → j < l

private def Link (a b : h.Role) : Prop :=
  a < b ∧ ∃ w, h.role w = a ∧ h.role (w*star) = b

/-- Choose a representative at the earlier endpoint of each family.
The priority hypothesis applies to any such choice. -/
private theorem priorities (p : h.Priority) :
    ∃ q : h.Role → h.Role → ℕ, (∀ a b, h.Link a b → q a b < k) ∧
      ∀ a b u v, h.Link a b → h.Link u v → a ≤ u → u ≤ b → b ≤ v →
        (a < u ∨ b < v) → q a b < q u v := by
  classical
  have ex (a b : h.Role) : ∃ j, h.Link a b →
      j < k ∧ ∃ w, h.role w = a ∧ h.role (w*star) = b ∧ x (w,.rank j) = true := by
    by_cases e : h.Link a b
    · obtain ⟨w,l,r⟩ := e.2
      obtain ⟨j,lt,rank⟩ := h.rank_exists w
      exact ⟨j,fun _ => ⟨lt,w,l,r,rank⟩⟩
    · exact ⟨0,fun e' => (e e').elim⟩
  choose q spec using ex
  refine ⟨q,fun a b e => (spec a b e).1,?_⟩
  intro a b u v e g au ub bv strict
  obtain ⟨i,ri,si,rank⟩ := (spec a b e).2
  obtain ⟨j,rj,sj,rank'⟩ := (spec u v g).2
  apply p i j _ _ rank rank' <;> simp only [ri,si,rj,sj]
  · exact au
  · exact ub
  · exact bv
  · exact e.1
  · exact g.1
  · exact strict

/-- For the neighbors of a fixed role, read the family rank at the
earlier endpoint. The resulting map is strictly increasing, including
when one family arrives and the other leaves. -/
private theorem finite_neighbors (p : h.Priority) (a : h.Role) :
    {b | h.Link a b ∨ h.Link b a}.Finite := by
  obtain ⟨q,small,pr⟩ := h.priorities p
  let S := {b | h.Link a b ∨ h.Link b a}
  let r (b : h.Role) := q (min a b) (max a b)
  have edge (b) (hb : b ∈ S) : h.Link (min a b) (max a b) := by
    rcases hb with e|e
    · rwa [min_eq_left e.1.le,max_eq_right e.1.le]
    · rwa [min_eq_right e.1.le,max_eq_left e.1.le]
  have mono : StrictMonoOn r S := by
    intro b hb d hd bd
    apply pr _ _ _ _ (edge b hb) (edge d hd)
      (min_le_min_left a bd.le) ((min_le_left _ _).trans (le_max_left _ _))
      (max_le_max_left a bd.le)
    rcases lt_or_ge b a with ba|ab
    · left
      rw [min_eq_right ba.le]
      exact lt_min ba bd
    · right
      rw [max_eq_right ab]
      exact bd.trans_le (le_max_right _ _)
  let f (b : S) : Fin k := ⟨r b,small _ _ (edge b b.property)⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f (fun u v eq =>
    Subtype.ext (mono.injOn u.property v.property (congrArg Fin.val eq))))

/-- Partners of all calls of one given role lie in a bounded interval.
No common bound over the different roles is needed. -/
theorem degree (p : h.Priority) (ref : h.Role) :
    ∃ l r, ∀ i, h.role i = ref → l ≤ h.role (i*star) ∧ h.role (i*star) ≤ r := by
  haveI : Nonempty h.Role := ⟨ref⟩
  have fin := (h.finite_neighbors p ref).insert ref
  obtain ⟨l,lo⟩ := fin.bddBelow
  obtain ⟨r,hi⟩ := fin.bddAbove
  refine ⟨l,r,?_⟩
  intro i eq
  have mem : h.role (i*star) ∈ insert ref {b | h.Link ref b ∨ h.Link b ref} := by
    rcases lt_trichotomy ref (h.role (i*star)) with lt|e|gt
    · exact Or.inr (Or.inl ⟨lt,i,eq,rfl⟩)
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr ⟨gt,i*star,rfl,(h.double i).trans eq⟩)
  exact ⟨lo mem,hi mem⟩

/-- Apply the finite closed interval theorem to any selected subfamily
that does not extend across a given span. -/
theorem cover [LocallyFiniteOrder h.Role] (p : h.Priority) : QuadCover h.calls h.role := by
  intro E edges blocked t
  have sub (a b) (e : E a b) : h.Link a b := edges a b e
  obtain ⟨q,small,pr⟩ := h.priorities p
  apply finite_closed (E:=E) (q:=q) (k:=k) _ _ _ blocked t
  · intro a
    exact (h.finite_neighbors p a).subset (fun b e => Or.imp (sub a b) (sub b a) e)
  · exact fun a b e => ⟨(sub a b e).1,small _ _ (sub a b e)⟩
  · exact fun a b u v e g au ub bv =>
      pr _ _ _ _ (sub a b e) (sub u v g) au.le ub bv.le (Or.inl au)

end Langton.F63.B92.Replay

/-! ## B91Priority under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)

variable [LocallyFiniteOrder h.Role]
include h

theorem again (esc : Escapes x) (recurs : Recurs x) (w u : Word)
    (ne : h.role w ≠ h.role (w*star)) (j : ℕ) (r : x (w,.rank j) = true) (z : ℤ) :
    ∃ v, h.role v = h.role w ∧ h.role (v*star) = h.role (w*star) ∧
      x (v,.rank j) = true ∧ R < (z - (pos x v).1).natAbs ∧
      (h.role u = h.role w → h.Before u v) := by
  have margin : ∀ᶠ n : ℕ in atTop, h.role u = h.role w → h.Before u (w*tick^n) := by
    by_cases e : h.role u = h.role w
    · exact (h.time_margin w u e.symm).mono fun _ a _ => a.1
    · exact Eventually.of_forall fun _ a => (e a).elim
  obtain ⟨N,b⟩ := eventually_atTop.1 ((h.separate esc w ne z).and margin)
  obtain ⟨i,le,m,p⟩ := (h.repeat_rank recurs w ne j r N).1
  exact ⟨_,h.nrole w i,m,p,(b i le).1.1,(b i le).2⟩

theorem earlier (esc : Escapes x) (recurs : Recurs x) (w u : Word)
    (ne : h.role w ≠ h.role (w*star)) (j : ℕ) (r : x (w,.rank j) = true) (z : ℤ)
    (le : h.role w ≤ h.role u) :
    ∃ v, h.role v = h.role w ∧ h.role (v*star) = h.role (w*star) ∧
      x (v,.rank j) = true ∧ R < (z - (pos x v).1).natAbs ∧ h.Before v u := by
  have margin : ∀ᶠ n : ℕ in atTop, h.Before (w*(tick^n)⁻¹) u := by
    rcases le.eq_or_lt with e|lt
    · exact (h.time_margin w u e).mono fun _ a => a.2
    · exact Eventually.of_forall fun _ => h.before (by rwa [h.prole])
  obtain ⟨N,b⟩ := eventually_atTop.1 ((h.separate esc w ne z).and margin)
  obtain ⟨i,c,m,p⟩ := (h.repeat_rank recurs w ne j r N).2
  exact ⟨_,h.prole w i,m,p,(b i c).1.2,(b i c).2⟩

theorem priority (esc : Escapes x) (recurs : Recurs x) : h.Priority := by
  intro u v j l r s a b c p q diff
  rcases a.eq_or_lt with a|a
  · have d := diff.resolve_left (not_lt.mpr a.ge)
    obtain ⟨w,e,f,t,far,before⟩ := h.again esc recurs v u q.ne l s (pos x u).1
    exact h.cross r t p (by rwa [e,f]) (before a)
      (h.before (by rw [e,← a];exact p)) (h.before (by rwa [f])) far
  rcases c.eq_or_lt with c|c
  · have ne : h.role (v*star) ≠ h.role (v*star*star) := by rw [h.double];exact q.ne'
    obtain ⟨w,e,f,t,far,before⟩ := h.again esc recurs (v*star) (u*star) ne l
      (h.rank_star v l s) (pos x u).1
    rw [h.double] at f
    have last : h.Before (u*star) (w*star*star) := by
      unfold Before
      simpa only [h.twice] using (show ∀ᶠ i in atTop, h.time i (u*star) < h.time i w from before c)
    exact h.cross r (h.rank_star w l t) p (by rwa [h.double,e,f])
      (h.before (by rwa [f])) (h.before (by rw [f,c];exact q)) last
      (by rwa [h.mate_pos])
  · obtain ⟨w,e,f,t,far,before⟩ := h.earlier esc recurs v (u*star) q.ne l s (pos x u).1 b
    exact h.cross r t p (by rwa [e,f]) (h.before (by rwa [e])) before
      (h.before (by rwa [f])) far

end Replay
end
end Langton.F63.B92

/-! ## B91Sign under an arbitrary line cap -/
namespace Langton.F63.B92.Replay
open Filter
noncomputable section

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

/-- Include the antipodal quadrant so that the argument works even
if the repeated contacts all occur at negative x. -/
private def Corners (b X Y : ℤ) (p : Point) : Prop :=
  (X ≤ p.1 ∧ Y ≤ b*p.2) ∨ (p.1 ≤ -X ∧ b*p.2 ≤ -Y)

private theorem orientation (u v : ℕ → ℤ)
    (esc : (Tendsto u atTop atTop ∧ Tendsto v atTop atBot) ∨
           (Tendsto u atTop atBot ∧ Tendsto v atTop atTop)) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      ∀ B : ℤ, ∀ᶠ i in atTop, B < d*u i ∧ d*v i < -B := by
  rcases esc with ⟨f,g⟩ | ⟨f,g⟩
  · refine ⟨1,Or.inl rfl,fun B => ?_⟩
    filter_upwards [f.eventually (eventually_gt_atTop B),g.eventually (eventually_lt_atBot (-B))]
      with i hi hj
    omega
  · refine ⟨-1,Or.inr rfl,fun B => ?_⟩
    filter_upwards [f.eventually (eventually_lt_atBot (-B)),g.eventually (eventually_gt_atTop B)]
      with i hi hj
    omega

private theorem avoids (esc : Escapes x) (w : Word) (b : Bool) (mark : External x w b) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ X Y : ℤ, ∀ᶠ i : ℕ in atTop,
      ¬ Corners d X Y (pos x (w*tick^i)) ∧ ¬ Corners d X Y (pos x (w*(tick^i)⁻¹)) := by
  obtain ⟨p,hp,hor⟩ := orientation _ _ (esc w b mark true)
  obtain ⟨q,hq,ver⟩ := orientation _ _ (esc w b mark false)
  refine ⟨-(p*q),by rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> decide,?_⟩
  intro X Y
  filter_upwards [hor X.natAbs,ver Y.natAbs] with i u v
  simp only [axis,ite_true,Bool.false_eq_true,ite_false] at u v
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    simp only [Corners,one_mul,neg_mul,neg_neg] <;> omega

variable (h : Replay A x)

private def BoundedCorners (r : h.Role) (b : ℤ) : Prop :=
  ∀ X Y : ℤ, ∃ H : ℤ, ∀ i, h.role i = r → Corners b X Y (pos x i) →
    ((pos x i).1.natAbs : ℤ) + (pos x i).2.natAbs ≤ H

private theorem role_sign (esc : Escapes x) (r : h.Role)
    (mark : ∃ w b, h.role w = r ∧ External x w b) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ h.BoundedCorners r d := by
  obtain ⟨w,b,rfl,ext⟩ := mark
  obtain ⟨d,hd,clear⟩ := avoids esc w b ext
  refine ⟨d,hd,?_⟩
  intro X Y
  obtain ⟨N,outside⟩ := eventually_atTop.mp (clear X Y)
  let window := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let size (z : ℤ) := (pos x (w*tick^z)).1.natAbs + (pos x (w*tick^z)).2.natAbs
  refine ⟨↑(window.sup size),?_⟩
  intro i eq hit
  obtain ⟨z,e⟩ := h.role_pos w i eq.symm
  rw [e] at hit ⊢
  have mem : z ∈ window := by
    apply Finset.mem_Icc.mpr
    by_contra no
    obtain ⟨p,q⟩ := outside z.natAbs (by omega)
    rcases show z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ) by omega with a|a
    · rw [a,zpow_natCast] at hit
      exact p hit
    · rw [a,zpow_neg,zpow_natCast] at hit
      exact q hit
  have le := Finset.le_sup (f:=size) mem
  change (pos x (w*tick^z)).1.natAbs + (pos x (w*tick^z)).2.natAbs ≤ _ at le
  omega

/-- A shared contact arbitrarily far in either horizontal direction fixes
the same choice of sign on both incident roles. -/
private theorem sync (esc : Escapes x) (d : h.Role → ℤ)
    (sign : ∀ r, d r = 1 ∨ d r = -1) (bd : ∀ r, h.BoundedCorners r (d r))
    (repeatEdge : ∀ w, h.role w ≠ h.role (w*star) → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star))
    (w : Word) : d (h.role (w*star)) = d (h.role w) := by
  by_cases same : h.role w = h.role (w*star)
  · rw [same]
  obtain ⟨b,ext⟩ : ∃ b, External x w b := by
    rcases lt_or_gt_of_ne same with lt|gt
    · exact ⟨false,(h.less _ _).mp lt⟩
    · exact ⟨true,(h.less _ _).mp gt⟩
  obtain ⟨L,left⟩ := bd (h.role w) 0 0
  obtain ⟨M,right⟩ := bd (h.role (w*star)) 0 0
  obtain ⟨p,sgn,far⟩ := orientation _ _ (esc w b ext true)
  obtain ⟨N,big⟩ := eventually_atTop.mp (far (max L M))
  obtain ⟨i,le,link⟩ := repeatEdge w same N
  let u := w*tick^i
  have away : max L M < ((pos x u).1.natAbs : ℤ) := by
    have step : max L M < p*(pos x u).1 := (big i le).1
    rcases sgn with rfl|rfl <;> omega
  have a := left u (h.nrole w i)
  have b := right (u*star) link
  rw [h.mate_pos] at b
  apply Classical.byContradiction
  intro ne
  have opposite : d (h.role (w*star)) = -d (h.role w) := by
    have := sign (h.role w)
    have := sign (h.role (w*star))
    omega
  have choice : Corners (d (h.role w)) 0 0 (pos x u) ∨
      Corners (d (h.role (w*star))) 0 0 (pos x u) := by
    unfold Corners
    rw [opposite,neg_mul]
    omega
  rcases choice with q|q
  · have := a q
    omega
  · have := b q
    omega

/-- Every role has only bounded height in the same family of quadrants.
This needs recurrence of each actual incident family only on one side. -/
theorem common_sign (esc : Escapes x) (marks : ∀ r : h.Role, ∃ w b, h.role w = r ∧ External x w b)
    (repeatEdge : ∀ w, h.role w ≠ h.role (w*star) → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star)) :
    ∃ b : ℤ, (b = 1 ∨ b = -1) ∧ ∀ (r : h.Role) (X Y : ℤ), ∃ H : ℤ, ∀ i,
      h.role i = r → X ≤ (pos x i).1 → Y ≤ b*(pos x i).2 →
      (pos x i).1 + b*(pos x i).2 ≤ H := by
  choose d sign bd using fun r => h.role_sign esc r (marks r)
  have stable (v : Word) : ∀ u, d (h.role (u*v)) = d (h.role u) := by
    induction v using FreeGroup.induction_on with
    | C1 => simp
    | Cp b =>
      intro u
      cases b
      · simpa [tick] using congrArg d (h.nrole u 1)
      · exact h.sync esc d sign bd repeatEdge u
    | Ci b ih =>
      intro u
      have saved := ih (u*(FreeGroup.of b)⁻¹)
      change d (h.role (u*(FreeGroup.of b)⁻¹*FreeGroup.of b)) = _ at saved
      rw [inv_mul_cancel_right] at saved
      exact saved.symm
    | Cm v w a b =>
      intro u
      rw [← mul_assoc,b,a]
  refine ⟨d (h.role 1),sign _,?_⟩
  intro r X Y
  obtain ⟨u,rfl⟩ := h.surj r
  have eq : d (h.role u) = d (h.role 1) := by simpa using stable u 1
  rw [← eq]
  obtain ⟨H,lim⟩ := bd (h.role u) X Y
  refine ⟨H,?_⟩
  intro i same px py
  have bound := lim i same (Or.inl ⟨px,py⟩)
  rcases sign (h.role u) with e|e <;> rw [e] <;> omega

end
end Langton.F63.B92.Replay

/-! ## B91Matched under an arbitrary line cap -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)


def reroot (h : Replay A x) (u : Word) : Replay A (rebase u x) where
  n := h.n
  r i := h.idx i u
  agrees w t := by
    filter_upwards [h.agrees (u*w) t] with i a
    rw [idx,Recording.action]
    exact a
  clean w := h.clean (u*w)
  bounded w col := h.bounded (u*w) col

theorem redate (u w : Word) (i : ℕ) :
    (h.reroot u).time i w = h.time i (u*w) := by
  simp [time,idx,reroot,Recording.move_mul]

include h
theorem marks (r : h.Role) : ∃ w b, h.role w = r ∧ External x w b := by
  obtain ⟨u,rfl⟩ := h.surj r
  obtain ⟨z,e|e⟩ := h.no_isolated u
  · exact ⟨_,false,h.zrole u z,e⟩
  · exact ⟨_,true,h.zrole u z,e⟩

theorem touches_axis (esc : Escapes x) (r : h.Role) (col : Bool) (z : ℤ) :
    ∃ v, h.role v = r ∧ axis col (pos x v) = z ∧ h.role (v*star) ≠ r := by
  obtain ⟨w,b,eq,e⟩ := h.marks r
  obtain ⟨v,a,c,d⟩ := h.contact_axis esc w b e col z
  have vr := ((h.same _ _).mpr a).symm.trans eq
  exact ⟨v,vr,c,fun f => d ((h.same _ _).mp (vr.trans f.symm))⟩

theorem touches (esc : Escapes x) (r : h.Role) (z : ℤ) :
    ∃ v, h.role v = r ∧ (pos x v).1 = z ∧ h.role (v*star) ≠ r :=
  h.touches_axis esc r true z

theorem finite_intervals (esc : Escapes x) (a b : h.Role) : (Set.Icc a b).Finite := by
  refine h.finite_Icc ?_ a b
  intro w z
  obtain ⟨v,e,c,_⟩ := h.touches esc (h.role w) z
  exact ⟨v,(h.same _ _).mp e.symm,c⟩

end Replay
open MeasureTheory Topology

/-- Stationary limit under an arbitrary uniform row and column cap. -/
theorem stationary_graph (A : ℕ → Recording R k D L) (sp : Sparse A) :
    ∃ (μ : Measure Film) (φ : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono φ ∧
      (∀ w, MeasurePreserving (shift w) μ μ) ∧
      (∀ U, IsClopen U → Tendsto (fun i => freq (A (φ i)).root U) atTop (𝓝 (μ U))) ∧
      ∀ᵐ x ∂μ, ∃ h : Replay A x, Tendsto (fun i => (A (h.n i)).T) atTop atTop ∧
        (∀ a b : h.Role, (Set.Icc a b).Finite) ∧ h.Priority ∧ Escapes x ∧ Recurs x := by
  obtain ⟨μ,φ,prob,mono,pres',lim,replays⟩ := stationary A sp
  letI : IsProbabilityMeasure μ := prob
  have rep : ∀ᵐ x ∂μ, Nonempty (Replay A x) := replays.mono fun _ h => ⟨h.choose⟩
  have limited : ∀ᵐ x ∂μ, ColumnCap x (cap R k 2 D L) := rep.mono fun _ h => h.some.columnCap
  refine ⟨μ,φ,prob,mono,pres',lim,?_⟩
  filter_upwards [replays,ae_escapes pres' rep limited,ae_recurs pres'] with x hx esc recurs
  obtain ⟨h,late⟩ := hx
  letI : LocallyFiniteOrder h.Role := LocallyFiniteOrder.ofFiniteIcc (h.finite_intervals esc)
  refine ⟨h,?_,h.finite_intervals esc,
    h.priority esc recurs,esc,recurs⟩
  refine tendsto_atTop_mono (f:=id) (fun i => ?_) tendsto_id
  exact (late i).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (sp _).le)

end
end Langton.F63.B92
