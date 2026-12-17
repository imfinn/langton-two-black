import Langton.B91Replay
import Langton.B91Law

/-!
# B91 §2 and B86 §3. Support of the rooted law

For the uniform root, omission or a wrapped successor has vanishing
probability. A version charging N intermediate visits on one line can be
seen at either endpoint, giving the factor two in the tail bound.
Countability of words transfers both conclusions to the whole component.
-/

namespace Langton.F63.B91
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {R k D L : ℕ}

/-- Empirical tail estimate. If the date is unpaired its dummy version
has no strictly intermediate calls and is never heavy for positive N. -/
theorem Recording.heavy_count (B : Recording R k D L) (col : Bool) (N : ℕ) :
    (univ.filter (fun i : Fin B.T => B.root i (1,.heavy col N) = true)).card * N ≤
      (2*cap R k 2 D L)*B.T := by
  classical
  by_cases hz : N = 0
  · simp [hz]
  let C := costly B.c B.T B.S col N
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
      simp [lineDates,hz] at heavy
    obtain ⟨m,e⟩ := B.chosen i has
    have costly_i : B.vertex i ∈ C := mem_filter.mpr ⟨m,heavy⟩
    rcases e with a|a
    · exact mem_union_left _ (mem_image.mpr ⟨_,costly_i,by simp [a]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,costly_i,by simp [a]⟩)
  have total : (W ∪ Z).card ≤ 2*C.card := by
    rw [two_mul]
    exact (card_union_le W Z).trans (Nat.add_le_add card_image_le card_image_le)
  have price : C.card * N ≤ cap R k 2 D L * B.T :=
    costly_mul B.c N (fun t _ z => B.cap_at t col z)
  exact (Nat.mul_le_mul_right N (count.trans total)).trans (by
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left 2 price)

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

end Langton.F63.B91
