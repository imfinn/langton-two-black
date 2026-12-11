import Langton.SquareStack
import Langton.EscapeClock

/-! Extremal times over actual finite seeds, with no infinite supremum
at fixed size. We take asymptotic lower limits in the extended nonnegative
reals so no a priori upper asymptotic estimate is needed. -/

namespace Langton

open Stack Filter Markers
open scoped ENNReal Topology

theorem startsIn_finite (w h : ℕ) : {s | StartsIn w h s}.Finite := by
  classical
  let F (x : Set Point × Point × Dir) : State :=
    ⟨fun p => decide (p ∈ x.1), x.2.1, x.2.2⟩
  have f := boards_finite w h
  apply ((f.powerset.prod (f.prod (Set.finite_univ (α:=Dir)))).image F).subset
  rintro ⟨b,p,d⟩ hs
  refine ⟨({z | b z = true},p,d), ⟨?_,hs.1,Set.mem_univ _⟩, ?_⟩
  · exact fun z hz => hs.2 z hz
  · simp [F]

def Times (w h : ℕ) (P : State → ℕ → Prop) : Set ℕ :=
  {t | ∃ s, StartsIn w h s ∧ P s t}

theorem times_finite (w h : ℕ) {P : State → ℕ → Prop}
    (hu : ∀ s i j, P s i → P s j → i = j) :
    (Times w h P).Finite := by
  have hf := (startsIn_finite w h).biUnion (t:=fun s => {i | P s i})
    (fun s _ => Set.Subsingleton.finite (fun {i} hi {j} hj => hu s i j hi hj))
  apply hf.subset
  rintro i ⟨s, hs, hi⟩
  exact Set.mem_iUnion₂.mpr ⟨s,hs,hi⟩

def StandardSeed (s : State) :=
  ∃ t v, StandardAt s t ∧ TranslatesFrom (run s t) 104 v

def squareExits (N : ℕ) := Times N N (fun s t => StandardSeed s ∧ FirstExit N N s t)

def squareOnsets (N : ℕ) := Times N N (fun s t => StandardSeed s ∧ FirstStandard s t)

noncomputable def maxSquareExit (N : ℕ) := sSup (squareExits N)
noncomputable def maxSquareOnset (N : ℕ) := sSup (squareOnsets N)

theorem squareExits_finite (N : ℕ) : (squareExits N).Finite :=
  times_finite N N (fun _ _ _ a b => IsLeast.unique a.2 b.2)

theorem squareOnsets_finite (N : ℕ) : (squareOnsets N).Finite :=
  times_finite N N (fun _ _ _ a b => IsLeast.unique a.2 b.2)

def squareClock (N : ℕ) := clock ((N-22)/4) ((N-13)/10)

/-- Every side length from 26 on, a single seed realizes both delays.
The W104 phase is zero-based in Markers.standardWord. -/
theorem square_witness (N : ℕ) (hN : 26 ≤ N) :
    ∃ s : State, StartsIn N N s ∧ FiniteInk s ∧
      FirstExit N N s (squareClock N + 72) ∧ FirstStandard s (squareClock N) ∧
      TranslatesFrom (run s (squareClock N)) 104 (-2,2) ∧
      ∀ j, read s (squareClock N + j) = standardBit (80+j) :=
  square_family _ _ N (by omega) (by omega) (by omega)

theorem squareClock_lower (N : ℕ) (hN : 26 ≤ N) :
    (N-25)^3 ≤ 10 * squareClock N := by
  let n := (N-22)/4
  let k := (N-13)/10
  have hw : N-25 ≤ 4*n := by dsimp [n]; omega
  have hh : N-25 ≤ 10*k+5 := by dsimp [k]; omega
  calc
    (N-25)^3 = (N-25)^2 * (N-25) := by ring
    _ ≤ (4*n)^2 * (10*k+5) := Nat.mul_le_mul (Nat.pow_le_pow_left hw _) hh
    _ = 10 * (k * (2*(8*n*n)) + 8*n*n) := by ring
    _ ≤ 10 * clock n k := by
      have ht : 8*n*n ≤ cost n := by unfold cost; omega
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) ht)

/-- Both suprema are attained. They need not have the same maximizer. -/
theorem square_cubic (N : ℕ) (hN : 26 ≤ N) :
    IsGreatest (squareExits N) (maxSquareExit N) ∧
    IsGreatest (squareOnsets N) (maxSquareOnset N) ∧
    (N-25)^3 + 720 ≤ 10 * maxSquareExit N ∧
    (N-25)^3 ≤ 10 * maxSquareOnset N := by
  obtain ⟨s,h,_,e,a,d,_⟩ := square_witness N hN
  have std : StandardSeed s := ⟨_,_,a.1,d⟩
  have he : squareClock N + 72 ∈ squareExits N := ⟨s,h,std,e⟩
  have ha : squareClock N ∈ squareOnsets N := ⟨s,h,std,a⟩
  have xe := (squareExits_finite N).bddAbove
  have xa := (squareOnsets_finite N).bddAbove
  have h₁ : squareClock N + 72 ≤ maxSquareExit N := le_csSup xe he
  have h₂ : squareClock N ≤ maxSquareOnset N := le_csSup xa ha
  have hc := squareClock_lower N hN
  exact ⟨⟨Nat.sSup_mem ⟨_,he⟩ xe, fun _ hi => le_csSup xe hi⟩,
    ⟨Nat.sSup_mem ⟨_,ha⟩ xa, fun _ hi => le_csSup xa hi⟩, by omega, by omega⟩

private theorem cubic_limit (f : ℕ → ℕ)
    (hf : ∀ n, 26 ≤ n → (n-25)^3 ≤ 10 * f n) :
    (1:ℝ≥0∞)/10 ≤ liminf (fun n : ℕ => (f n:ℝ≥0∞) / (n:ℝ≥0∞)^3) atTop := by
  have hr : Tendsto (fun n : ℕ => (25:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => ((1:ℝ)-25/n)^3 / 10) atTop (𝓝 (1/10)) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub hr).pow 3).div_const 10
  have hl' := (ENNReal.tendsto_ofReal hl).liminf_eq
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<10),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hl'
  rw [←hl']
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 26] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : ((n:ℝ)-25)^3 ≤ 10 * (f n:ℝ) := by
    have he := (Nat.cast_le (α:=ℝ)).mpr (hf n hn)
    rw [Nat.cast_pow,Nat.cast_sub (by omega : 25 ≤ n)] at he
    push_cast at he
    exact he
  have hu : ((1:ℝ)-25/n)^3/10 ≤ (f n:ℝ)/(n:ℝ)^3 := by
    rw [show (1:ℝ)-25/n = ((n:ℝ)-25)/n by field_simp, div_pow]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<10)).mpr
      (by linarith)) (pow_pos hn' 3).le
  have hh := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_div_of_pos (pow_pos hn' 3),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hn'.le, ENNReal.ofReal_natCast] at hh
  exact hh

theorem square_exit_liminf :
    (1:ℝ≥0∞)/10 ≤ liminf (fun n : ℕ => (maxSquareExit n:ℝ≥0∞)/(n:ℝ≥0∞)^3) atTop :=
  cubic_limit _ (fun n hn => by have h := (square_cubic n hn).2.2.1; omega)

theorem square_onset_liminf :
    (1:ℝ≥0∞)/10 ≤ liminf (fun n : ℕ => (maxSquareOnset n:ℝ≥0∞)/(n:ℝ≥0∞)^3) atTop :=
  cubic_limit _ (fun n hn => (square_cubic n hn).2.2.2)


/-- Drop the highway restriction for the usual board extremum. -/
def allSquareExits (N : ℕ) := Times N N (FirstExit N N)

noncomputable def unrestrictedSquareExit (N : ℕ) := sSup (allSquareExits N)

/-- Every starting state has a first exit, even with arbitrary exterior ink. -/
theorem square_firstExit (c : State) (N : ℕ) : ∃! t, FirstExit N N c t := by
  classical
  have ex : ∃ t, ¬ InBoard N N (run c t).pos := by
    by_contra! h
    have origin : InBoard N N c.pos := by simpa [run] using h 0
    obtain ⟨t,ht⟩ := escapeRadius_unbounded c N
    have inside := h t
    apply (not_le.mpr ht)
    simp only [escapeRadius,relPos,Prod.mk_sub_mk,max_le_iff,natAbs_le_iff_bounds,
      Prod.fst_sub,Prod.snd_sub]
    unfold InBoard at origin inside
    omega
  have e : FirstExit N N c (Nat.find ex) :=
    firstExit_of_prefix (fun _ hi => not_not.mp (Nat.find_min ex hi)) (Nat.find_spec ex)
  exact ⟨_,e,fun _ h => IsLeast.unique h e⟩

theorem unrestricted_square_cubic (N : ℕ) (hN : 26 ≤ N) :
    IsGreatest (allSquareExits N) (unrestrictedSquareExit N) ∧
    (N-25)^3 + 720 ≤ 10 * unrestrictedSquareExit N := by
  have finite : (allSquareExits N).Finite :=
    times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
  have h := square_cubic N hN
  have incl : maxSquareExit N ∈ allSquareExits N := by
    obtain ⟨s,hs,_,he⟩ := h.1.1
    exact ⟨s,hs,he⟩
  have le : maxSquareExit N ≤ unrestrictedSquareExit N := le_csSup finite.bddAbove incl
  exact ⟨⟨Nat.sSup_mem ⟨_,incl⟩ finite.bddAbove,fun _ hx => le_csSup finite.bddAbove hx⟩,
    h.2.2.1.trans (Nat.mul_le_mul_left _ le)⟩

theorem unrestricted_square_liminf :
    (1:ℝ≥0∞)/10 ≤ liminf
      (fun n : ℕ => (unrestrictedSquareExit n:ℝ≥0∞)/(n:ℝ≥0∞)^3) atTop :=
  cubic_limit _ (fun n hn => by have h := (unrestricted_square_cubic n hn).2; omega)

end Langton
