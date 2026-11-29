import Langton.FixedBlock
import Langton.RecordCount

/-! The uniform affine bound converts the finite counting estimates into a
positive-speed criterion for eventual translation. -/

namespace Langton

/-- Uniform integer-indexed affine bounds. The proof avoids limsup,
infimum over seeds, Fekete's lemma and logarithmic asymptotics. -/
theorem uniform_affine (hc : RecordCountObligation) (hb : FixedBlockObligation) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Window) (n : ℕ),
      ((j:ℝ)+2)*gain w n ≤ 2*(n:ℝ)+C := by
  intro j
  induction j with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro w n
    have h := gain_le w n
    simp only [Nat.cast_zero, zero_add, add_zero]
    linarith
  | succ j ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    let m : ℝ := (j:ℝ)+2
    let D : ℝ := 2*m-1
    have hm : 0 < m := by dsimp [m]; positivity
    have hm1 : 0 ≤ m+1 := by linarith
    have hD : 0 < D := by
      dsimp [D, m]
      have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
      linarith
    have hDC : 0 ≤ D*C := mul_nonneg hD.le hC
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (D*C+1)
    have hNpos : 0 < N := by
      have h : 0 < (N:ℝ) := by linarith
      exact_mod_cast h
    have hshort : ∀ w : Window, D*gain w N ≤ 4*(N:ℝ) := by
      intro w
      have hh : m*gain w N ≤ 2*(N:ℝ)+C := hprev w N
      have hx := mul_le_mul_of_nonneg_left hh hD.le
      have hscaled : m*(D*gain w N) ≤ m*(4*(N:ℝ)) := by
        dsimp [D] at hx hN ⊢
        nlinarith only [hx, hN]
      exact le_of_mul_le_mul_left hscaled hm
    let b : ℕ := N+1
    let k : ℕ := 2*(j+3)*b
    have hbpos : 0 < b := by dsimp [b]; omega
    have hkpos : 0 < k := by dsimp [k, b]; positivity
    have hNb : N < b := by dsimp [b]; omega
    have hkcast : (k:ℝ) = 2*(m+1)*(b:ℝ) := by
      dsimp [k,m]
      push_cast
      ring
    let E : ℝ := ((b+k+4*2^k:ℕ):ℝ)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    let C' : ℝ := (m+1)*(4*E+D*(N:ℝ))
    have hC' : 0 ≤ C' := by
      dsimp [C']
      exact mul_nonneg hm1 (add_nonneg (mul_nonneg (by norm_num) hE)
        (mul_nonneg hD.le (Nat.cast_nonneg N)))
    refine ⟨C', hC', ?_⟩
    intro w n
    let R := gain w n
    let V := deep w n b
    have hcount : (k:ℝ)*R ≤ (k:ℝ)*(V+E)+(b:ℝ)*(n:ℝ) :=
      hc w n b k hbpos hkpos
    rw [hkcast] at hcount
    have hbc : 0 < (b:ℝ) := by exact_mod_cast hbpos
    have hcount' : (b:ℝ)*(2*(m+1)*R) ≤
        (b:ℝ)*(2*(m+1)*(V+E)+(n:ℝ)) := by
      nlinarith only [hcount]
    have hcharge := le_of_mul_le_mul_left hcount' hbc
    have hbill : D*R ≤ 4*((n:ℝ)-V)+D*(N:ℝ) :=
      hb N 4 D hNpos (by norm_num) hD hshort w n b hNb
    have hscaled := mul_le_mul_of_nonneg_left hbill hm1
    have hcharge2 := mul_le_mul_of_nonneg_left hcharge (show (0:ℝ) ≤ 2 by norm_num)
    have hsum : (2*m+3)*((m+1)*R) ≤ (2*m+3)*(2*(n:ℝ))+C' := by
      dsimp [C', D] at hscaled ⊢
      nlinarith only [hscaled, hcharge2]
    have hmpos : 0 < 2*m+3 := by linarith
    have hmge : 1 ≤ 2*m+3 := by linarith
    have hpad : C' ≤ (2*m+3)*C' := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmge hC'
    have hfinal : (2*m+3)*((m+1)*R) ≤ (2*m+3)*(2*(n:ℝ)+C') := by
      nlinarith only [hsum,hpad]
    have hh := le_of_mul_le_mul_left hfinal hmpos
    have hcast : ((Nat.succ j:ℕ):ℝ)+2 = m+1 := by
      rw [Nat.cast_succ]
      dsimp [m]
      ring
    rw [hcast]
    exact hh

/-- Finite epsilon modulus, uniform across starts and signed cardinal axes. -/
theorem uniform_sublinear (hc : RecordCountObligation) (hb : FixedBlockObligation)
    (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ w : Window, ∀ n ≥ N,
      gain w n ≤ ε*(n:ℝ) := by
  obtain ⟨j : ℕ, hj⟩ := exists_nat_gt (3/ε)
  obtain ⟨C, hC, hbound⟩ := uniform_affine hc hb j
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (C+1)
  refine ⟨N, ?_⟩
  intro w n hn
  have hcn : C ≤ (n:ℝ) := by
    have hcast : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hj' : 3 < ε*((j:ℝ)+2) := by
    have hh : (3:ℝ) < (j:ℝ)*ε := (div_lt_iff₀ he).mp hj
    nlinarith only [hh, he]
  have h1 := hbound w n
  have h2 : (3:ℝ)*(n:ℝ) ≤ (ε*((j:ℝ)+2))*(n:ℝ) :=
    mul_le_mul_of_nonneg_right hj'.le (Nat.cast_nonneg n)
  have h3 : ((j:ℝ)+2)*gain w n ≤ ((j:ℝ)+2)*(ε*(n:ℝ)) := by
    nlinarith only [h1,h2,hcn]
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- A finite board admits a ceiling in any signed cardinal direction. -/
theorem finite_has_ceiling (c : State) (h : FiniteInk c) (a : Dir) :
    ∃ F : ℤ, Admissible a c F := by
  have hf : (project a '' {z : Point | c.board z = true}).Finite := h.image (project a)
  obtain ⟨F, hF⟩ := hf.bddAbove
  refine ⟨max F (project a c.pos), le_max_right _ _, ?_⟩
  intro z hz
  apply le_trans _ (le_max_left _ _)
  apply hF
  exact ⟨z, hz, rfl⟩

/-- Positive limsup speed along at least one signed axis. This is
an epsilon/subsequence form of positive upper asymptotic escape speed. -/
def PositiveUpperEscape (c : State) : Prop :=
  ∃ a : Dir, ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N,
    ε*(n:ℝ) ≤ ((project a (run c n).pos - project a c.pos : ℤ):ℝ)

/-- The asymptotic implication of the two finite counting estimates. -/
theorem positive_speed_translates_of_counts (hc : RecordCountObligation)
    (hb : FixedBlockObligation) (c : State) (hfin : FiniteInk c)
    (hfast : PositiveUpperEscape c) : EventuallyTranslating c := by
  by_contra hnt
  obtain ⟨a, ε, he, hfast⟩ := hfast
  obtain ⟨F, hF⟩ := finite_has_ceiling c hfin a
  let w : Window := ⟨a,c,F,hF,hnt⟩
  obtain ⟨N, hsmall⟩ := uniform_sublinear hc hb (ε/2) (by positivity)
  let C : ℝ := ((F - project a c.pos : ℤ):ℝ)
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (C/(ε/2))
  obtain ⟨n, hn, hv⟩ := hfast (max N M)
  have hg := hsmall w n (le_trans (le_max_left _ _) hn)
  have hnM : (M:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_trans (le_max_right N M) hn)
  have hbig : C < (ε/2)*(n:ℝ) := by
    have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hM
    have hh' := mul_le_mul_of_nonneg_right hnM (show 0 ≤ ε/2 by positivity)
    nlinarith only [hh,hh']
  have hhead := head_le_front hF n
  have hhead' : ((project a (run c n).pos - project a c.pos : ℤ):ℝ) ≤
      gain w n+C := by
    dsimp [gain, w, Window.H, C]
    push_cast
    have hh : (project a (run c n).pos : ℝ) ≤ (front a c F n : ℝ) := by
      exact_mod_cast hhead
    linarith
  linarith

/-- From finite initial paint, positive upper escape speed along a signed
cardinal direction forces a translating tail. -/
theorem positive_speed_translates (c : State) (hfin : FiniteInk c)
    (hfast : PositiveUpperEscape c) : EventuallyTranslating c :=
  positive_speed_translates_of_counts record_count_proved fixed_block_proved c hfin hfast

end Langton
