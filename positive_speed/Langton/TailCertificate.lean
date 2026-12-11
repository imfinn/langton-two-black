import Langton.StripSavings

/-! Finite certificates for an eventual translating tail with diagonal displacement. -/

namespace Langton

/-- Check two strict forward records at times `t+1` and `t+1+P`, matching
reads for `k` steps and a full `P`-step block beyond the first record. -/
def checkDiagonalTail (c : State) (a : Dir) (ceiling : ℤ) (t P k : ℕ) : Bool :=
  let s := run c (t+1)
  let v := relPos s P
  decide (0 < P ∧ (v.1+v.2 = 0 ∨ v.1-v.2 = 0) ∧
    front a c ceiling t < project a s.pos ∧
    front a c ceiling (t+P) < project a (run c (t+P+1)).pos ∧
    s.dir = (run s P).dir ∧
    (∀ i : Fin k, read s i.val = read (run s P) i.val) ∧
    (∀ j : Fin P, 0 ≤ project a (relPos s (k+j.val))))

theorem checkDiagonalTail_sound {c : State} {a : Dir} {ceiling : ℤ} {t P k : ℕ}
    (admissible : Admissible a c ceiling) (ok : checkDiagonalTail c a ceiling t P k = true) :
    let s := run c (t+1)
    let v := relPos s P
    TranslatesFrom s P v ∧ (v.1+v.2 = 0 ∨ v.1-v.2 = 0) := by
  obtain ⟨hP, diagonal, rec₀, rec₁, heading, reads, stays⟩ := of_decide_eq_true ok
  let s := run c (t+1)
  have end_eq : run s P = run c (t+P+1) := by
    rw [← run_add, show t+1+P = t+P+1 by omega]
  have drift : 0 < project a (relPos s P) := by
    have old := (head_le_front admissible (t+1)).trans (front_mono a c ceiling
      (show t+1 ≤ t+P by omega))
    rw [relPos, map_sub, end_eq]
    change 0 < project a (run c (t+P+1)).pos - project a (run c (t+1)).pos
    omega
  refine ⟨fresh_pump (project a) s P k hP drift (virgin_at_strict_record admissible t rec₀)
    (end_eq ▸ virgin_at_strict_record admissible (t+P) rec₁)
    (prefix_of_word s (run s P) k heading (fun i hi => reads ⟨i, hi⟩)) ?_, diagonal⟩
  intro j hj hjp
  have hr : j-k < P := by omega
  simpa only [show k+(j-k) = j by omega] using stays ⟨j-k, hr⟩

/-- A level above the initial ceiling and all earlier heads is above the frontier. -/
theorem front_lt_of_history (a : Dir) (c : State) (F b : ℤ) (n : ℕ)
    (hF : F < b) (past : ∀ i ≤ n, project a (run c i).pos < b) : front a c F n < b := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    exact max_lt (ih (fun i hi => past i (Nat.le_succ_of_le hi))) (past (n+1) le_rfl)

private theorem read_run (c : State) (i j : ℕ) : read (run c i) j = read c (i+j) := by
  simp only [read, run_add]

private theorem translation_at_suffix {c : State} {P : ℕ} {v : Point}
    (trace : TranslatesFrom c P v) (t : ℕ) : TranslatesFrom (run c t) P v := by
  refine ⟨trace.1, trace.2.1, fun j => ?_⟩
  simpa only [read_run, ← run_add, show t+(P+j) = P+(t+j) by omega] using trace.2.2 (t+j)

private theorem relPos_eq_displacement {c : State} {P : ℕ} {v : Point}
    (trace : TranslatesFrom c P v) : relPos c P = v := by
  have last := (trace.2.2 0).1
  simp only [Nat.add_zero, run] at last
  rw [relPos, last]
  abel

private theorem project_relPos_lower (a : Dir) (c : State) (i : ℕ) :
    -(i : ℤ) ≤ project a (relPos c i) := by
  induction i with
  | zero => simp [relPos, run]
  | succ i ih =>
    rw [next_relPos, map_add]
    have step := (project_vec_bound a (turn (read c i) (run c i).dir)).1
    omega

/-- Every diagonally translating orbit eventually supplies a finite certificate.
The two cuts occur after the initial paint ceiling and at the same period phase. -/
theorem checkDiagonalTail_complete (c : State) (ceiling : Dir → ℤ)
    (admissible : ∀ a, Admissible a c (ceiling a)) {T P : ℕ} {v : Point}
    (trace : TranslatesFrom (run c T) P v) (diag : v.1+v.2 = 0 ∨ v.1-v.2 = 0) :
    ∃ a t k, checkDiagonalTail c a (ceiling a) t P k = true := by
  have hx : v.1 ≠ 0 := by
    intro zero
    apply trace.2.1
    have hy : v.2 = 0 := by rcases diag with h | h <;> omega
    exact Prod.ext zero hy
  obtain ⟨a, forward⟩ : ∃ a : Dir, 0 < project a v := by
    by_cases east : 0 < v.1
    · exact ⟨.east, east⟩
    · refine ⟨.west, ?_⟩
      change 0 < -v.1
      omega
  let q (i : ℕ) := project a (run c i).pos
  let F := ceiling a
  let B := front a c F (T+P)
  have period (i : ℕ) (hi : T ≤ i) : q (i+P) = q i + project a v := by
    have eq : run c i = run (run c T) (i-T) := by rw [← run_add, Nat.add_sub_of_le hi]
    have later := ((translation_at_suffix trace (i-T)).2.2 0).1
    simp only [Nat.add_zero, run] at later
    rw [← eq, ← run_add] at later
    simp only [q, later, map_add]
  have reached : ∃ s : ℕ, B < q s := by
    let m := (B - q T).natAbs + 1
    refine ⟨T+P*m, ?_⟩
    have atPhase : q (T+P*m) = q T + (m : ℤ)*project a v := by
      change project a (run c (T+(P*m+0))).pos = _
      rw [run_add, translates_pos_offset trace, map_add, map_nsmul, nsmul_eq_mul]
      rfl
    have term : (m : ℤ) ≤ (m : ℤ)*project a v := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ project a v by omega)
          (Int.natCast_nonneg m)
    have delta : B - q T ≤ ((B - q T).natAbs : ℤ) := Int.le_natAbs
    have enough : B - q T < (m : ℤ) := by dsimp only [m]; omega
    rw [atPhase]
    omega
  let s := Nat.find reached
  have above : B < q s := Nat.find_spec reached
  have earlier (i : ℕ) (hi : i < s) : q i ≤ B := le_of_not_gt (Nat.find_min reached hi)
  have initial (i : ℕ) (hi : i ≤ T+P) : q i ≤ B :=
    (head_le_front (admissible a) i).trans (front_mono a c F hi)
  have after : T+P < s := by
    apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge (initial s h)) above
  obtain ⟨t, ht⟩ : ∃ t, s = t+1 := ⟨s-1, by omega⟩
  have ceiling_le : F ≤ B := front_mono a c F (Nat.zero_le (T+P))
  have rec₀ : front a c F t < q (t+1) := by
    rw [← ht]
    exact front_lt_of_history a c F (q s) t (ceiling_le.trans_lt above)
      (fun i hi => (earlier i (by omega)).trans_lt above)
  have qLater : q (t+P+1) = q s + project a v := by
    rw [show t+P+1 = s+P by omega, period s (by omega)]
  have rec₁ : front a c F (t+P) < q (t+P+1) := by
    rw [qLater]
    apply front_lt_of_history a c F _ _ (by omega)
    intro i hi
    change q i < _
    by_cases early : i ≤ T+P
    · have bound := initial i early
      omega
    · have bound := earlier (i-P) (by omega)
      have h := period (i-P) (by omega)
      rw [Nat.sub_add_cancel (by omega : P ≤ i)] at h
      omega
  let start := run c (t+1)
  have suffix : TranslatesFrom start P v := by
    change TranslatesFrom (run c (t+1)) P v
    rw [← ht, show run c s = run (run c T) (s-T) by rw [← run_add, Nat.add_sub_of_le (by omega)]]
    exact translation_at_suffix trace (s-T)
  let k := P*P
  refine ⟨a, t, k, decide_eq_true ?_⟩
  have displacement := relPos_eq_displacement suffix
  refine ⟨suffix.1, by rwa [displacement], rec₀, rec₁, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, run] using (suffix.2.2 0).2.1.symm
  · intro i
    exact (suffix.2.2 i.val).2.2.symm.trans (read_run start P i.val).symm
  · intro j
    change 0 ≤ project a (relPos start (P*P+j.val))
    rw [relPos, translates_pos_offset suffix, map_sub, map_add, map_nsmul, nsmul_eq_mul]
    have low := project_relPos_lower a start j.val
    rw [relPos, map_sub] at low
    have pay : (P : ℤ) ≤ (P : ℤ)*project a v := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ project a v by omega) (Int.natCast_nonneg P)
    have hj := j.isLt
    omega

end Langton
