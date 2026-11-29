import Langton.Window

namespace Langton

private def recordHeight (w : Window) (i : ℕ) : ℤ := w.ceiling + (i : ℤ) + 1

private def recordGain (w : Window) (n : ℕ) : ℕ := (w.H n - w.ceiling).toNat

private theorem recordGain_cast (w : Window) (n : ℕ) :
    (recordGain w n : ℤ) = w.H n - w.ceiling :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (front_mono w.axis w.start w.ceiling (Nat.zero_le n)))

private theorem reached_at {w : Window} {i n : ℕ} (hi : i < recordGain w n) :
    recordHeight w i ≤ w.H n := by
  have hg := recordGain_cast w n
  unfold recordHeight
  omega

open Classical in
private noncomputable def firstHit (w : Window) (i : ℕ) : ℕ :=
  if reached : ∃ t, recordHeight w i ≤ w.H t then Nat.find reached else 0

private theorem firstHit_le {w : Window} {i n : ℕ} (h : recordHeight w i ≤ w.H n) :
    firstHit w i ≤ n := by
  classical
  have reached : ∃ t, recordHeight w i ≤ w.H t := ⟨n, h⟩
  rw [firstHit, dif_pos reached]
  exact Nat.find_min' reached h

private theorem firstHit_spec {w : Window} {i n : ℕ} (h : recordHeight w i ≤ w.H n) :
    recordHeight w i ≤ w.H (firstHit w i) ∧
      ∀ t < firstHit w i, w.H t < recordHeight w i := by
  classical
  have reached : ∃ t, recordHeight w i ≤ w.H t := ⟨n, h⟩
  rw [firstHit, dif_pos reached]
  exact ⟨Nat.find_spec reached, fun _ ht => lt_of_not_ge (Nat.find_min reached ht)⟩

private structure RecordFacts (w : Window) (i : ℕ) : Prop where
  front : w.H (firstHit w i) = recordHeight w i
  coord : w.q (firstHit w i) = recordHeight w i
  virgin : Virgin (project w.axis) (run w.start (firstHit w i))

private theorem recordFacts (w : Window) (n i : ℕ) (hi : i < recordGain w n) :
    RecordFacts w i := by
  obtain ⟨attains, before⟩ := firstHit_spec (reached_at hi)
  cases ht : firstHit w i with
  | zero =>
      rw [ht] at attains
      change w.ceiling + (i : ℤ) + 1 ≤ w.ceiling at attains
      omega
  | succ t =>
      rw [ht] at attains
      have prior := before t (by omega)
      have upper : w.q t ≤ w.H t := head_le_front w.admissible t
      have advance : w.q (t+1) - w.q t ≤ 1 := (project_step w.axis w.start t).2
      change recordHeight w i ≤ max (w.H t) (w.q (t+1)) at attains
      have coord : w.q (t+1) = recordHeight w i := by
        rcases le_max_iff.mp attains with a | a <;> omega
      have front : w.H (t+1) = recordHeight w i := by
        change max (w.H t) (w.q (t+1)) = recordHeight w i
        rw [coord, max_eq_right prior.le]
      have fresh : Virgin (project w.axis) (run w.start (t+1)) :=
        virgin_at_strict_record w.admissible t (by
          change w.H t < w.q (t+1)
          rwa [coord])
      exact ⟨ht.symm ▸ front, ht.symm ▸ coord, ht.symm ▸ fresh⟩

private theorem firstHit_mono {w : Window} {n i j : ℕ} (hj : j < recordGain w n)
    (hij : i ≤ j) : firstHit w i ≤ firstHit w j := by
  apply firstHit_le
  rw [(recordFacts w n j hj).front]
  unfold recordHeight
  omega

private theorem firstHit_strict {w : Window} {n i j : ℕ} (hj : j < recordGain w n)
    (hij : i < j) : firstHit w i < firstHit w j := by
  apply lt_of_le_of_ne (firstHit_mono hj hij.le)
  intro eq
  have hi : i < recordGain w n := hij.trans hj
  have levels := (recordFacts w n i hi).front
  rw [eq, (recordFacts w n j hj).front] at levels
  unfold recordHeight at levels
  omega

private def candidates (w : Window) (n b : ℕ) : Finset ℕ :=
  Finset.range (recordGain w n - b)

private theorem candidate_bounds {w : Window} {n b i : ℕ} (hi : i ∈ candidates w n b) :
    i < recordGain w n ∧ i + b < recordGain w n := by
  have bound : i < recordGain w n - b := Finset.mem_range.mp hi
  omega

private noncomputable def lateRecords (w : Window) (n b k : ℕ) : Finset ℕ :=
  (candidates w n b).filter fun i => n < firstHit w i + k

private noncomputable def slowRecords (w : Window) (n b k : ℕ) : Finset ℕ :=
  (candidates w n b).filter fun i => firstHit w i + k < firstHit w (i+b)

private theorem late_bound (w : Window) (n b k : ℕ) :
    (lateRecords w n b k).card ≤ k := by
  suffices (lateRecords w n b k).card ≤ (Finset.range k).card by simpa
  refine Finset.card_le_card_of_injOn (fun i => n - firstHit w i) ?_ ?_
  · intro i hi
    obtain ⟨inside, late⟩ := Finset.mem_filter.mp hi
    have within := firstHit_le (reached_at (candidate_bounds inside).1)
    apply Finset.mem_range.mpr
    change n - firstHit w i < k
    omega
  · intro i hi j hj eq
    obtain ⟨iInside, _⟩ := Finset.mem_filter.mp hi
    obtain ⟨jInside, _⟩ := Finset.mem_filter.mp hj
    have hi' := (candidate_bounds iInside).1
    have hj' := (candidate_bounds jInside).1
    have withinI := firstHit_le (reached_at hi')
    have withinJ := firstHit_le (reached_at hj')
    change n - firstHit w i = n - firstHit w j at eq
    have same : firstHit w i = firstHit w j := by omega
    have levels := (recordFacts w n i hi').front
    rw [same, (recordFacts w n j hj').front] at levels
    unfold recordHeight at levels
    omega

/-- Charge each slow level's first k clocks to (clock, level modulo b).
Levels in one residue class have disjoint charged intervals. -/
private theorem slow_bound (w : Window) (n b k : ℕ) (hb : 0 < b) :
    k * (slowRecords w n b k).card ≤ b * n := by
  have disjoint {i j r s : ℕ} (hi : i ∈ slowRecords w n b k)
      (hj : j ∈ slowRecords w n b k) (hr : r < k) (lt : i < j)
      (residue : i % b = j % b) (clock : firstHit w i + r = firstHit w j + s) : False := by
    have ge : b ≤ j - i := Nat.le_of_dvd (by omega)
      ((Nat.modEq_iff_dvd' lt.le).mp residue)
    have jBound := (candidate_bounds (Finset.mem_filter.mp hj).1).1
    have order := firstHit_mono jBound (show i+b ≤ j by omega)
    have slow := (Finset.mem_filter.mp hi).2
    omega
  have card : (slowRecords w n b k ×ˢ Finset.range k).card ≤
      (Finset.range n ×ˢ Finset.range b).card := by
    refine Finset.card_le_card_of_injOn (fun p => (firstHit w p.1 + p.2, p.1 % b)) ?_ ?_
    · intro p hp
      obtain ⟨hpSlow, hpClock⟩ := Finset.mem_product.mp hp
      obtain ⟨inside, slow⟩ := Finset.mem_filter.mp hpSlow
      have bound := firstHit_le (reached_at (candidate_bounds inside).2)
      have offset := Finset.mem_range.mp hpClock
      refine Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt _ hb)⟩
      change firstHit w p.1 + p.2 < n
      omega
    · intro p hp q hq eq
      obtain ⟨hpSlow, hpClock⟩ := Finset.mem_product.mp hp
      obtain ⟨hqSlow, hqClock⟩ := Finset.mem_product.mp hq
      have clock : firstHit w p.1 + p.2 = firstHit w q.1 + q.2 := congrArg Prod.fst eq
      have residue : p.1 % b = q.1 % b := congrArg Prod.snd eq
      rcases Nat.lt_trichotomy p.1 q.1 with lt | same | gt
      · exact False.elim (disjoint hpSlow hqSlow (Finset.mem_range.mp hpClock) lt residue clock)
      · apply Prod.ext same
        rw [same] at clock
        omega
      · exact False.elim (disjoint hqSlow hpSlow (Finset.mem_range.mp hqClock) gt residue.symm clock.symm)
  simpa only [Finset.card_product, Finset.card_range, Nat.mul_comm] using card

private def staysForward (w : Window) (n k i : ℕ) : Prop :=
  ∀ t, firstHit w i + k ≤ t → t < n → recordHeight w i ≤ w.q t

open Classical in
private noncomputable def cleanRecords (w : Window) (n b k : ℕ) : Finset ℕ :=
  (candidates w n b).filter fun i => firstHit w i + k ≤ n ∧ staysForward w n k i

open Classical in
private noncomputable def returningRecords (w : Window) (n b k : ℕ) : Finset ℕ :=
  (candidates w n b).filter fun i =>
    firstHit w (i+b) ≤ firstHit w i + k ∧ ¬ staysForward w n k i

private def signature (w : Window) (k t : ℕ) : Dir × (Fin k → Bool) :=
  ((run w.start t).dir, fun i => read (run w.start t) i.val)

private theorem repeats_from_clean_match (w : Window) {n k t u : ℕ}
    (order : t < u) (advance : w.q t < w.q u)
    (freshT : Virgin (project w.axis) (run w.start t))
    (freshU : Virgin (project w.axis) (run w.start u))
    (complete : u + k ≤ n)
    (forward : ∀ s, t + k ≤ s → s < n → w.q t ≤ w.q s)
    (matchWord : signature w k t = signature w k u) :
    EventuallyTranslating w.start := by
  let c := run w.start t
  let period := u - t
  have duration : t + period = u := by dsimp [period]; omega
  have shifted : run c period = run w.start u := by
    change run (run w.start t) period = run w.start u
    rw [← run_add, duration]
  have positive : 0 < project w.axis (relPos c period) := by
    change 0 < project w.axis ((run c period).pos - (run w.start t).pos)
    rw [shifted, map_sub]
    change 0 < w.q u - w.q t
    omega
  have readsAgree : Prefix c (run c period) k := by
    rw [shifted]
    apply prefix_of_word
    · exact congrArg Prod.fst matchWord
    · intro j hj
      exact congrFun (congrArg Prod.snd matchWord) ⟨j, hj⟩
  have band (j : ℕ) (after : k ≤ j) (before : j < k + period) :
      0 ≤ project w.axis (relPos c j) := by
    change 0 ≤ project w.axis ((run (run w.start t) j).pos - (run w.start t).pos)
    rw [← run_add, map_sub]
    change 0 ≤ w.q (t+j) - w.q t
    exact sub_nonneg.mpr (forward (t+j) (by omega) (by omega))
  refine ⟨t, period, relPos c period, fresh_pump _ c period k ?_ positive freshT ?_ readsAgree band⟩
  · dsimp [period]
    omega
  · rwa [shifted]

/-- A clean record is determined by its heading and next k reads.
Matching two such records would pump a translating tail. -/
private theorem clean_bound (w : Window) (n b k : ℕ) :
    (cleanRecords w n b k).card ≤ 4 * 2^k := by
  classical
  have impossible {i j : ℕ} (hi : i ∈ cleanRecords w n b k)
      (hj : j ∈ cleanRecords w n b k) (lt : i < j)
      (same : signature w k (firstHit w i) = signature w k (firstHit w j)) : False := by
    obtain ⟨iInside, _, iForward⟩ := Finset.mem_filter.mp hi
    obtain ⟨jInside, jComplete, _⟩ := Finset.mem_filter.mp hj
    have hi' := (candidate_bounds iInside).1
    have hj' := (candidate_bounds jInside).1
    have atI := recordFacts w n i hi'
    have atJ := recordFacts w n j hj'
    have advance : w.q (firstHit w i) < w.q (firstHit w j) := by
      rw [atI.coord, atJ.coord]
      unfold recordHeight
      omega
    apply w.nontranslator
    refine repeats_from_clean_match w (firstHit_strict hj' lt) advance
      atI.virgin atJ.virgin jComplete ?_ same
    intro t lower upper
    rw [atI.coord]
    exact iForward t lower upper
  have card : (cleanRecords w n b k).card ≤
      (Finset.univ : Finset (Dir × (Fin k → Bool))).card := by
    refine Finset.card_le_card_of_injOn (fun i => signature w k (firstHit w i))
      (fun _ _ => Finset.mem_univ _) ?_
    intro i hi j hj same
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact False.elim (impossible hi hj lt same)
    · exact eq
    · exact False.elim (impossible hj hi gt same.symm)
  have dirCount : Fintype.card Dir = 4 := by decide
  simpa [Fintype.card_fun, dirCount] using card

private theorem crosses_down (w : Window) (height : ℤ) (lo hi : ℕ) (order : lo ≤ hi)
    (above : height ≤ w.q lo) :
    w.q hi < height → ∃ t, lo ≤ t ∧ t < hi ∧ w.q t = height ∧ w.q (t+1) = height-1 := by
  induction hi, order using Nat.le_induction with
  | base =>
      intro below
      omega
  | succ j localOrder ih =>
      intro below
      by_cases earlier : w.q j < height
      · obtain ⟨t, hlo, hhi, atLevel, afterStep⟩ := ih earlier
        exact ⟨t, hlo, by omega, atLevel, afterStep⟩
      · have move : -1 ≤ w.q (j+1) - w.q j := (project_step w.axis w.start j).1
        exact ⟨j, localOrder, by omega, by omega, by omega⟩

private theorem charge_exists (w : Window) (n b k i : ℕ)
    (hi : i ∈ returningRecords w n b k) :
    ∃ t ∈ deepSteps w n b, w.q t = recordHeight w i := by
  classical
  obtain ⟨inside, fast, returned⟩ := Finset.mem_filter.mp hi
  have returnWitness : ∃ j, firstHit w i + k ≤ j ∧ j < n ∧ w.q j < recordHeight w i := by
    unfold staysForward at returned
    push_neg at returned
    exact returned
  obtain ⟨j, jStart, jEnd, below⟩ := returnWitness
  have reached := recordFacts w n (i+b) (candidate_bounds inside).2
  have above : recordHeight w i ≤ w.q (firstHit w (i+b)) := by
    rw [reached.coord]
    unfold recordHeight
    omega
  obtain ⟨t, tStart, tEnd, atLevel, afterStep⟩ :=
    crosses_down w (recordHeight w i) (firstHit w (i+b)) j (fast.trans jStart) above below
  have frontier : recordHeight w (i+b) ≤ w.H (t+1) := by
    rw [← reached.front]
    exact (front_mono w.axis w.start w.ceiling) (by omega)
  refine ⟨t, ?_, atLevel⟩
  simp only [deepSteps, Finset.mem_filter, Finset.mem_range]
  unfold recordHeight at frontier atLevel afterStep
  exact ⟨by omega, by omega, by omega⟩

/-- Distinct levels cross from distinct coordinates, so each charged return
accounts for a different deep backward step. -/
private theorem return_bound (w : Window) (n b k : ℕ) :
    (returningRecords w n b k).card ≤ (deepSteps w n b).card := by
  let records := returningRecords w n b k
  have witness (i : ↥records) : ∃ t ∈ deepSteps w n b, w.q t = recordHeight w i.val :=
    charge_exists w n b k i.val i.property
  let charge (i : ↥records) : ↥(deepSteps w n b) :=
    ⟨Classical.choose (witness i), (Classical.choose_spec (witness i)).1⟩
  refine Finset.card_le_card_of_injective (f := charge) ?_
  intro i j same
  apply Subtype.ext
  have hi : w.q (charge i).val = recordHeight w i.val := (Classical.choose_spec (witness i)).2
  have hj : w.q (charge j).val = recordHeight w j.val := (Classical.choose_spec (witness j)).2
  rw [same, hj] at hi
  unfold recordHeight at hi
  omega

/-- Count integer levels through the final frontier. The omitted top band
costs at most b levels. Late, slow, clean and returning levels cover the rest. -/
theorem record_count_proved : RecordCountObligation := by
  intro w n b k hb _hk
  classical
  let pool := candidates w n b
  let late := lateRecords w n b k
  let slow := slowRecords w n b k
  let clean := cleanRecords w n b k
  let returns := returningRecords w n b k
  have cover : pool ⊆ ((late ∪ slow) ∪ clean) ∪ returns := by
    intro i hi
    change i ∈ candidates w n b at hi
    simp only [Finset.mem_union, late, slow, clean, returns, lateRecords, slowRecords,
      cleanRecords, returningRecords, Finset.mem_filter, hi, true_and]
    by_cases hLate : n < firstHit w i + k
    · exact Or.inl (Or.inl (Or.inl hLate))
    by_cases hSlow : firstHit w i + k < firstHit w (i+b)
    · exact Or.inl (Or.inl (Or.inr hSlow))
    by_cases hClean : staysForward w n k i
    · exact Or.inl (Or.inr ⟨by omega, hClean⟩)
    · exact Or.inr ⟨by omega, hClean⟩
  have poolSize : pool.card = recordGain w n - b := Finset.card_range _
  have contained := Finset.card_le_card cover
  have union1 := Finset.card_union_le ((late ∪ slow) ∪ clean) returns
  have union2 := Finset.card_union_le (late ∪ slow) clean
  have union3 := Finset.card_union_le late slow
  have lateSize : late.card ≤ k := late_bound w n b k
  have cleanSize : clean.card ≤ 4 * 2^k := clean_bound w n b k
  have returnSize : returns.card ≤ (deepSteps w n b).card := return_bound w n b k
  have raw : recordGain w n ≤ ((deepSteps w n b).card + (b + k + 4*2^k)) + slow.card := by
    omega
  have scaled := Nat.mul_le_mul_left k raw
  rw [Nat.mul_add] at scaled
  have bound := scaled.trans (Nat.add_le_add_left (slow_bound w n b k hb) _)
  have gainCast : (recordGain w n : ℝ) = gain w n := by
    unfold gain
    exact_mod_cast recordGain_cast w n
  rw [← gainCast]
  unfold deep
  exact_mod_cast bound

end Langton
