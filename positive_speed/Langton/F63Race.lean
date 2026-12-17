import Langton.F63Clock

/-! # F63 §2. Qualitative termination from bounded paid ages

Only Black sites with a future read need to be retained at a cut.
After the last first-read Black call, a bound on paid lifetimes puts every
such site in a fixed square. Equal headings and equal clipped masks then
give equal relative futures. Escape rules out a zero-displacement cycle.
-/

namespace Langton.F63

/-- Beyond a finite date every actual Black read has an earlier visit. -/
theorem founders_finish (c : State) (hf : FiniteInk c) :
    ∃ T : ℕ, ∀ i, T ≤ i → read c i = true →
      ∃ j, j < i ∧ (run c j).pos = (run c i).pos := by
  classical
  have each (p : Point) : ∃ n : ℕ, ∀ i, n ≤ i → (run c i).pos = p →
      ∃ j, j < i ∧ (run c j).pos = p := by
    by_cases used : ∃ j, (run c j).pos = p
    · obtain ⟨j,hj⟩ := used
      exact ⟨j+1,fun _ hi _ => ⟨j,hi,hj⟩⟩
    · exact ⟨0,fun i _ hi => (used ⟨i,hi⟩).elim⟩
  choose n hn using each
  refine ⟨hf.toFinset.sup n, ?_⟩
  intro i hi black
  by_contra! first
  have eq := unchanged c _ (Nat.zero_le i) (fun j _ hj => first j hj)
  have ink : c.board (run c i).pos = true := eq.symm.trans black
  have mem : (run c i).pos ∈ hf.toFinset := hf.mem_toFinset.mpr ink
  obtain ⟨j,lt,pos⟩ := hn _ i ((Finset.le_sup (f:=n) mem).trans hi) rfl
  exact first j lt pos

/-- Data for an actual preceding White write, using the *last* earlier visit. -/
theorem previous_white (c : State) (i : ℕ) (black : read c i = true)
    (seen : ∃ j, j < i ∧ (run c j).pos = (run c i).pos) :
    ∃ w, w < i ∧ (run c w).pos = (run c i).pos ∧ read c w = false ∧
      ∀ j, w < j → j < i → (run c j).pos ≠ (run c i).pos := by
  let visits := (Finset.range i).filter fun j => (run c j).pos = (run c i).pos
  obtain ⟨j,lt,p⟩ := seen
  have ne : visits.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,p⟩⟩
  let w := visits.max' ne
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp (visits.max'_mem ne)
  have lt : w < i := Finset.mem_range.mp mem
  have gap (a : ℕ) (h : w < a) (hi : a < i) : (run c a).pos ≠ (run c i).pos := by
    intro e
    exact not_le_of_gt h (Finset.le_max' visits a
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,e⟩))
  refine ⟨w,lt,eq,?_,gap⟩
  have after : (run c (w+1)).board (run c i).pos = true :=
    (unchanged c _ lt gap).symm.trans black
  change (run c w).pos = (run c i).pos at eq
  simpa [run,step,read,eq] using after

/-- Only the opening Black sites that will actually be read must be nearby.
The condition is on lifetimes with paid erasers, regardless of the number
of permanent black cells or the duration before the first usable cut. -/
theorem late_mask_bound (c : State) (hf : FiniteInk c) (b T : ℕ)
    (late : ∀ i, T ≤ i → ∀ w, w < i → (run c w).pos = (run c i).pos →
      read c w = false → (∀ j, w < j → j < i → (run c j).pos ≠ (run c i).pos) →
      i ≤ w+b) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ i, (run c t).board (run (run c t) i).pos = true →
      sup (run (run c t) i).pos (run c t).pos ≤ b := by
  obtain ⟨T', paid⟩ := founders_finish c hf
  refine ⟨max T T',?_⟩
  intro t ht i
  rw [← run_add]
  intro black
  obtain ⟨r,lo,_,eq,clear⟩ := first_in c t (t+i) (by omega)
  rw [← eq] at black ⊢
  have br : read c r = true := (unchanged c _ lo clear).trans black
  obtain ⟨w,lt,site,white,gap⟩ := previous_white c r br (paid r (by omega) br)
  have earlier : w < t := lt_of_not_ge fun ge => clear w ge lt site
  have := late r (by omega) w lt site white gap
  exact (sup_run c t r lo).trans (by omega)


/-- Two cuts agreeing after clipping have identical relative futures. -/
theorem same_mask_prefix (s u : State) (b : ℕ) (e : encode b s = encode b u)
    (hs : ∀ i, s.board (run s i).pos = true → sup (run s i).pos s.pos ≤ b)
    (hu : ∀ i, u.board (run u i).pos = true → sup (run u i).pos u.pos ≤ b)
    (n : ℕ) : Prefix s u n := by
  have p := clipped_prefix s n b (fun i _ => hs i)
  have q := clipped_prefix u n b (fun i _ => hu i)
  rw [e] at p
  refine ⟨fun i hi => ?_, fun i hi => (p.2 i hi).trans (q.2 i hi).symm⟩
  exact ⟨(p.1 i hi).1.trans (q.1 i hi).1.symm, (p.1 i hi).2.trans (q.1 i hi).2.symm⟩

/-- Equality of relative futures implies a nonzero headed translation.
No assumption on finite support or on the direction of drift is used. -/
theorem translates_of_prefix (s : State) (P : ℕ) (hP : 0 < P)
    (a : ∀ n, Prefix s (run s P) n) :
    TranslatesFrom s P (relPos s P) := by
  have disp (i : ℕ) : (run s (P+i)).pos = (run s i).pos + relPos s P := by
    have eq := relPos_shift s P i
    rw [← ((a i).1 i le_rfl).1] at eq
    unfold relPos at eq ⊢
    rw [sub_eq_iff_eq_add.mp eq]
    abel
  refine ⟨hP,?_,?_⟩
  · intro zero
    have bounded (n : ℕ) : escapeRadius s n ≤ P := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases small : n < P
        · exact (escapeRadius_le_time s n).trans small.le
        · have e := disp (n-P)
          rw [Nat.add_sub_of_le (by omega : P ≤ n),zero,add_zero] at e
          unfold escapeRadius relPos
          rw [e]
          exact ih _ (by omega)
    obtain ⟨n,hu⟩ := escapeRadius_unbounded s P
    exact not_le_of_gt hu (bounded n)
  · intro j
    refine ⟨disp j,?_,?_⟩
    · rw [run_add]
      exact ((a j).1 j le_rfl).2.symm
    · simpa only [read, run_add] using ((a (j+1)).2 j (by omega)).symm

/-- Infinitely many late cuts in one bounded radius class suffice, even
if no control on the other cuts is known. -/
theorem translates_of_many_masks (c : State) (b : ℕ) (dates : ℕ → ℕ)
    (order : StrictMono dates)
    (within : ∀ t i, (run c (dates t)).board (run (run c (dates t)) i).pos = true →
      sup (run (run c (dates t)) i).pos (run c (dates t)).pos ≤ b) :
    EventuallyTranslating c := by
  classical
  let f := fun t => encode b (run c (dates t))
  obtain ⟨u,v,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨i,j,lt,same⟩ : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨u,v,h,eq⟩
    · exact ⟨v,u,h,eq.symm⟩
  have ord := order lt
  refine ⟨dates i, dates j - dates i, _, translates_of_prefix _ _ (by omega) ?_⟩
  intro n
  rw [← run_add, Nat.add_sub_of_le ord.le]
  exact same_mask_prefix _ _ b same (within i) (within j) n

/-- A bound on the duration of actual White-to-next-Black versions ending
after T suffices for eventual nonzero translation of a finite seed. -/
theorem translates_of_late_bound (c : State) (hf : FiniteInk c) (b T : ℕ)
    (late : ∀ i, T ≤ i → ∀ w, w < i → (run c w).pos = (run c i).pos →
      read c w = false → (∀ j, w < j → j < i → (run c j).pos ≠ (run c i).pos) →
      i ≤ w+b) : EventuallyTranslating c := by
  obtain ⟨t₀,h⟩ := late_mask_bound c hf b T late
  exact translates_of_many_masks c b (fun t => t₀+t) (by intro i j lt; dsimp; omega)
    (fun t => h (t₀+t) (by omega))

end Langton.F63

