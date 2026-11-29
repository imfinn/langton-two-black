import ShortestHighway.Window
import ShortestHighway.OracleBounds

/-! Low-admission witnesses on arbitrarily distant, initially virgin cuts for
a putative short period. All choices below refer to an actual ant run. -/
namespace Highway.Crossing

/-- Choose the positive orientation of a maximal displacement coordinate. -/
theorem dominant_coordinate {s o P v} (finite : FinitePaint s) (tr : Translates s o P v) :
    ∃ a : Dir, 2 ≤ coord a v ∧ -coord a v ≤ coord (a.turn true) v ∧
      coord (a.turn true) v ≤ coord a v := by
  obtain ⟨d,hd⟩ := large_coordinate finite tr
  cases d <;> simp only [coord] at hd
  all_goals
    by_cases e : 2 ≤ v.1 ∧ -v.1 ≤ v.2 ∧ v.2 ≤ v.1
    · exact ⟨.east, e⟩
    by_cases w : 2 ≤ -v.1 ∧ v.1 ≤ -v.2 ∧ -v.2 ≤ -v.1
    · exact ⟨.west,w.1,by simp only [Dir.turn,coord]; omega,w.2.2⟩
    by_cases n : 2 ≤ v.2 ∧ -v.2 ≤ -v.1 ∧ -v.1 ≤ v.2
    · exact ⟨.north,n⟩
    exact ⟨.south,by simp only [coord]; omega,by simp only [Dir.turn,coord]; omega,
      by simp only [Dir.turn,coord]; omega⟩

private theorem crosses_slowly (a : Dir) (s : State) (t : Nat) :
    coord a (run s (t+1)).pos ≤ coord a (run s t).pos + 1 := by
  change coord a ((run s (t+1)).dir.move (run s t).pos) ≤ _
  cases a <;> cases (run s (t+1)).dir <;> simp [coord,Dir.move] <;> omega

theorem travel_bound (a : Dir) (s : State) (t : Nat) :
    coord a (run s t).pos ≤ coord a s.pos + (t : Int) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have h := crosses_slowly a s t
    omega

private theorem first_true (Q : Nat → Prop) (n : Nat) (h : Q n) :
    ∃ t ≤ n, Q t ∧ ∀ j < t, ¬ Q j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h' : ∃ j < n, Q j
    · obtain ⟨j,hj,hQ⟩ := h'
      obtain ⟨k,hk,hQk,hfirst⟩ := ih j hj hQ
      exact ⟨k,by omega,hQk,hfirst⟩
    · exact ⟨n,Nat.le_refl _,h,fun j hj hQ => h' ⟨j,hj,hQ⟩⟩

private theorem first_at_cut (a : Dir) (s : State) (c : Int) (n : Nat)
    (h0 : coord a s.pos < c) (hn : c ≤ coord a (run s n).pos) :
    ∃ t ≤ n, coord a (run s t).pos = c ∧ ∀ j < t, coord a (run s j).pos < c := by
  obtain ⟨t,ht,high,below⟩ := first_true (fun j => c ≤ coord a (run s j).pos) n hn
  have lt (j : Nat) (hj : j < t) := Int.lt_of_not_ge (below j hj)
  refine ⟨t,ht,?_,lt⟩
  cases t with
  | zero => exact False.elim ((Int.not_le.mpr h0) high)
  | succ t => have z := lt t (by omega)
              have h := crosses_slowly a s t
              omega

private theorem admissions_mono (a : Dir) (s : State) (c : Int) (t n : Nat) (h : t ≤ n) :
    (admissions a s t).count c ≤ (admissions a s n).count c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    specialize ih (by omega)
    rw [←Nat.add_assoc,admissions]
    split
    · rw [List.count_cons]; split <;> omega
    · exact ih

/-- Every desired depth on some sufficiently remote cut is reached on or before
the thirteenth admission to that cut. The first entry is after onset. The
parameter m is arbitrary, and every pre-entry position is strictly outside. -/
theorem short_low_admissions {s o P v} (finite : FinitePaint s) (tr : Translates s o P v)
    (short : P ≤ 104) :
    ∃ a : Dir, 2 ≤ coord a v ∧ (-coord a v ≤ coord (a.turn true) v ∧
      coord (a.turn true) v ≤ coord a v) ∧
    ∀ (m depth : Int), 0 ≤ depth →
      ∃ (c : Int) (start stop : Nat), m < c ∧ o ≤ start ∧ start ≤ stop ∧
      (∀ q, c ≤ coord a q → s.board q = false) ∧
      coord a (run s start).pos = c ∧ (∀ t < start, coord a (run s t).pos < c) ∧
      coord a (run s stop).pos = c+depth ∧
      (∀ t < stop, coord a (run s t).pos < c+depth) ∧
      (admissions a s stop).count c ≤ 13 := by
  obtain ⟨a,ha,dom⟩ := dominant_coordinate finite tr
  refine ⟨a,ha,dom,?_⟩
  intro m depth positive
  obtain ⟨seed,hs,hb⟩ := finite_bound finite a
  let M := max m (seed+(o:Int))
  have M1 : m ≤ M := Int.le_max_left _ _
  have M2 : seed+(o:Int) ≤ M := Int.le_max_right _ _
  have reach : ∃ (t : Nat) (c : Int), M < c ∧ c+depth ≤ coord a (run s t).pos ∧
      (admissions a s t).count c ≤ 13 := by
    apply Classical.byContradiction
    intro no
    have fa := affine_of_admissions_axis (s := s) (count := 14) (depth := depth) a M
      (fun t c above deep => Nat.le_of_not_gt (fun low => no ⟨t,c,above,by omega,by omega⟩))
    have bad := slope_of_affine tr a 54 fa
    omega
  obtain ⟨t,c,hc,deep,low⟩ := reach
  obtain ⟨stop,hto,hD,priorD⟩ := first_at_cut a s (c+depth) t (by omega) deep
  obtain ⟨start,hts,hS,priorS⟩ := first_at_cut a s c stop (by omega) (by omega)
  have bound := travel_bound a s start
  refine ⟨c,start,stop,by omega,by omega,hts,?_,hS,priorS,hD,priorD,?_⟩
  · intro q hq
    cases e : s.board q with
    | false => rfl
    | true => have := hb q e; omega
  · exact Nat.le_trans (admissions_mono a s c stop t hto) low

end Highway.Crossing
