import Langton.DiscoveryTrace
import Langton.DiscoveryDeficitGraph

/-! A true new level forces a charge in the 13-read graph. -/
namespace Langton.Discovery.Deficit

theorem level_sub (f : Normal) (x y : Point) : level f (x-y) = level f x - level f y := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [level] <;> omega

theorem level_succ (f : Normal) (c : State) (n : ℕ) :
    level f (head c (n+1)) ≤ level f (head c n) + 1 := by
  change level f (head c n + vec (run c (n+1)).dir) ≤ _
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> cases (run c (n+1)).dir <;> simp [level, vec] <;> omega

def Record (c : State) (f : Normal) (n : ℕ) : Prop :=
  ∀ t < n, level f (head c t) < level f (head c n)

private theorem earlier_port {c : State} {s i u : ℕ} {f : Normal}
    (hp : previous c (s+i) = some u) (hu : u < s)
    (hn : (label c (s+i)).1 ≠ .rootReturn) (rec : Record c f (s+3)) :
    lowPort (visits c s 13) f (level f (head c (s+3)-head c s))
      (visit c (head c s) (s+i)) (run c u).dir = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, has_port hp hu⟩
  obtain ⟨hlt, he, hprev⟩ := prev_some hp
  have hturn : (!(label c (s+i)).2) = read c u := by
    change (!(read c (s+i))) = read c u
    simp [alternate hlt he hprev]
  simp only [visit, hturn]
  constructor
  · cases u with
    | zero => exact False.elim (hn (root_iff.mpr hp))
    | succ j =>
      have em : head c (j+1) = head c j + vec (run c (j+1)).dir := rfl
      rw [← he, em, show head c j + vec (run c (j+1)).dir - head c s -
        vec (run c (j+1)).dir = head c j - head c s by abel]
      rw [level_sub, level_sub]
      exact sub_lt_sub_right (rec j (by omega)) _
  · rw [← he, show head c u - head c s + vec (turn (read c u) (run c u).dir) =
        head c (u+1) - head c s by
          change _ = head c u + vec (turn (read c u) (run c u).dir) - head c s
          abel]
    rw [level_sub, level_sub]
    exact sub_lt_sub_right (rec (u+1) (by omega)) _

def Clean (c : State) (s : ℕ) : Prop :=
  ∀ i < 13, label c (s+i) ∈ plain

private theorem earlier_at {c : State} {s i : ℕ} {f : Normal}
    (hi : i < 13) (hc : Clean c s) (rec : Record c f (s+3)) :
    lowAt (visits c s 13) f (level f (head c (s+3)-head c s)) i = true := by
  unfold lowAt
  dsimp only
  rw [visit_at hi]
  apply Bool.or_eq_true_iff.mpr
  by_cases hf : (label c (s+i)).1 = .first
  · exact .inl (Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr hf)))
  cases hp : previous c (s+i) with
  | none => simp [label, hp] at hf
  | some u =>
    obtain ⟨hlt, he, _⟩ := prev_some hp
    by_cases hu : u < s
    · have hn : (label c (s+i)).1 ≠ .rootReturn := by
        have hs := hc i hi
        simp [plain] at hs
        rcases hs with h|h|h <;> simp [h]
      have hport := earlier_port hp hu hn rec
      right
      apply Bool.and_eq_true_iff.mpr
      constructor
      · apply decide_eq_true
        simp only [visit, level_sub, ← he]
        exact sub_lt_sub_right (rec u (by omega)) _
      · apply Bool.or_eq_true_iff.mpr
        rcases same_axis he with h₁ | h₂
        · rw [h₁] at hport
          exact .inl hport
        · rw [h₂] at hport
          exact .inr hport
    · left
      apply Bool.or_eq_true_iff.mpr
      right
      apply List.any_eq_true.mpr
      refine ⟨u-s, List.mem_range.mpr (by omega), ?_⟩
      rw [visit_at (by omega : u-s < 13)]
      simp [visit, Nat.add_sub_cancel' (by omega : s ≤ u), he]

theorem charged {c : State} {s : ℕ} {f : Normal}
    (hc : Clean c s) (rec : Record c f (s+3)) : charge (word c s 13) = true := by
  apply List.any_eq_true.mpr
  refine ⟨(run c s).dir, by cases (run c s).dir <;> simp, ?_⟩
  have hv : geometry 0 (run c s).dir (word c s 13) = visits c s 13 := by
    simpa [visits] using geometry_word c s 13 (head c s)
  rw [hv]
  apply List.any_eq_true.mpr
  have hm : f ∈ normals := by
    rcases f with ⟨a,b⟩
    cases a <;> cases b <;> simp [normals]
  refine ⟨f, hm, ?_⟩
  unfold possible
  rw [visit_at (by decide : 3 < 13)]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    have hh := List.mem_range.mp hi
    apply decide_eq_true
    rw [visit_at (by omega : i < 13)]
    simp only [visit, level_sub]
    exact sub_lt_sub_right (rec (s+i) (by omega)) _
  · exact List.all_eq_true.mpr fun _ hi => earlier_at (List.mem_range.mp hi) hc rec

private theorem extend_word {c : State} {s a b : ℕ}
    (hc : Clean c s) (he : a+b = 13) : word c s 13 ∈ extend b (word c s a) := by
  induction b generalizing a with
  | zero =>
    simp only [Nat.add_zero] at he
    subst a
    simp [extend]
  | succ b ih =>
    rw [extend, List.mem_flatMap]
    refine ⟨label c (s+a), hc a (by omega), ?_⟩
    have hw : word c s a ++ [label c (s+a)] = word c s (a+1) := by
      simp [word, List.range'_concat]
    simp only [hw, allowed_word c s (a+1) false (by simp), if_true]
    exact ih (by omega)

theorem local_check {c : State} {s : ℕ} {t : Cost}
    (ht : checks t = true) (hc : Clean c s) :
    ((if (label c (s+12)).1 = .first then 2 else -2) +
      (if charge (word c s 13) then 1 else 0)) + price t (word c (s+1) 12) ≤
        price t (word c s 12) := by
  have hm : edge (word c s 13) ∈ edges :=
    List.mem_map_of_mem (by simpa [word] using
      (extend_word (a := 0) (b := 13) hc (by decide)))
  have he := of_decide_eq_true (List.all_eq_true.mp ht _ hm)
  have ha : (word c s 13).take 12 = word c s 12 := by
    have hw : word c s 13 = word c s 12 ++ [label c (s+12)] := by
      simp only [word, List.range'_concat, List.map_append, List.map_singleton]
    rw [hw, List.take_append_of_le_length (by simp [word]), List.take_of_length_le (by simp [word])]
  have hb : (word c s 13).drop 1 = word c (s+1) 12 := by
    simp only [word, List.range'_succ, List.map_cons, List.drop_succ_cons, List.drop_zero]
  have hz : (word c s 13)[12]! = label c (s+12) := by
    rw [getElem!_pos _ _ (by simp [word])]
    simp [word]
  simpa only [edge, ha, hb, hz, beq_iff_eq] using he

end Langton.Discovery.Deficit
