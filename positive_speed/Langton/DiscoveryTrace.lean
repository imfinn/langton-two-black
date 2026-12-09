import Langton.DiscoveryGraph

/-!
The finite chronology test is a necessary condition for an actual ant orbit.
The board may have arbitrary support in this file.
-/
namespace Langton.Discovery

def head (c : State) (t : ℕ) := (run c t).pos

private theorem recent {f : ℕ → Bool} {n j : ℕ}
    (h : (List.range n).reverse.find? f = some j) :
    j < n ∧ f j = true ∧ ∀ k, j < k → k < n → f k = false := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.find?_cons] at h
    cases he : f n with
    | true =>
      simp [he] at h
      subst j
      exact ⟨by omega, he, by intro k hk hn; omega⟩
    | false =>
      simp [he] at h
      obtain ⟨hj, hf, hl⟩ := ih h
      refine ⟨by omega, hf, ?_⟩
      intro k hk hn
      by_cases eq : k = n
      · exact eq ▸ he
      · exact hl k hk (by omega)

def previous (c : State) (t : ℕ) : Option ℕ :=
  (List.range t).reverse.find? fun j => head c j == head c t

def label (c : State) (t : ℕ) : Label :=
  (match previous c t with
   | none => .first
   | some 0 => .rootReturn
   | some (_+1) => .old, read c t)

theorem prev_some {c : State} {t j : ℕ} (h : previous c t = some j) :
    j < t ∧ head c j = head c t ∧ ∀ k, j < k → k < t → head c k ≠ head c t := by
  obtain ⟨hj, he, hm⟩ := recent h
  exact ⟨hj, by simpa using he, fun k h₁ h₂ => by simpa using hm k h₁ h₂⟩

theorem fresh_iff {c : State} {t : ℕ} :
    (label c t).1 = .first ↔ ∀ k, k < t → head c k ≠ head c t := by
  unfold label
  cases hp : previous c t with
  | none =>
    unfold previous at hp
    simpa [List.find?_eq_none] using hp
  | some j =>
    have h := prev_some hp
    have hn : ¬∀ k, k < t → head c k ≠ head c t := fun hh => hh j h.1 h.2.1
    cases j <;> simp [hn]

theorem root_iff {c : State} {t : ℕ} :
    (label c t).1 = .rootReturn ↔ previous c t = some 0 := by
  unfold label
  cases previous c t with
  | none => simp
  | some j => cases j <;> simp

theorem root_unique {c : State} {i t : ℕ}
    (h : (label c t).1 = .rootReturn) (hi : i < t) :
    (label c i).1 ≠ .rootReturn := by
  intro hh
  obtain ⟨_, he, hn⟩ := prev_some (root_iff.mp h)
  obtain ⟨hi₀, hie, _⟩ := prev_some (root_iff.mp hh)
  exact hn _ hi₀ hi (hie.symm.trans he)

theorem board_untouched {c : State} {a b : ℕ} {p : Point} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → head c k ≠ p) :
    (run c b).board p = (run c a).board p := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have hn := (h b hb (by omega)).symm
    change p ≠ (run c b).pos at hn
    simp only [run, step, if_neg hn]
    exact ih (fun k hk h' => h k hk (by omega))

theorem alternate {c : State} {i t : ℕ} (hi : i < t)
    (he : head c i = head c t) (hn : ∀ k, i < k → k < t → head c k ≠ head c t) :
    read c t = !(read c i) := by
  have eq := board_untouched (a := i+1) (b := t) (p := head c t) hi hn
  change (run c t).board (head c t) = !(read c i)
  rw [eq, ← he]
  simp [head, run, step, read]

private def axis : Dir → ℤ
  | .east | .west => 0
  | .north | .south => 1

private theorem parity (c : State) (n : ℕ) :
    ((head c n).1 + (head c n).2 + axis (run c n).dir) % 2 =
    (c.pos.1 + c.pos.2 + axis c.dir) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, next_dir]
    have em : head c (n+1) = head c n + vec (turn (read c n) (run c n).dir) := rfl
    rw [em]
    cases (run c n).dir <;> cases read c n <;>
      simp [turn, right, left, axis, vec] <;> omega

theorem same_axis {c : State} {i t : ℕ} (hp : head c i = head c t) :
    (run c i).dir = (run c t).dir ∨ (run c i).dir = reverseDir (run c t).dir := by
  have h := (parity c i).trans (parity c t).symm
  rw [hp] at h
  generalize (run c i).dir = a at h ⊢
  generalize (run c t).dir = b at h ⊢
  cases a <;> cases b <;> simp [axis, reverseDir] at h ⊢ <;> omega

def word (c : State) (s n : ℕ) : List Label := (List.range' s n).map (label c)

def visit (c : State) (p : Point) (t : ℕ) : Visit :=
  ⟨head c t - p, (run c t).dir, label c t⟩

theorem geometry_word (c : State) (s n : ℕ) (p : Point) :
    geometry (head c s - p) (run c s).dir (word c s n) =
      (List.range' s n).map (visit c p) := by
  induction n generalizing s with
  | zero => simp [word, geometry]
  | succ n ih =>
    have em : head c s - p + vec (turn (label c s).2 (run c s).dir) = head c (s+1) - p := by
      change head c s - p + vec (turn (read c s) (run c s).dir) =
        head c s + vec (turn (read c s) (run c s).dir) - p
      abel
    unfold word
    rw [List.range'_succ, List.map_cons, List.map_cons, geometry, em]
    exact congrArg (List.cons (visit c p s)) (ih (s+1))

def visits (c : State) (s n : ℕ) : List Visit :=
  (List.range' s n).map (visit c (head c s))

@[simp] theorem visits_length (c : State) (s n : ℕ) : (visits c s n).length = n := by
  simp [visits]

theorem visit_at {c : State} {s n i : ℕ} (hi : i < n) :
    (visits c s n)[i]! = visit c (head c s) (s+i) := by
  rw [getElem!_pos _ _ (by simpa using hi)]
  simp [visits]

private theorem available_of_prior {c : State} {s n u : ℕ} (hu : u ≤ s) :
    available (visits c s n) (head c u - head c s) = true := by
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have h : i+1 < n := by simp at hi; omega
  rw [List.getElem_tail, ← getElem!_pos, visit_at h]
  simp only [visit, Bool.not_eq_true', Bool.and_eq_false_imp, beq_iff_eq]
  intro hf
  simpa [ne_comm] using (fresh_iff.mp hf u (by omega))


theorem has_port {c : State} {s n i u : ℕ}
    (hp : previous c (s+i) = some u) (hu : u < s) :
    port (visits c s n) (visit c (head c s) (s+i)) (run c u).dir = true := by
  obtain ⟨hlt, he, hn⟩ := prev_some hp
  have color := alternate hlt he hn
  have hturn : (!(label c (s+i)).2) = read c u := by
    change (!(read c (s+i))) = read c u
    simp [color]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · cases u with
    | zero =>
      exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr (root_iff.mpr hp)))
    | succ j =>
      apply Bool.or_eq_true_iff.mpr
      right
      change available (visits c s n)
        (head c (s+i) - head c s - vec (run c (j+1)).dir) = true
      have em : head c (j+1) = head c j + vec (run c (j+1)).dir := rfl
      rw [← he, em, show head c j + vec (run c (j+1)).dir - head c s -
        vec (run c (j+1)).dir = head c j - head c s by abel]
      exact available_of_prior (by omega)
  · change available (visits c s n)
      (head c (s+i) - head c s + vec (turn (!(label c (s+i)).2) (run c u).dir)) = true
    rw [hturn, ← he, show head c u - head c s + vec (turn (read c u) (run c u).dir) =
      head c (u+1) - head c s by
        change _ = head c u + vec (turn (read c u) (run c u).dir) - head c s
        abel]
    exact available_of_prior hu

theorem passes {c : State} {s n i : ℕ} (hi : i < n)
    {rooted : Bool} (hr : rooted = true → s = 0) :
    allowedAt rooted (visits c s n) i = true := by
  let v := visits c s n
  let f := fun j : ℕ => v[j]!.pos == v[i]!.pos
  have eq (j : ℕ) (hj : j < n) :
      f j = true ↔ head c (s+j) = head c (s+i) := by
    unfold f v
    rw [visit_at hi, visit_at hj]
    simp [visit]
  unfold allowedAt
  dsimp only
  cases h : (List.range i).reverse.find? f with
  | some j =>
    obtain ⟨hji, hfj, hnone⟩ := recent h
    have he := (eq j (by omega)).mp hfj
    have hc := alternate (show s+j < s+i by omega) he (by
      intro k hk hl hpos
      have hf : f (k-s) = true := (eq _ (by omega)).mpr (by rwa [Nat.add_sub_cancel' (by omega : s ≤ k)])
      rw [hnone (k-s) (by omega) (by omega)] at hf
      contradiction)
    have hnf : (label c (s+i)).1 ≠ .first :=
      fun hz => fresh_iff.mp hz (s+j) (by omega) he
    change ((v[i]!.label.1 != .first) && (v[j]!.label.2 != v[i]!.label.2)) = true
    rw [show v[i]! = _ from visit_at hi, show v[j]! = _ from visit_at (by omega : j < n)]
    have col : (label c (s+i)).2 = !(label c (s+j)).2 := hc
    simp [visit, hnf, col]
  | none =>
    rw [List.find?_eq_none] at h
    change ((v[i]!.label.1 == .first) ||
      (!rooted && (port v v[i]! v[i]!.dir || port v v[i]! (reverseDir v[i]!.dir)))) = true
    rw [show v[i]! = _ from visit_at hi]
    apply Bool.or_eq_true_iff.mpr
    by_cases hf : (label c (s+i)).1 = .first
    · exact .inl (beq_iff_eq.mpr hf)
    right
    cases hp : previous c (s+i) with
    | none => simp [label, hp] at hf
    | some u =>
      obtain ⟨hlt, he, _⟩ := prev_some hp
      have hu : u < s := by
        by_contra! hh
        apply h (u-s) (by simp; omega)
        exact (eq _ (by omega)).mpr (by rwa [Nat.add_sub_cancel' hh])
      have hra : rooted = false := by
        cases hb : rooted with
        | false => rfl
        | true => have := hr hb; omega
      refine Bool.and_eq_true_iff.mpr ⟨by simp [hra], Bool.or_eq_true_iff.mpr ?_⟩
      have hport := has_port (n := n) hp hu
      rcases same_axis he with h₁ | h₂
      · rw [h₁] at hport
        exact .inl hport
      · rw [h₂] at hport
        exact .inr hport

theorem allowed_word (c : State) (s n : ℕ) (r : Bool) (h : r = true → s = 0) :
    allowed r (word c s n) = true := by
  apply List.any_eq_true.mpr
  refine ⟨(run c s).dir, by cases (run c s).dir <;> simp, ?_⟩
  have hv := geometry_word c s n (head c s)
  rw [sub_self] at hv
  simp only [hv, List.all_eq_true, List.mem_range]
  intro i hi
  simp [word] at hi
  exact passes hi h

end Langton.Discovery
