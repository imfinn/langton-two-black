import Langton.Window

/-! A finite observation can force a permanent translation. The list associated
to a cut records the departure point of every forward crossing, newest first.
The remote side is compared only where the path actually needs it. -/
namespace Langton.Ingress

abbrev x (a : Dir) (s : State) (n : ℕ) := project a (run s n).pos

def Entry (a : Dir) (s : State) (c : ℤ) (i : ℕ) : Prop :=
  x a s i = c ∧ x a s (i+1) = c+1

instance (a : Dir) (s : State) (c : ℤ) (i : ℕ) : Decidable (Entry a s c i) := by
  unfold Entry
  infer_instance

def visits (a : Dir) (s : State) (c : ℤ) : ℕ → List Point
  | 0 => []
  | i+1 => if Entry a s c i then (run s i).pos :: visits a s c i else visits a s c i

def gaps : List Point → List Point
  | [] => []
  | [_] => []
  | p :: q :: ps => (p-q) :: gaps (q :: ps)

variable {a : Dir} {s : State} {c d : ℤ} {m n : ℕ}

theorem no_entry (h : ∀ i < n, ¬ Entry a s c i) : visits a s c n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [visits, if_neg (h n (by omega)), ih (fun i hi => h i (by omega))]

theorem last_entry (hit : ∃ i < n, Entry a s c i) :
    ∃ i < n, Entry a s c i ∧ (∀ j, i < j → j < n → ¬ Entry a s c j) ∧
      visits a s c n = (run s i).pos :: visits a s c i := by
  induction n with
  | zero => simp at hit
  | succ n ih =>
    by_cases h : Entry a s c n
    · exact ⟨n, by omega, h, by intros; omega, by rw [visits, if_pos h]⟩
    obtain ⟨k, hk, he⟩ := hit
    have hkn : k < n := by
      by_contra! l
      have : k = n := by omega
      subst k
      exact h he
    obtain ⟨i, hi, e, last, v⟩ := ih ⟨k,hkn,he⟩
    refine ⟨i, by omega, e, ?_, by rw [visits, if_neg h, v]⟩
    intro j hij hj
    by_cases hjn : j = n
    · exact hjn.symm ▸ h
    exact last j hij (by omega)

theorem stays_back (hm : x a s m ≤ c) (ord : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → ¬ Entry a s c i) : x a s n ≤ c := by
  induction n, ord using Nat.le_induction with
  | base => exact hm
  | succ i hmi ih =>
    have b := ih (fun j hj hj' => h j hj (by omega))
    have step := project_step a s i
    have ne := h i hmi (by omega)
    unfold Entry x at *
    omega

theorem exists_entry (h0 : x a s 0 ≤ c) (hn : c < x a s n) :
    ∃ i < n, Entry a s c i := by
  by_contra! h
  exact not_le_of_gt hn (stays_back h0 (Nat.zero_le _) (fun i _ hi => h i hi))

def Same (a : Dir) (c : ℤ) (v : Point) (u w : State) :=
  ∀ z, c < project a z → u.board z = w.board (z+v)

def Aligned (a : Dir) (c : ℤ) (v : Point) (u w : State) :=
  Same a c v u w ∧ w.pos = u.pos + v ∧ w.dir = u.dir

variable {u w : State} {v : Point}

theorem forward_step (h : Aligned a c v u w) (hg : c < project a u.pos) :
    Aligned a c v (step u) (step w) := by
  obtain ⟨same, hp, hd⟩ := h
  have readEq := same u.pos hg
  simp only [Aligned, Same, step, hp, hd, ← readEq, add_left_inj, and_true]
  exact ⟨fun z hz => by rw [same z hz], by abel⟩

theorem untouched (hm : x a s m ≤ c) (ord : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → ¬ Entry a s c i) (z : Point) (hz : c < project a z) :
    (run s n).board z = (run s m).board z := by
  induction n, ord using Nat.le_induction with
  | base => rfl
  | succ i hmi ih =>
    have rest := fun j hj (hj' : j < i) => h j hj (by omega)
    have b := stays_back hm hmi rest
    have ne : z ≠ (run s i).pos := by rintro rfl; exact not_le_of_gt hz b
    simpa only [run, step, if_neg ne] using ih rest

theorem outside_segment {m n : ℕ} (h : Aligned a c v (run s m) (run s n))
    {p q : ℕ} (hm : m ≤ p) (hn : n ≤ q) (hd : c + project a v = d)
    (hp : x a s p ≤ c) (hq : x a s q ≤ d)
    (h1 : ∀ i, m ≤ i → i < p → ¬ Entry a s c i)
    (h2 : ∀ i, n ≤ i → i < q → ¬ Entry a s d i) :
    Same a c v (run s p) (run s q) := by
  by_cases inside : c < x a s m
  · have inside' : d < x a s n := by
      unfold x at *
      rw [h.2.1, map_add]
      omega
    have ml : m < p := lt_of_le_of_ne hm (by rintro rfl; omega)
    have nl : n < q := lt_of_le_of_ne hn (by rintro rfl; omega)
    exact outside_segment (m := m+1) (n := n+1) (forward_step h inside)
      ml nl hd hp hq
      (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
  · have outside' : x a s n ≤ d := by
      unfold x at *
      rw [h.2.1, map_add]
      omega
    intro z hz
    rw [untouched (le_of_not_gt inside) hm h1 z hz, untouched outside' hn h2 (z+v)
      (by rw [map_add]; omega)]
    exact h.1 z hz
termination_by p-m
decreasing_by omega

theorem entry_dir (e : Entry a s c m) : (run s (m+1)).dir = a := by
  have pos : (run s (m+1)).pos = (run s m).pos + vec (run s (m+1)).dir := rfl
  unfold Entry x at e
  rw [pos, map_add] at e
  have h : project a (vec (run s (m+1)).dir) = 1 := by omega
  generalize (run s (m+1)).dir = dir at *
  cases a <;> cases dir <;> first | rfl | contradiction

theorem align_entry (e : Entry a s c m) (f : Entry a s d n)
    (b : Same a c v (run s m) (run s n))
    (p : (run s n).pos = (run s m).pos + v) :
    Aligned a c v (run s (m+1)) (run s (n+1)) := by
  refine ⟨?_, ?_, (entry_dir f).trans (entry_dir e).symm⟩
  · intro z hz
    have ne : z ≠ (run s m).pos := by rintro rfl; exact hz.ne (e.1.symm)
    simp only [run, step, p, add_left_inj, if_neg ne]
    exact b z hz
  · change (run s n).pos + vec (run s (n+1)).dir =
      (run s m).pos + vec (run s (m+1)).dir + v
    rw [p, entry_dir e, entry_dir f]
    abel

theorem same_of_visits {m n : ℕ} (hc : Admissible a s c) (hd : Admissible a s d)
    (hs : c + project a v = d) (hm : x a s m ≤ c) (hn : x a s n ≤ d)
    (eq : visits a s d n = (visits a s c m).map (· + v)) :
    Same a c v (run s m) (run s n) := by
  by_cases hit : ∃ i < m, Entry a s c i
  · obtain ⟨i, hi, e, last, vi⟩ := last_entry hit
    have hit' : ∃ j < n, Entry a s d j := by
      by_contra! empty
      simp [no_entry empty, vi] at eq
    obtain ⟨j, hj, f, last', vj⟩ := last_entry hit'
    rw [vi, vj, List.map_cons, List.cons.injEq] at eq
    have b := same_of_visits (m := i) (n := j) hc hd hs e.1.le f.1.le eq.2
    exact outside_segment (align_entry e f b eq.1) hi hj hs hm hn last last'
  · push_neg at hit
    have hit' : ∀ j < n, ¬Entry a s d j := by
      intro j hj e
      obtain ⟨_, _, _, _, vj⟩ := last_entry ⟨j,hj,e⟩
      simp [no_entry hit, vj] at eq
    intro z hz
    have hz' : d < project a (z+v) := by rw [map_add]; omega
    rw [untouched (m:=0) hc.1 (Nat.zero_le _) (fun i _ => hit i) z hz,
      untouched (m:=0) hd.1 (Nat.zero_le _) (fun i _ => hit' i) (z+v) hz', run]
    have white (b : ℤ) (h : Admissible a s b) (p : Point) (hp : b < project a p) :
        s.board p = false := Bool.eq_false_iff.mpr (fun he => not_le_of_gt hp (h.2 p he))
    rw [white _ hc _ hz, white _ hd _ hz']
termination_by m

end Langton.Ingress

namespace Langton.Ingress

variable {a : Dir} {s : State} {c d : ℤ} {m n : ℕ} {v : Point}

theorem align_pump (h : Aligned a c v (run s m) (run s n))
    (mn : m < n) (hv : 0 < project a v)
    (path : ∀ k, m ≤ k → k < n → c < x a s k) :
    TranslatesFrom (run s m) (n-m) v := by
  have all (k : ℕ) : Aligned a c v (run s (m+k)) (run s (n+k)) ∧ c < x a s (m+k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hh : Aligned a c v (run s (m+k)) (run s (n+k)) := by
        cases k with
        | zero => exact h
        | succ k =>
          have prev := ih k (by omega)
          exact forward_step prev.1 prev.2
      refine ⟨hh, ?_⟩
      by_cases early : m+k < n
      · exact path _ (by omega) early
      let j := m+k-n
      have prev := ih j (by dsimp [j]; omega)
      have p := prev.1.2.1
      have b := prev.2
      rw [show n+j = m+k by dsimp [j]; omega] at p
      unfold x at b ⊢
      rw [p, map_add]
      omega
  refine ⟨by omega, ?_, ?_⟩
  · rintro rfl
    simp at hv
  intro k
  obtain ⟨⟨eq, pos, dir⟩, inside⟩ := all k
  unfold read
  rw [← run_add, ← run_add, show m+(n-m+k) = n+k by omega]
  exact ⟨pos, dir, by rw [pos]; exact (eq _ inside).symm⟩

theorem map_of_gaps {p q : Point} {l r : List Point}
    (eq : gaps (p :: l) = gaps (q :: r)) (hp : q = p+v) :
    r = l.map (· + v) := by
  induction l generalizing p q r with
  | nil => cases r <;> simp_all [gaps]
  | cons a l ih =>
    cases r with
    | nil => simp [gaps] at eq
    | cons b r =>
      simp only [gaps, List.cons.injEq] at eq
      have e : b = a + v := by
        calc
          b = q - (q - b) := by abel
          _ = q - (p - a) := by rw [eq.1]
          _ = a + v := by rw [hp]; abel
      rw [List.map_cons, ih eq.2 e, e]

/-- A single finite observation of two matching cut histories forces a true
nonzero translating tail. The witness starts at the final first-cut entrance
through this observation, and its first period ends by the observation. -/
theorem matching_cuts (hc : Admissible a s c) (cd : c < d) (past : d < x a s n)
    (eq : gaps (visits a s c n) = gaps (visits a s d n)) :
    ∃ i P : ℕ, ∃ v : Point, i+P ≤ n ∧ project a v = d-c ∧
      TranslatesFrom (run s i) P v := by
  have hd : Admissible a s d := ⟨hc.1.trans cd.le, fun z hz => (hc.2 z hz).trans cd.le⟩
  obtain ⟨i, hi, e, last, vi⟩ := last_entry (exists_entry (c:=c) hc.1 (cd.trans past))
  obtain ⟨j, hj, f, lastD, vj⟩ := last_entry (exists_entry (c:=d) hd.1 past)
  let v := (run s j).pos - (run s i).pos
  have hv : project a v = d-c := by
    dsimp [v]
    rw [map_sub, show project a (run s j).pos = d from f.1,
      show project a (run s i).pos = c from e.1]
  have pos : (run s j).pos = (run s i).pos + v := by dsimp [v]; abel
  rw [vi, vj] at eq
  have same := same_of_visits (m:=i) (n:=j) hc hd (by rw [hv]; omega : c + project a v = d)
    e.1.le f.1.le (map_of_gaps eq pos)
  have hforw (k : ℕ) (hik : i < k) (hkn : k ≤ n) : c < x a s k := by
    by_contra! h
    have le := stays_back h hkn (fun t ht => last t (by omega))
    omega
  have ij : i < j := by
    have behind (k : ℕ) (hjk : j < k) (hkn : k ≤ n) : d < x a s k := by
      by_contra! h
      have le := stays_back h hkn (fun t ht => lastD t (by omega))
      omega
    have ei := e.1
    have fj := f.1
    by_contra! le
    rcases le.eq_or_lt with rfl | h
    · omega
    · have := behind i h hi.le
      omega
  refine ⟨i+1, (j+1)-(i+1), v, by omega, hv,
    align_pump (align_entry e f same pos) (by omega) (by omega) ?_⟩
  intro k hik hkj
  exact hforw k hik (by omega)

end Langton.Ingress
