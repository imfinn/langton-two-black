import Langton.Ingress

/-! Versions of the frontier bookkeeping from Window and FixedBlock
for finite observations. The ant is allowed to be a translator. -/
namespace Langton.Ingress

structure View where
  axis : Dir
  start : State
  ceiling : ℤ
  admissible : Admissible axis start ceiling

def View.H (w : View) := front w.axis w.start w.ceiling

def View.q (w : View) (n : ℕ) : ℤ := project w.axis (run w.start n).pos

def gain (w : View) (n : ℕ) : ℝ := ((w.H n - w.ceiling : ℤ) : ℝ)

theorem gain_nonneg (w : View) (n : ℕ) : 0 ≤ gain w n := by
  have h := front_mono w.axis w.start w.ceiling (Nat.zero_le n)
  change w.ceiling ≤ w.H n at h
  unfold gain
  exact_mod_cast (sub_nonneg.mpr h)

theorem gain_le (w : View) (n : ℕ) : gain w n ≤ (n:ℝ) := by
  have h := front_upper w.admissible n
  have h' : w.H n - w.ceiling ≤ (n:ℤ) := by
    change w.H n ≤ w.ceiling + (n:ℤ) at h
    omega
  unfold gain
  exact_mod_cast h'

def View.suffix (w : View) (u : ℕ) : View where
  axis := w.axis
  start := run w.start u
  ceiling := w.H u
  admissible := ⟨head_le_front w.admissible u, ink_le_front w.admissible u⟩

theorem suffix_front (w : View) (u v : ℕ) : (w.suffix u).H v = w.H (u+v) := by
  induction v with
  | zero => simp [View.H, View.suffix, front]
  | succ v ih =>
      change max ((w.suffix u).H v) (project w.axis (run (run w.start u) (v+1)).pos) =
        w.H (u+(v+1))
      rw [ih, ← run_add, Nat.add_succ]
      rfl

theorem front_attained (w : View) (u v : ℕ) (huv : u ≤ v) :
    w.H u < w.H v → ∃ j, u < j ∧ j ≤ v ∧ w.q j = w.H v := by
  induction v, huv using Nat.le_induction with
  | base =>
      intro h
      exact False.elim (lt_irrefl _ h)
  | succ v huv ih =>
      intro h
      change w.H u < max (w.H v) (w.q (v+1)) at h
      change ∃ j, u < j ∧ j ≤ v+1 ∧ w.q j = max (w.H v) (w.q (v+1))
      by_cases hnew : w.H v ≤ w.q (v+1)
      · rw [max_eq_right hnew]
        exact ⟨v+1, by omega, le_rfl, rfl⟩
      · rw [max_eq_left (le_of_lt (lt_of_not_ge hnew))] at h ⊢
        obtain ⟨j, hju, hjv, hjq⟩ := ih h
        exact ⟨j, hju, by omega, hjq⟩

theorem position_lipschitz (w : View) (i j : ℕ) (hij : i ≤ j) :
    -((j : ℤ) - (i : ℤ)) ≤ w.q j - w.q i ∧
      w.q j - w.q i ≤ (j : ℤ) - (i : ℤ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
      have hstep : -1 ≤ w.q (j+1) - w.q j ∧ w.q (j+1) - w.q j ≤ 1 :=
        project_step w.axis w.start j
      omega

theorem gain_add (w : View) (u v : ℕ) :
    gain w (u+v) = gain w u + gain (w.suffix u) v := by
  unfold gain
  rw [suffix_front]
  change (↑(w.H (u+v) - w.ceiling) : ℝ) =
    ↑(w.H u - w.ceiling) + ↑(w.H (u+v) - w.H u)
  push_cast
  ring


/-- Two matching fresh cuts in a subinterval of the observed prefix.
This predicate refers exclusively to positions at times at most n. -/
def Collision (w : View) (n : ℕ) : Prop :=
  ∃ u m : ℕ, ∃ c d : ℤ, u+m ≤ n ∧ w.H u ≤ c ∧ c < d ∧ d < w.q (u+m) ∧
    gaps (visits w.axis (run w.start u) c m) = gaps (visits w.axis (run w.start u) d m)

theorem Collision.mono {w : View} {n N : ℕ} (hit : Collision w n) (le : n ≤ N) :
    Collision w N := by
  obtain ⟨u,m,c,d,h,rest⟩ := hit
  exact ⟨u,m,c,d,h.trans le,rest⟩

theorem Collision.shift {w : View} {n u : ℕ} (hit : Collision (w.suffix u) n) :
    Collision w (u+n) := by
  obtain ⟨v,m,c,d,h,lo,lt,past,eq⟩ := hit
  refine ⟨u+v,m,c,d,by omega,?_,lt,?_,?_⟩
  · rwa [← suffix_front]
  · simpa only [View.q, View.suffix, ← run_add, Nat.add_assoc] using past
  · simpa only [View.suffix, ← run_add] using eq

theorem Collision.forces {w : View} {n : ℕ} (hit : Collision w n) :
    ∃ i P : ℕ, ∃ v : Point, i+P ≤ n ∧ 0 < project w.axis v ∧
      TranslatesFrom (run w.start i) P v := by
  obtain ⟨u,m,c,d,h,lo,lt,past,eq⟩ := hit
  have adm : Admissible w.axis (run w.start u) c :=
    ⟨(head_le_front w.admissible u).trans lo,
      fun z hz => (ink_le_front w.admissible u z hz).trans lo⟩
  have high : d < x w.axis (run w.start u) m := by rw [x, ← run_add]; exact past
  obtain ⟨i,P,v,len,proj,rep⟩ := matching_cuts adm lt high eq
  exact ⟨u+i,P,v,by omega,by omega,by rw [run_add]; exact rep⟩

end Langton.Ingress
