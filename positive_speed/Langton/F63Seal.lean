import Langton.F63Race

/-! # The finite signed-copy test of A73, as used in F63 §2

A candidate period P is checked for P+d+2 signed copies, where d bounds
the initial paint radius around the proposed starting head. One coordinate
in the direction of the drift gains at least one unit per copy. Past the
test horizon the two initial boards being compared are both White at the
queried relative site. Earlier flips agree by the matched histories.
-/

namespace Langton.F63

def Enclosed (s : State) (d : ℕ) : Prop := ∀ p, s.board p = true → sup p s.pos ≤ d

theorem finite_enclosed (s : State) (hf : FiniteInk s) : ∃ d, Enclosed s d := by
  classical
  refine ⟨hf.toFinset.sup (fun p => sup p s.pos), fun p hp => ?_⟩
  exact Finset.le_sup (f := fun p => sup p s.pos) (hf.mem_toFinset.mpr hp)

theorem enclosed_run (s : State) (d t : ℕ) (hd : Enclosed s d) : Enclosed (run s t) (d+t) := by
  intro p black
  by_cases hit : ∃ i, i < t ∧ (run s i).pos = p
  · obtain ⟨i,lt,rfl⟩ := hit
    rw [sup_symm]
    exact (sup_run s i t lt.le).trans (by omega)
  · push_neg at hit
    have ink := hd p ((unchanged s p (Nat.zero_le t) (fun i _ => hit i)).symm.trans black)
    have reach := sup_run s 0 t (Nat.zero_le t)
    simp only [run, Nat.sub_zero] at reach
    unfold sup at *
    omega

/-- Comparing the signed reads to the next copy for P+d+1 blocks
requires exactly P+d+2 full blocks of the original trace. -/
def checkSeal (s : State) (P d : ℕ) : Bool :=
  decide (0 < P ∧ s.dir = (run s P).dir ∧ relPos s P ≠ 0 ∧
    ∀ i : Fin ((P+d+1)*P), read s i.val = read (run s P) i.val)

private theorem project_dist (a : Dir) (p q : Point) :
    project a p - project a q ≤ (sup p q : ℤ) := by
  unfold sup
  cases a with
  | east => change p.1 - q.1 ≤ _; omega
  | north => change p.2 - q.2 ≤ _; omega
  | west => change -p.1 - -q.1 ≤ _; omega
  | south => change -p.2 - -q.2 ≤ _; omega

private theorem positive_axis (s : State) (P : ℕ) (nz : relPos s P ≠ 0) :
    ∃ a : Dir, 0 < project a (relPos s P) := by
  obtain ⟨a,ha⟩ := exists_project_relPos_eq_escapeRadius s P
  refine ⟨a, ?_⟩
  rw [ha]
  by_contra! h
  apply nz
  unfold escapeRadius at h
  exact Prod.ext (by change _ = (0 : ℤ); omega) (by change _ = (0 : ℤ); omega)

private theorem phase_gap (s : State) (P : ℕ) (a : Dir) (j i : ℕ) (hj : j < P) (hi : i < P) :
    project a (run s i).pos - project a (run s j).pos ≤ (P : ℤ) := by
  apply (project_dist a _ _).trans
  rcases le_total i j with h | h
  · rw [sup_symm]
    have := sup_run s i j h
    omega
  · have := sup_run s j i h
    omega

/-- In a prefix matching its P-shift, the projected displacement relative
to any first-block phase gains one unit per completed copy, less at most P
units of intra-block motion. -/
private theorem beyond (s : State) (P d n : ℕ) (a : Dir) (hP : 0 < P)
    (forward : 0 < project a (relPos s P)) (pre : Prefix s (run s P) n)
    (large : (P+d+1)*P ≤ n) (i : ℕ) (hi : i < P) :
    (d : ℤ) < project a (run s n).pos - project a (run s i).pos := by
  have gain (q j : ℕ) (le : q*P+j ≤ n) :
      project a (run s j).pos + (q : ℤ) ≤ project a (run s (q*P+j)).pos := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_comm (q*P), add_assoc] at le ⊢
      have old := ih (by omega)
      have step := relPos_shift s P (q*P+j)
      rw [← (pre.1 _ (by omega : q*P+j ≤ n)).1] at step
      have projected := congrArg (project a) step
      simp only [relPos,map_add,map_sub] at projected forward
      omega
  have hq := (Nat.le_div_iff_mul_le hP).mpr large
  have eq : n/P*P + n%P = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h := gain (n/P) (n%P) eq.le
  rw [eq] at h
  have := phase_gap s P a _ i (Nat.mod_lt n hP) hi
  omega

private theorem white_far (s : State) (d : ℕ) (hd : Enclosed s d) (a : Dir)
    (p : Point) (far : (d : ℤ) < project a p - project a s.pos) : s.board p = false := by
  by_contra! black
  have ink := hd p (by simpa using black)
  have := project_dist a p s.pos
  omega

private theorem seal_prefix (s : State) (P d : ℕ) (hd : Enclosed s d)
    (ok : checkSeal s P d = true) (n : ℕ) : Prefix s (run s P) n := by
  obtain ⟨hP,head,nz,reads⟩ := of_decide_eq_true ok
  obtain ⟨a,forward⟩ := positive_axis s P nz
  induction n with
  | zero => exact prefix_of_word _ _ 0 head (by intro i hi; omega)
  | succ n pre =>
    apply pre.extend
    by_cases early : n < (P+d+1)*P
    · exact reads ⟨n, early⟩
    have dist := beyond s P d n a hP forward pre (le_of_not_gt early)
    have base := dist 0 hP
    rw [run] at base
    let z := (run s P).pos + relPos s n
    have step : project a z = project a (run s n).pos + project a (relPos s P) := by
      simp only [z, relPos, map_add, map_sub]
      omega
    have untouched : (run s P).board z = s.board z := by
      apply unchanged s z (Nat.zero_le P)
      intro i _ hi eq
      have further := dist i hi
      rw [eq] at further
      omega
    have left : relInk s 0 (relPos s n) = false := by
      have eq : s.pos + relPos s n = (run s n).pos := by unfold relPos; abel
      rw [relInk,run,eq]
      exact white_far s d hd a _ base
    have right : relInk (run s P) 0 (relPos s n) = false := by
      change (run s P).board z = false
      rw [untouched]
      exact white_far s d hd a z (by omega)
    rw [read_eq_relInk, read_eq_relInk, ← (pre.1 n le_rfl).1]
    exact relInk_eq_of_history _ _ _ n (left.trans right.symm)
      (fun i hi => (pre.1 i hi.le).1)

/-- Sound for every displacement direction and every positive candidate period. -/
theorem checkSeal_sound (s : State) (P d : ℕ) (hd : Enclosed s d)
    (ok : checkSeal s P d = true) : TranslatesFrom s P (relPos s P) :=
  translates_of_prefix s P (of_decide_eq_true ok).1 (seal_prefix s P d hd ok)

/-- Every genuine headed translation passes the finite test at its own period. -/
theorem checkSeal_complete (s : State) (P d : ℕ) (v : Point) (tr : TranslatesFrom s P v) :
    checkSeal s P d = true := by
  obtain ⟨pos,dir,_⟩ := tr.2.2 0
  simp only [Nat.add_zero,run] at pos dir
  have drift : relPos s P = v := by rw [relPos,pos]; abel
  apply decide_eq_true
  refine ⟨tr.1, dir.symm, drift ▸ tr.2.1, ?_⟩
  intro i
  simpa only [read,run_add] using (tr.2.2 i.val).2.2.symm

theorem checkSeal_iff (s : State) (P d : ℕ) (hd : Enclosed s d) :
    checkSeal s P d = true ↔ TranslatesFrom s P (relPos s P) :=
  ⟨checkSeal_sound s P d hd, checkSeal_complete s P d _⟩

/-- A finite witnessed start date and period can be sought with the
original paint bound, even though the eventual support is unknown. -/
theorem eventual_iff_seal (s : State) (d : ℕ) (hd : Enclosed s d) :
    EventuallyTranslating s ↔ ∃ t P, checkSeal (run s t) P (d+t) = true := by
  constructor
  · rintro ⟨t,P,v,tr⟩
    exact ⟨t,P,checkSeal_complete _ _ _ _ tr⟩
  · rintro ⟨t,P,ok⟩
    exact ⟨t,P,_,checkSeal_sound _ _ _ (enclosed_run s d t hd) ok⟩

/-- Even an arbitrary later visit to the initial pose's site has an
effective time bound once the signed-copy certificate succeeds. -/
theorem return_bound_of_seal (s : State) (d t P n : ℕ) (hd : Enclosed s d)
    (ok : checkSeal (run s t) P (d+t) = true) (hit : (run s n).pos = s.pos) :
    n < t + (P+t+1)*P := by
  by_contra! late
  have pre := seal_prefix _ _ _ (enclosed_run s d t hd) ok (n-t)
  obtain ⟨hP,_,nz,_⟩ := of_decide_eq_true ok
  obtain ⟨a,forward⟩ := positive_axis (run s t) P nz
  have far := beyond (run s t) P t (n-t) a hP forward pre (by omega) 0 hP
  rw [← run_add, Nat.add_sub_of_le (by omega : t ≤ n), hit, run] at far
  have dist := project_dist a s.pos (run s t).pos
  rw [sup_symm] at dist
  have bound := sup_run s 0 t (Nat.zero_le t)
  simp only [run, Nat.sub_zero] at bound
  omega

end Langton.F63
