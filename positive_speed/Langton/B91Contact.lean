import Langton.B91Marks
import Langton.B91Position

/-!
# B91. Every escaping calendar has external contacts on each column

Fix a column and take a finite calendar window containing all visits
to that column, with endpoints strictly on opposite sides. If all of
these visits were matched within the role then the same would be true
inside this window in actual finite representatives. The paint change
forced by the crossing rules this out.
-/

namespace Langton.F63.B91
open Filter Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

/-- A finite column traversal cannot have all its column calls in
versions with both endpoints strictly inside the observation cuts. -/
private theorem cross_unpaired (B : Recording R k D L) {a b : ℕ} (ab : a ≤ b)
    (bt : b ≤ B.T) (z : ℤ)
    (cross : LinePaint.separates z (run B.c a).pos.1 (run B.c b).pos.1)
    (all : ∀ t, a ≤ t → t < b → (run B.c t).pos.1 = z →
      ∃ I ∈ B.S, EndAt I t ∧ a < I.w ∧ I.r ≤ b) : False := by
  have shifted : run (run B.c a) (b-a) = run B.c b := by
    rw [←run_add,Nat.add_sub_of_le ab]
  obtain ⟨y,_,_,changed,_⟩ := LinePaint.two_column_changes z (run B.c a) (b-a)
    (by rw [shifted]; exact cross)
  rw [shifted] at changed
  let p : Point := (z,y)
  have used : ∃ t, a ≤ t ∧ t < b ∧ (run B.c t).pos = p := by
    by_contra! none
    exact changed (unchanged _ _ ab none)
  obtain ⟨t,l,r,e⟩ := used
  obtain ⟨u,au,ut,eu,first⟩ := first_in B.c a t l
  obtain ⟨v,tv,vb,ev,last⟩ := last_in B.c t (b-1) (by omega)
  rw [e] at eu ev
  obtain ⟨I,si,hit,lo,_⟩ := all u au (by omega) (congrArg Prod.fst eu)
  obtain ⟨J,sj,pay,_,hi⟩ := all v (by omega) (by omega) (congrArg Prod.fst ev)
  have vi := B.sound I si
  have vj := B.sound J sj
  have oi := vi.order
  have oj := vj.order
  obtain ⟨ip,_,erase⟩ := atCall vi (by omega) hit
  obtain ⟨jp,write,_⟩ := atCall vj (by omega) pay
  have start : read B.c u = false := by
    by_contra! bad
    have := erase (Bool.eq_true_of_not_eq_false bad)
    exact first (I.w-1) (by omega) (by omega)
      ((vi.writer _ (by omega)).1.trans ip.symm)
  have finish : read B.c v = true := by
    by_contra! bad
    have := write (Bool.eq_false_of_not_eq_true bad)
    exact last (J.r-1) (by omega) (by omega)
      ((vj.eraser _ (by omega) (by omega)).1.trans jp.symm)
  have initial := unchanged B.c _ au first
  have final := unchanged B.c _ (show v+1 ≤ b by omega)
    (fun i i₁ i₂ => last i (by omega) (by omega))
  unfold read at start finish
  rw [eu] at initial start
  rw [ev] at final finish
  apply changed
  change (run B.c b).board p = (run B.c a).board p
  rw [final,←initial,start]
  simp [run,step,ev,finish]

/-- Transience gives one finite window containing every contact. -/
private theorem crossing_window (esc : Escapes x) (w : Word) (b : Bool)
    (e : External x w b) (z : ℤ) :
    ∃ N : ℕ,
      LinePaint.separates z (pos x (w*tick^(-(N:ℤ)))).1 (pos x (w*tick^(N:ℤ))).1 ∧
      ∀ r : ℤ, (pos x (w*tick^r)).1 = z → -(N:ℤ) ≤ r ∧ r < N := by
  have sides : ∀ᶠ i : ℕ in atTop,
      LinePaint.separates z (pos x (w*tick^(-(i:ℤ)))).1 (pos x (w*tick^(i:ℤ))).1 := by
    simp only [zpow_neg,zpow_natCast]
    rcases esc w b e true with ⟨fw,bw⟩|⟨fw,bw⟩
    · filter_upwards [fw.eventually (eventually_gt_atTop z),
        bw.eventually (eventually_lt_atBot z)] with i a d
      exact Or.inl ⟨d,a⟩
    · filter_upwards [fw.eventually (eventually_lt_atBot z),
        bw.eventually (eventually_gt_atTop z)] with i a d
      exact Or.inr ⟨a,d⟩
  obtain ⟨N,h⟩ := eventually_atTop.mp sides
  refine ⟨N,h N le_rfl,?_⟩
  intro r hit
  by_cases yes : -(N:ℤ) ≤ r ∧ r < N
  · exact yes
  have s := h r.natAbs (by omega)
  unfold LinePaint.separates at s
  rcases show r = -(r.natAbs:ℤ) ∨ r = r.natAbs by omega with eq|eq <;>
    rw [eq] at hit <;> omega


namespace Replay
variable (h : Replay A x)

private theorem internal_date (w : Word) (m : ℤ)
    (same : Same x (w*tick^m) (w*tick^m*star)) :
    ∃ r : ℤ, (pos x (w*tick^r)) = pos x (w*tick^m) ∧
      ∀ᶠ i in atTop, (h.time i (w*tick^m*star):ℤ) = h.time i w + r := by
  obtain ⟨z,lag⟩ := (h.same_iff _ _).mp same
  have date : ∀ᶠ i in atTop, (h.time i (w*tick^m*star):ℤ) = h.time i w + (m+z) := by
    filter_upwards [lag,h.ztime w m] with i a d
    omega
  refine ⟨m+z,?_,date⟩
  obtain ⟨i,⟨a,d⟩,g,p,q⟩ := ((date.and (h.ztime w (m+z))).and
    ((h.partner_site (w*tick^m)).and
      ((h.position (w*tick^m)).and (h.position (w*tick^(m+z)))))).exists
  have same_time : h.time i (w*tick^m*star) = h.time i (w*tick^(m+z)) := by omega
  have states : h.state i (w*tick^m*star) = h.state i (w*tick^(m+z)) := by
    unfold state; rw [same_time]
  rw [states,q,p] at g
  exact add_right_cancel g

private theorem endpoints (w : Word) (z : ℤ) (m : ℤ) (N : ℕ)
    (span : ∀ r : ℤ, (pos x (w*tick^r)).1 = z → -(N:ℤ) ≤ r ∧ r < N)
    (none : ∀ v, Same x w v → (pos x v).1 = z → Same x v (v*star)) :
    ∀ᶠ i in atTop, (h.time i (w*tick^m):ℤ) = h.time i w + m ∧
      (h.state i (w*tick^m)).pos.1 = (pos x (w*tick^m)).1 + (h.state i 1).pos.1 ∧
      ((pos x (w*tick^m)).1 = z →
        Has (A (h.n i)).S (h.time i (w*tick^m)) ∧
        (h.time i w:ℤ) - N ≤ h.time i (w*tick^m*star) ∧
        (h.time i (w*tick^m*star):ℤ) < h.time i w + N) := by
  have base := (h.ztime w m).and (h.position (w*tick^m))
  by_cases eq : (pos x (w*tick^m)).1 = z
  · have role := (h.same_iff w (w*tick^m)).mpr ⟨m,h.ztime w m⟩
    obtain ⟨r,site,date⟩ := h.internal_date w m (none _ role eq)
    have range := span r (by rw [site,eq])
    filter_upwards [base,h.good (w*tick^m),date] with i a g d
    exact ⟨a.1,congrArg Prod.fst a.2,fun _ => ⟨g.1,by omega,by omega⟩⟩
  · filter_upwards [base] with i a
    exact ⟨a.1,congrArg Prod.fst a.2,fun e => (eq e).elim⟩


include h in
/-- The same role supplies a genuine inter-role contact on every column.
All comparisons are checked on a single finite replay. -/
theorem contact (esc : Escapes x) (w : Word) (b : Bool) (e : External x w b) (z : ℤ) :
    ∃ v, Same x w v ∧ (pos x v).1 = z ∧ ¬ Same x v (v*star) := by
  by_contra! none
  obtain ⟨N,cross,span⟩ := crossing_window esc w b e z
  let W := Icc (-(N:ℤ)) N
  obtain ⟨i,ok⟩ := ((eventually_all_finset W).mpr
    (fun m _ => h.endpoints w z m N span none)).exists
  obtain ⟨first,site₁,_⟩ := ok (-(N:ℤ)) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  obtain ⟨last,site₂,_⟩ := ok (N:ℤ) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  let a := h.time i (w*tick^(-(N:ℤ)))
  let d := h.time i (w*tick^(N:ℤ))
  have ab : a ≤ d := by unfold a d; omega
  have lim : d ≤ (A (h.n i)).T := (h.idx i _).isLt.le
  have straddle : LinePaint.separates (z + (h.state i 1).pos.1)
      (h.state i (w*tick^(-(N:ℤ)))).pos.1 (h.state i (w*tick^(N:ℤ))).pos.1 := by
    unfold LinePaint.separates at cross ⊢
    omega
  apply cross_unpaired (A (h.n i)) ab lim _ straddle
  intro t l r incol
  unfold a at l
  unfold d at r
  let m := (t:ℤ) - h.time i w
  obtain ⟨date,site,paired⟩ := ok m (mem_Icc.mpr ⟨by unfold m;omega,by unfold m;omega⟩)
  have matchDate : t = h.time i (w*tick^m) := by unfold m at date ⊢; omega
  have hit : (pos x (w*tick^m)).1 = z := by
    rw [matchDate] at incol
    change (h.state i (w*tick^m)).pos.1 = _ at incol
    omega
  obtain ⟨seen,lo,hi⟩ := paired hit
  have ends := (A (h.n i)).ends (h.idx i (w*tick^m)) seen
  rw [← h.star_time] at ends
  obtain ⟨mem,ev⟩ := (A (h.n i)).chosen _ seen
  rw [matchDate]
  refine ⟨_,mem,ev,?_⟩
  unfold a d
  unfold time at *
  dsimp only at ends
  omega

end Replay
end Langton.F63.B91
