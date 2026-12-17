import Langton.B92Outer

/-! # B92. Excluding a last source by stationarity

Each date sends at most one unit, to a contact of the last source in
its own column if such a contact exists. Choose the first eligible word in
a fixed enumeration. Countable additivity and invariance give a finite
incoming count almost surely. In any fixed column a single role has only
finitely many contacts, but there are infinitely many roles sending to
them if there is a last source.
-/

namespace Langton.F63.B92
open MeasureTheory Filter B91.Calendar
open scoped ENNReal
noncomputable section

private def sourceAt (x : Film) (w : Word) :=
  ∀ i, ¬ (Same x i w ∧ Far x (i*star) i)

private def latest (x : Film) (w : Word) :=
  sourceAt x w ∧ ∀ v, ¬ (sourceAt x v ∧ Far x w v)

private def ticket (x : Film) (w : Word) :=
  latest x w ∧ ∃ m : ℤ, x (1,.atSite w (0,m)) = true

private theorem sourceAt_meas (w : Word) : MeasurableSet {x | sourceAt x w} := by
  unfold sourceAt
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  exact (((far_meas i w).compl.inter (far_meas w i).compl).inter (far_meas (i*star) i)).compl

private theorem ticket_meas (w : Word) : MeasurableSet {x | ticket x w} := by
  have l : MeasurableSet {x | latest x w} := by
    refine (sourceAt_meas w).inter ?_
    change MeasurableSet {x | ∀ v, ¬ (sourceAt x v ∧ Far x w v)}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun v => ((sourceAt_meas v).inter (far_meas w v)).compl
  refine l.inter ?_
  change MeasurableSet {x : Film | ∃ m : ℤ, x (1,.atSite w (0,m)) = true}
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun m => bit_meas 1 (.atSite w (0,m))

private def code : ℕ → Word := (exists_surjective_nat Word).choose

private def chosen (n : ℕ) : Set Film :=
  {x | ticket x (code n) ∧ ∀ m, m < n → ¬ ticket x (code m)}

private theorem chosen_meas (n : ℕ) : MeasurableSet (chosen n) := by
  refine (ticket_meas (code n)).inter ?_
  change MeasurableSet {x | ∀ m, m < n → ¬ ticket x (code m)}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro m
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => (ticket_meas (code m)).compl

private theorem chosen_exists {x : Film} {w : Word} (t : ticket x w) :
    ∃ n, x ∈ chosen n := by
  classical
  obtain ⟨i,rfl⟩ := (exists_surjective_nat Word).choose_spec w
  have q : ∃ n, ticket x (code n) := ⟨i,t⟩
  exact ⟨Nat.find q,Nat.find_spec q,fun _ => Nat.find_min q⟩

private def inbox (x : Film) : Set ℕ := {n | rebase (code n)⁻¹ x ∈ chosen n}

/-- The count of received units is finite at every reachable root. -/
def Fair (x : Film) : Prop := ∀ w, (inbox (rebase w x)).Finite

theorem ae_fair {μ : Measure Film} [IsFiniteMeasure μ]
    (pres : ∀ w, MeasurePreserving (shift w) μ μ) : ∀ᵐ x ∂μ, Fair x := by
  have dis : Pairwise (Function.onFun Disjoint chosen) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact hy.2 _ lt hx.1
    · exact hx.2 _ lt hy.1
  let B (n : ℕ) := shift (code n)⁻¹ ⁻¹' chosen n
  have sum : ∑' n, μ (B n) ≠ ⊤ := by
    have eq : ∑' n, μ (B n) = ∑' n, μ (chosen n) := tsum_congr fun n =>
      (pres (code n)⁻¹).measure_preimage (chosen_meas n).nullMeasurableSet
    rw [eq,← measure_iUnion dis chosen_meas]
    exact measure_ne_top _ _
  have fin : ∀ᵐ x ∂μ, (inbox x).Finite := ae_finite_setOf_mem sum
  exact ae_all_iff.mpr fun w => (pres w).quasiMeasurePreserving.ae fin

private theorem sourceAt_rebase (x : Film) (v w : Word) :
    sourceAt (rebase v x) w ↔ sourceAt x (v*w) := by
  simp only [sourceAt,B91.Calendar.far,B91.Calendar.same,← mul_assoc]
  constructor
  · intro g i
    simpa only [mul_inv_cancel_left] using g (v⁻¹*i)
  · exact fun g i => g (v*i)

private theorem latest_rebase (x : Film) (v w : Word) :
    latest (rebase v x) w ↔ latest x (v*w) := by
  simp only [latest,sourceAt_rebase,B91.Calendar.far]
  apply and_congr_right
  intro _
  constructor
  · intro g i
    simpa only [mul_inv_cancel_left] using g (v⁻¹*i)
  · exact fun g i => g (v*i)

namespace Replay
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

private theorem sourceAt_iff (w : Word) : sourceAt x w ↔ h.Source (h.role w) := by
  simp only [sourceAt,← h.same,← h.less,not_and,not_lt]
  exact ⟨fun e i hi => hi ▸ e i hi,fun e i hi => hi.symm ▸ e i hi⟩

private theorem ticket_iff (v w : Word) :
    ticket (rebase v x) w ↔
      (h.Source (h.role (v*w)) ∧ ∀ r, h.Source r → r ≤ h.role (v*w)) ∧
        (pos x (v*w)).1 = (pos x v).1 := by
  rw [ticket,latest_rebase]
  constructor
  · rintro ⟨⟨s,t⟩,m,p⟩
    refine ⟨⟨(h.sourceAt_iff _).mp s,?_⟩,?_⟩
    · intro r hr
      obtain ⟨u,rfl⟩ := h.surj r
      exact le_of_not_gt fun gt => t u ⟨(h.sourceAt_iff u).mpr hr,(h.less _ _).mp gt⟩
    · rw [(h.reroot v).at_site,h.recenter] at p
      exact sub_eq_zero.mp (congrArg Prod.fst p)
  · rintro ⟨⟨s,t⟩,e⟩
    refine ⟨⟨(h.sourceAt_iff _).mpr s,?_⟩, (pos (rebase v x) w).2,?_⟩
    · exact fun u hu => not_le.mpr ((h.less _ _).mpr hu.2) (t _ ((h.sourceAt_iff _).mp hu.1))
    · rw [(h.reroot v).at_site,h.recenter]
      exact Prod.ext (sub_eq_zero.mpr e) rfl

/-- Words representing a common date have the same rooted film and
remain in a common role after any further word. -/
private theorem equal_date {u v : Word} (date : ∀ᶠ i in atTop, h.time i u = h.time i v) :
    pos x u = pos x v ∧ rebase u x = rebase v x ∧ ∀ z, h.role (u*z) = h.role (v*z) := by
  have alias' (z : Word) : ∀ᶠ i in atTop, h.idx i (u*z) = h.idx i (v*z) := by
    filter_upwards [date] with i eq
    have eq' : h.idx i u = h.idx i v := Fin.ext eq
    simp only [idx,Recording.move_mul] at eq' ⊢
    rw [eq']
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,d,a,b⟩ := (date.and ((h.position u).and (h.position v))).exists
    unfold state at a b
    rw [d,b] at a
    exact (add_right_cancel a).symm
  · funext ⟨z,t⟩
    obtain ⟨i,e,a,b⟩ := ((alias' z).and ((h.agrees (u*z) t).and (h.agrees (v*z) t))).exists
    change x (u*z,t) = x (v*z,t)
    rw [← a,← b]
    exact congrArg (fun j => (A (h.n i)).asks j t) e
  · intro z
    apply (h.same _ _).mpr
    apply (h.same_iff _ _).mpr
    refine ⟨0,?_⟩
    filter_upwards [alias' z] with i e
    simp [time,e]

private theorem window (esc : Escapes x) (w : Word) (b : Bool) (hw : External x w b) :
    ∃ N : ℕ, ∀ d : ℤ, (pos x (w*tick^d)).1 = 0 → d ∈ Set.Icc (-(N:ℤ)) (N:ℤ) := by
  have sides : ∀ᶠ i : ℕ in atTop, (pos x (w*tick^(-(i:ℤ)))).1 ≠ 0 ∧
      (pos x (w*tick^(i:ℤ))).1 ≠ 0 := by
    simp only [zpow_neg,zpow_natCast]
    rcases esc w b hw true with ⟨fw,bw⟩|⟨fw,bw⟩
    · filter_upwards [fw.eventually (eventually_gt_atTop 0),
        bw.eventually (eventually_lt_atBot 0)] with i a d
      exact ⟨ne_of_lt d,ne_of_gt a⟩
    · filter_upwards [fw.eventually (eventually_lt_atBot 0),
        bw.eventually (eventually_gt_atTop 0)] with i a d
      exact ⟨ne_of_gt d,ne_of_lt a⟩
  obtain ⟨N,late⟩ := eventually_atTop.mp sides
  refine ⟨N,fun d hit => ?_⟩
  rw [Set.mem_Icc]
  by_contra no
  have far := late d.natAbs (by omega)
  rcases show d = -(d.natAbs:ℤ) ∨ d = d.natAbs by omega with e|e
  · rw [e] at hit; exact far.1 hit
  · rw [e] at hit; exact far.2 hit

/-- A last source would bound the whole population of roles, since
all roles have to meet column zero. -/
private theorem bounded_of_latest (esc : Escapes x) (fair : Fair x) (s : h.Role)
    (hs : h.Source s) (last : ∀ r, h.Source r → r ≤ s) :
    ∃ M : h.Role, ∀ r, r ≤ M := by
  obtain ⟨w,b,ew,hw⟩ := h.marks s
  obtain ⟨N,bd⟩ := window esc w b hw
  obtain ⟨u,eu,cu,_⟩ := h.touches esc s 0
  let possible := ⋃ d ∈ Set.Icc (-(N:ℤ)) (N:ℤ),
    (fun n => h.role (w*tick^d*(code n)⁻¹)) '' inbox (rebase (w*tick^d) x)
  have fin : possible.Finite := (Set.finite_Icc _ _).biUnion fun d _ => (fair _).image _
  letI : Nonempty h.Role := ⟨s⟩
  obtain ⟨M,upper⟩ := fin.bddAbove
  refine ⟨M,fun r => upper ?_⟩
  obtain ⟨v,ev,cv,_⟩ := h.touches esc r 0
  have send : ticket (rebase v x) (v⁻¹*u) := by
    rw [h.ticket_iff,mul_inv_cancel_left,eu,cu,cv]
    exact ⟨⟨hs,last⟩,rfl⟩
  obtain ⟨n,chosen_n⟩ := chosen_exists send
  obtain ⟨⟨src,end'⟩,col⟩ := (h.ticket_iff v (code n)).mp chosen_n.1
  have eq : h.role w = h.role (v*code n) := ew.trans (le_antisymm (end' s hs) (last _ src))
  obtain ⟨d,lag⟩ := (h.same_iff _ _).mp ((h.same _ _).mp eq)
  have date : ∀ᶠ i in atTop, h.time i (w*tick^d) = h.time i (v*code n) := by
    filter_upwards [h.ztime w d,lag] with i a b'
    omega
  obtain ⟨p,f,j⟩ := h.equal_date date
  refine Set.mem_iUnion₂.mpr ⟨d,bd d (p.symm ▸ col.trans cv),n,?_,?_⟩
  · change rebase (code n)⁻¹ (rebase (w*tick^d) x) ∈ chosen n
    rwa [f,← rebase_mul,mul_inv_cancel_right]
  · simpa only [mul_inv_cancel_right,ev] using j (code n)⁻¹

theorem cofinal [LocallyFiniteOrder h.Role] (p : h.Priority) {b : ℤ} (hb : b ≠ 0)
    (finiteQ : h.FiniteQ b) (esc : Escapes x) (fair : Fair x) :
    ∀ t : h.Role, ∃ s, t < s ∧ h.Source s := by
  classical
  intro t
  by_contra! none
  obtain ⟨s,le,hs⟩ := h.source_below p t
  let F := (Finset.Icc s t).filter h.Source
  have sin : s ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,le⟩,hs⟩
  have ne : F.Nonempty := ⟨s,sin⟩
  have last (r : h.Role) (hr : h.Source r) : r ≤ F.max' ne := by
    rcases le_total r s with rs|sr
    · exact rs.trans (Finset.le_max' _ _ sin)
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨sr,le_of_not_gt fun gt => none r gt hr⟩,hr⟩)
  obtain ⟨M,upper⟩ := h.bounded_of_latest esc fair (F.max' ne)
    (Finset.mem_filter.mp (Finset.max'_mem F ne)).2 last
  obtain ⟨_,_,gt,_⟩ := h.outer_zero p hb finiteQ M M 0
  exact not_le.mpr gt (upper _)

end Replay
end
end Langton.F63.B92
