import Langton.B91

/-! # B91 at all observation lengths

An interval entirely partitioned into genuine versions would restore
the whole board. The total paint determines the turn modulo four, and
the line charges then force the same head position. Such a cycle violates
unboundedness. Consequently every nonempty interval has a hole, which
absorbs the additive constant of the linear estimate.
-/

namespace Langton.F63.B91
open Finset LinePaint

private def angle : Dir → ℤ
  | .east => 0 | .north => 1 | .west => 2 | .south => 3

private def total (U : Finset Point) (s : State) := ∑ p ∈ U, bit (s.board p)

private theorem turn_sum (U : Finset Point) (c : State) (T : ℕ)
    (cover : ∀ i < T, (run c i).pos ∈ U) :
    Int.ModEq 4 (total U (run c T) + angle (run c T).dir) (total U c + angle c.dir) := by
  induction T with
  | zero => rfl
  | succ t ih =>
    apply Int.ModEq.trans _ (ih (fun i hi => cover i (by omega)))
    let s := run c t
    have paint : total U (step s) - total U s = if s.board s.pos then -1 else 1 := by
      rw [total,total,← sum_sub_distrib, sum_eq_single_of_mem s.pos (cover t (by omega))]
      · cases e : s.board s.pos <;> simp [step,bit,e]
      · intro p _ ne
        simp [step,ne]
    change Int.ModEq 4 (total U (step s) + angle (turn (s.board s.pos) s.dir))
      (total U s + angle s.dir)
    cases e : s.board s.pos <;> cases s.dir <;>
      simp only [Int.ModEq,e,turn,left,right,angle,ite_true,Bool.false_eq_true,ite_false]
        at paint ⊢ <;> omega

set_option maxHeartbeats 2000000 in
/-- Exact restoration of all paint is impossible for a positive duration,
even on an arbitrary infinite board. -/
theorem no_restoration (c : State) (T : ℕ) (pos : 0 < T) : (run c T).board ≠ c.board := by
  intro restore
  have dir : (run c T).dir = c.dir := by
    have step := turn_sum ((range T).image fun i => (run c i).pos) c T
      (fun i hi => mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    unfold total Int.ModEq at step
    rw [restore] at step
    cases e : (run c T).dir <;> cases f : c.dir <;>
      simp only [e,f,angle] at step <;> first | rfl | omega
  have line (b : Bool) (r : ℤ) :
      Int.ModEq 4 0 (phase r (view b (run c T).pos) (heading b c.dir) -
        phase r (view b c.pos) (heading b c.dir)) := by
    have eq := line_invariant b (window b c T) r c T (fun i hi =>
      mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    unfold paint potential at eq
    rwa [restore,sub_self,dir] at eq
  have head : (run c T).pos = c.pos := by
    have near := displacement_cost c T ∅ (by simp [restore])
    simp only [escapeRadius,relPos,Prod.fst_sub,Prod.snd_sub,card_empty] at near
    have row := line false c.pos.2
    have col := line true c.pos.1
    apply Prod.ext
    all_goals
      cases d : c.dir <;>
        simp [d,phase,view,heading,left,Int.ModEq,alt] at row col <;>
        split_ifs at row col <;> omega
  have cycle : run c T = c := by
    change State.mk (run c T).board (run c T).pos (run c T).dir = c
    rw [restore,head,dir]
  have bound (n : ℕ) : escapeRadius c n ≤ T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases lt : n < T
      · exact (escapeRadius_le_time c n).trans lt.le
      have eq : run c n = run c (n-T) := by
        have e := run_add c T (n-T)
        rwa [cycle,Nat.add_sub_of_le (by omega : T ≤ n)] at e
      unfold escapeRadius relPos
      rw [eq]
      exact ih _ (by omega)
  obtain ⟨n,gt⟩ := escapeRadius_unbounded c T
  exact not_le_of_gt gt (bound n)

theorem hole_pos {c : State} {T : ℕ} {S : Finset V} (t : 0 < T)
    (g : ∀ I ∈ S, Genuine c T I) : 0 < (holes S T).card := by
  classical
  by_contra! no
  have hs : Sound c T S := fun I i => (genuine_iff.mp (g I i)).1
  have full (I) (i : I ∈ S) : Full T I := (genuine_iff.mp (g I i)).2
  have all (j) (lt : j < T) : Has S j := by
    by_contra bad
    have mem : j ∈ holes S T := mem_filter.mpr ⟨mem_range.mpr lt,bad⟩
    exact not_lt_of_ge no (card_pos.mpr ⟨j,mem⟩)
  have clear (n) (e : n = 0 ∨ n = T) (i) (lt : i < T) :
      (run c n).board (run c i).pos = false := by
    by_contra! ink
    have mem : (run c i).pos ∈ queriedBlack c T n :=
      mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr lt,rfl⟩, by simpa using ink⟩
    rw [← ledger_image hs all (by omega : n ≤ T)] at mem
    obtain ⟨I,hi,_⟩ := mem_image.mp mem
    obtain ⟨m,l,r⟩ := mem_filter.mp hi
    have hz := full I m
    unfold Full at hz
    omega
  apply no_restoration c T t
  funext p
  by_cases hit : ∃ i < T, (run c i).pos = p
  · obtain ⟨i,lt,rfl⟩ := hit
    exact (clear T (.inr rfl) i lt).trans (clear 0 (.inl rfl) i lt).symm
  · push_neg at hit
    exact unchanged c p (Nat.zero_le T) (fun j _ => hit j)

/-- The linear estimate without an additive constant holds for every length. -/
theorem linear_all {R k D L : ℕ} (hk : 0 < k) (hl : 0 < L) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      ∃ P Q, Packing S R k P ∧ NestPacking S 2 D L Q ∧
        T ≤ C * ((holes S T).card + P.card + Q.card) := by
  obtain ⟨C,est⟩ := estimate (R:=R) (D:=D) hk hl
  refine ⟨2*C+1,by omega,?_⟩
  intro c T S g
  obtain ⟨P,Q,p,q,e⟩ := est c T S (fun I i => (genuine_iff.mp (g I i)).1)
      (fun I i => (genuine_iff.mp (g I i)).2)
  refine ⟨P,Q,p,q,?_⟩
  by_cases ht : 0 < T
  · have := hole_pos ht g
    apply e.trans
    apply le_trans (Nat.mul_le_mul_left C (show (holes S T).card+1+P.card+Q.card ≤
      2*((holes S T).card+P.card+Q.card) by omega))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · omega

end Langton.F63.B91
