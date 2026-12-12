import Langton.PairMoment

namespace Langton.PairGate
open BoardUpper

/-- Keep the actual entry height and first vertical direction for the
entire visit, including any internal horizontal moves. -/
inductive Visit (w y : ℤ) (a : Bool) : State → Prop where
  | entered {s} (x : s.pos.1 = w+1) (dir : s.dir = .west)
      (row : s.pos.2 = y) (sense : (!(s.board s.pos)) = a) : Visit w y a s
  | arriving {s} (h : v w y a s) : Visit w y a s
  | crossing {s} (h : v w y a s) (b : inside w (step s)) : Visit w y a (step s)

theorem Visit.next {w y a s} (g : Visit w y a s) (b : inside w (step s)) :
    Visit w y a (step s) := by
  cases g with
  | entered h d row sense =>
    subst y a
    exact .arriving (start h d)
  | arriving h => exact .crossing h b
  | crossing h a => exact .arriving (h.cross a)

theorem Visit.exit {w y a s} (g : Visit w y a s) (u : inside w s)
    (e : (step s).pos.1 = w+2) :
    s.dir = vertical a ∧ 0 < orient a (s.pos.2-y) := by
  cases g with
  | entered h d =>
    rw [step_v _ (by rw [d]; rfl)] at e
    omega
  | arriving h => exact h.exit e
  | crossing h b =>
    rw [step_v _ (by rw [step_axis,h.axis]; rfl)] at e
    unfold inside at u
    omega

theorem Visit.payment {w y a s} (N : ℕ) (g : Visit w y a s)
    (u : inside w s) (e : (step s).pos.1 = w+2) :
    entry N y a + leave N s = 4*|s.pos.2-y| - 2 ∧ 2 ≤ entry N y a + leave N s := by
  obtain ⟨d,m⟩ := g.exit u e
  cases a <;> simp [entry,leave,d,vertical,orient,level] at m ⊢ <;>
    rw [abs_eq_max_neg] <;> omega

def event (z : ℤ) (s : State) : ℤ :=
  if (s.pos.1 < z ↔ (step s).pos.1 < z) then 0 else 1

/-- A right-side entry prepays one crossing and holds the rest until
the return. Coming from the left is charged pessimistically. -/
inductive Credit (N : ℕ) (w : ℤ) (s : State) : ℤ → Prop where
  | away (out : ¬inside w s) : Credit N w s 0
  | other (i : inside w s) : Credit N w s (-2 * (N:ℤ))
  | right {y a} (i : inside w s) (hy : 0 ≤ y ∧ y < (N:ℤ)) (g : Visit w y a s) :
      Credit N w s (1-entry N y a)

theorem Credit.advance {N : ℕ} {w : ℤ} {s : State} {c : ℤ} (hc : Credit N w s c)
    (h : InBoard N N s.pos) (h' : InBoard N N (step s).pos) :
    ∃ c', Credit N w (step s) c' ∧ event (w+2) s + c ≤
      score N w (step s) - score N w s + c' + 4*(N:ℤ)*event w s := by
  by_cases a : inside w s
  · by_cases b : inside w (step s)
    · have g := internal h a b
      have free : event (w+2) s = 0 ∧ event w s = 0 := by
        unfold inside at a b
        unfold event; split_ifs <;> omega
      refine ⟨c,?_,by rw [free.1,free.2,g]; simp⟩
      cases hc with
      | away ho => exact (ho a).elim
      | other => exact .other b
      | right _ hy vis => exact .right b hy (vis.next b)
    · refine ⟨0,.away b,?_⟩
      have amount : -2*(N:ℤ)+1 ≤ leave N s ∧ leave N s ≤ 2*(N:ℤ)-3 := by
        unfold InBoard at h
        unfold leave orient level
        split <;> omega
      rcases departure h a b with ⟨x,e⟩|⟨x,e⟩
      · have free : event (w+2) s = 1 ∧ event w s = 0 := by
          unfold inside at a
          unfold event; split_ifs <;> omega
        rw [free.1,free.2,e,mul_zero]
        cases hc with
        | away ho => exact (ho a).elim
        | other => omega
        | right _ _ vis => have := (vis.payment N a x).2; omega
      · have free : event (w+2) s = 0 ∧ event w s = 1 := by
          unfold inside at a
          unfold event; split_ifs <;> omega
        rw [free.1,free.2,e,mul_one]
        cases hc with
        | away ho => exact (ho a).elim
        | other => omega
        | right _ hy _ => unfold entry orient level; split <;> omega
  · have hz : c = 0 := by cases hc <;> first | rfl | contradiction
    subst c
    by_cases b : inside w (step s)
    · rcases arrival h a b with ⟨x,x',d,e⟩|⟨x,x',e⟩
      · have free : event (w+2) s = 1 ∧ event w s = 0 := by
          unfold event; split_ifs <;> omega
        refine ⟨_,.right b h'.2.2 (.entered x' d rfl rfl),?_⟩
        rw [free.1,free.2,e,mul_zero]
        omega
      · have free : event (w+2) s = 0 ∧ event w s = 1 := by
          unfold event; split_ifs <;> omega
        refine ⟨_,.other b,?_⟩
        rw [free.1,free.2,e,mul_one]
        unfold InBoard at h'
        unfold entry orient level; split <;> omega
    · refine ⟨0,.away b,?_⟩
      rw [outside N b,outside N a,moment_step w s h,if_neg a]
      have free : event (w+2) s = 0 ∧ event w s = 0 := by
        have p : (step s).pos.1 = s.pos.1 + (vec (step s).dir).1 := rfl
        have bound : -1 ≤ (vec (step s).dir).1 ∧ (vec (step s).dir).1 ≤ 1 := by
          cases (step s).dir <;> decide
        unfold inside at a b
        unfold event; split_ifs <;> omega
      simp [free]

end Langton.PairGate
