import ShortestHighway.Basic

namespace Highway

def Dir.horizontal : Dir → Bool
  | .east | .west => true
  | _ => false

private theorem toggles (s : State) : (step s).dir.horizontal = !s.dir.horizontal := by
  cases e : s.dir <;> cases b : s.board s.pos <;> simp [step, e, b, Dir.turn, Dir.horizontal]

private theorem pairAxis (s : State) : (run s 2).dir.horizontal = s.dir.horizontal := by
  change (step (step s)).dir.horizontal = _
  rw [toggles, toggles, Bool.not_not]

private theorem pairOdd (s : State) :
    ((run s 2).pos.1 - s.pos.1) % 2 = 1 ∧ ((run s 2).pos.2 - s.pos.2) % 2 = 1 := by
  let d := (step s).dir
  have hp : (step s).pos = d.move s.pos := rfl
  change (((d.turn ((step s).board (step s).pos)).move (step s).pos).1 - s.pos.1) % 2 = 1 ∧
    (((d.turn ((step s).board (step s).pos)).move (step s).pos).2 - s.pos.2) % 2 = 1
  rw [hp]
  cases d <;> cases (step s).board _ <;> simp [Dir.turn, Dir.move] <;> omega

private theorem pairs (s : State) (n : Nat) :
    (run s (2*n)).dir.horizontal = s.dir.horizontal ∧
    ((run s (2*n)).pos.1 - s.pos.1) % 2 = (n:Int)%2 ∧
    ((run s (2*n)).pos.2 - s.pos.2) % 2 = (n:Int)%2 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.mul_succ, run_add]
    have h := pairOdd (run s (2*n))
    exact ⟨(pairAxis _).trans ih.1, by omega, by omega⟩

theorem Translates.parity {s o P v} (h : Translates s o P v) :
    P % 2 = 0 ∧ v.1 % 2 = ((P / 2 : Nat):Int)%2 ∧ v.2 % 2 = ((P / 2 : Nat):Int)%2 := by
  have hd := h.dir_shift 0
  have hp := h.pos_shift 0
  simp only [Nat.add_zero, run_add s o] at hd hp
  let a := run s o
  change (run a P).dir = a.dir at hd
  change (run a P).pos = add a.pos v at hp
  have he : P = 2*(P/2) := by
    apply Classical.byContradiction
    intro hn
    have eq : P = 2*(P/2)+1 := by omega
    have axis := congrArg Dir.horizontal hd
    conv at axis => lhs; rw [eq, run, toggles, (pairs a (P/2)).1]
    cases e : a.dir.horizontal <;> simp [e] at axis
  have hall := pairs a (P/2)
  rw [←he, hp] at hall
  simp [add] at hall
  exact ⟨by omega, by omega, by omega⟩

end Highway
