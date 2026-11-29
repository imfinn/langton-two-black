import ShortestHighway.OracleRows
import ShortestHighway.Census.Goal

namespace Highway.Crossing.Prefix.Rows
open Highway.Census

/-- Combine all returned symbolic boards. Failure on either consistent branch
invalidates the whole certificate. -/
def joined (a b : Option (List (List Cell))) : Option (List (List Cell)) :=
  match a,b with
  | some x, some y => some (x ++ y)
  | _, _ => none

def explore (keep : Bool) : Nat → Nat → Nat → Cell → Dir → List Cell → List Rel →
    Option (List (List Cell))
  | 0, _, _, _, _, _, _ => none
  | fuel+1, t, code, p, d, xs, den =>
    if p.x < 0 then some (if keep then [xs] else []) else
    if t = 104 then (if endsOkay code then some [] else none) else
    match read den p xs with
    | .color b =>
      let d' := d.turn b
      explore keep fuel (t+1) (pushRead code t b) (moved d' p) d' (toggle p xs) den
    | .ask e =>
      let f := merge e
      let den' := den.map (liftRel f)
      joined (if impossible den' then some [] else
        explore keep fuel t code (liftCell f p) d (xs.map (liftCell f)) den')
        (explore keep fuel t code p d xs (e::den))

def rawCall (keep : Bool) (xs : List Cell) := explore keep 100000 0 0 ⟨0,0,0⟩ .east xs []

structure Stop (st : State) (n : Nat) : Prop where
  short : n ≤ 104
  inside : ∀ i<n, 0 ≤ (run st i).pos.1
  exit : n<104 → (run st n).pos.1 < 0
  finalRight : n=104 → 0 ≤ (run st n).pos.1

private def Result (keep : Bool) (st : State) (n : Nat) (outs : List (List Cell)) :=
  (n<104 → keep = true → ∃ xs ∈ outs, ∃ r, Uniform 0 r ∧ ink r xs = (run st n).board) ∧
  (n=104 → endsOkay (packReads (WordCriterion.readAt st) 104) = true)

private theorem result_mono {keep st n a b}
    (res : Result keep st n a) (subset : ∀ g ∈ a, g ∈ b) : Result keep st n b := by
  refine ⟨?_,res.2⟩
  intro ns hk
  obtain ⟨xs,hxs,wit⟩ := res.1 ns hk
  exact ⟨xs,subset _ hxs,wit⟩

private theorem explore_sound {keep fuel t code p d xs den outs st n r}
    (ok : explore keep fuel t code p d xs den = some outs)
    (stop : Stop st n) (before : t ≤ n) (hw : code = packReads (WordCriterion.readAt st) t)
    (state : run st t = ⟨p.val r,d,ink r xs⟩) (hd : Valid den r) (hu : Uniform 0 r) :
    Result keep st n outs := by
  induction fuel generalizing t code p d xs den outs with
  | zero => simp [explore] at ok
  | succ fuel ih =>
    have hx : (run st t).pos.1 = p.x := by rw [state]; rfl
    by_cases exitNow : p.x < 0
    · simp only [explore, exitNow, ite_true, Option.some.injEq] at ok
      have eq : t = n := by
        by_cases h : t<n
        · have := stop.inside t h; omega
        · omega
      have notLast : n ≠ 104 := by intro hn; have := stop.finalRight hn; rw [←eq] at this; omega
      refine ⟨?_,fun hn => False.elim (notLast hn)⟩
      intro _ hk
      have board := congrArg State.board state
      subst t; subst outs
      exact ⟨xs,by simp [hk],r,hu,board.symm⟩
    by_cases last : t = 104
    · simp only [explore, exitNow, ite_false, last, ite_true] at ok
      cases h : endsOkay code <;> simp [h] at ok
      have eq := stop.short
      exact ⟨fun hn _ => False.elim (by omega),fun _ => by simpa [hw,last] using h⟩
    have lt : t < n := by
      by_cases eq : t = n
      · have small := stop.short
        have out := stop.exit (by omega)
        rw [←eq] at out; omega
      · omega
    cases hr : read den p xs with
    | color b =>
      simp only [explore, exitNow, ite_false, last, hr] at ok
      have col := read_spec hd hu hr
      have bit : WordCriterion.readAt st t = b := by
        unfold WordCriterion.readAt; rw [state]; exact col
      apply ih ok (by omega) (by rw [packReads,←hw,bit]) _ hd
      change step (run st t) = _
      rw [state]
      simp only [step,col,moved_val,ink_toggle]
    | ask e =>
      simp only [explore, exitNow, ite_false, last, hr] at ok
      generalize hA : (if impossible (den.map (liftRel (merge e))) then
        some ([] : List (List Cell)) else
        explore keep fuel t code (liftCell (merge e) p) d (xs.map (liftCell (merge e)))
          (den.map (liftRel (merge e)))) = A at ok
      generalize hB : explore keep fuel t code p d xs (e::den) = B at ok
      cases A with
      | none => simp [joined] at ok
      | some left =>
        cases B with
        | none => simp [joined] at ok
        | some right =>
          simp only [joined,Option.some.injEq] at ok
          subst outs
          by_cases yes : e.holds r
          · have compat := merge_compat yes
            have vd := valid_compat compat hd
            rw [possible vd] at hA
            simp only [Bool.false_eq_true,ite_false] at hA
            apply result_mono (ih hA before hw ?_ vd)
            · exact fun _ h => List.mem_append_left _ h
            · simpa only [cell_compat compat,ink_compat compat] using state
          · have vd : Valid (e::den) r := by
              intro rel mem; rcases List.mem_cons.mp mem with rfl | tail
              · exact yes
              · exact hd _ tail
            exact result_mono (ih hB before hw state vd) (fun _ h => List.mem_append_right _ h)

theorem rawCall_sound {keep key outs st n r}
    (ok : rawCall keep key = some outs) (stop : Stop st n)
    (origin : st.pos = (0,0)) (dir : st.dir = .east) (board : ink r key = st.board)
    (zero : r 0 = 0) (hu : Uniform 0 r) :
    (n<104 → keep = true → ∃ xs ∈ outs, ∃ r, Uniform 0 r ∧ ink r xs = (run st n).board) ∧
    (n=104 → endsOkay (packReads (WordCriterion.readAt st) 104) = true) := by
  apply explore_sound ok stop (Nat.zero_le _) rfl (r := r) _ (by simp [Valid]) hu
  cases st; simp_all [run,Cell.val]

end Highway.Crossing.Prefix.Rows
