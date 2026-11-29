import ShortestHighway.Basic

namespace Highway

/-- An infinite checkerboard shows why finite initial paint matters. -/
def checkerboard : State :=
  ⟨(0,0), .north, fun p => decide ((p.1+p.2)%2=1)⟩

private def AtCorner (s : State) (k : Int) : Prop :=
  s.pos = (k,k) ∧ s.dir = .north ∧
    ∀ p : Pos, 2*k ≤ p.1+p.2 → s.board p = checkerboard.board p

private theorem staircase {s k} (corner : AtCorner s k) :
    ((step s).pos = (k+1,k) ∧ (step s).dir = .east) ∧ AtCorner (step (step s)) (k+1) := by
  obtain ⟨hp,hd,clear⟩ := corner
  have white : s.board (k,k) = false := by
    rw [clear _ (by dsimp; omega)]
    simp [checkerboard, show (k+k)%2 ≠ 1 by omega]
  have black : s.board (k+1,k) = true := by
    rw [clear _ (by dsimp; omega)]
    simp [checkerboard, show (k+1+k)%2 = 1 by omega]
  have he : (step s).dir = .east := by simp [step,hp,hd,white,Dir.turn]
  have ep : (step s).pos = (k+1,k) := by simp [step,hp,hd,white,Dir.turn,Dir.move]
  have eb : (step s).board (k+1,k) = true := by simp [step,hp,black,show k+1 ≠ k by omega]
  have hn : (step (step s)).dir = .north := by
    change (step s).dir.turn ((step s).board (step s).pos) = _
    rw [ep,eb,he]; rfl
  refine ⟨⟨ep,he⟩,?_,hn,?_⟩
  · change (step (step s)).dir.move (step s).pos = _
    rw [hn,ep]; rfl
  · intro p ahead
    have h₁ : p ≠ (k,k) := by rintro rfl; dsimp at ahead; omega
    have h₂ : p ≠ (k+1,k) := by rintro rfl; dsimp at ahead; omega
    change (if p = (step s).pos then _ else (step s).board p) = _
    rw [ep,ite_eq_right h₂]
    change (if p = s.pos then _ else s.board p) = _
    rw [hp,ite_eq_right h₁,clear _ (by omega)]

private theorem corners (n : Nat) : AtCorner (run checkerboard (2*n)) n := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (staircase ih).2

theorem checkerboard_translates : Translates checkerboard 0 2 (1,1) := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> intro i <;> simp only [Nat.zero_add]
  all_goals
    let n := i/2
    have e : i=2*n ∨ i=2*n+1 := by dsimp [n]; omega
    obtain ⟨posN,dirN,_⟩ := corners n
    obtain ⟨posS,dirS,_⟩ := corners (n+1)
    obtain ⟨posE,dirE⟩ := (staircase (corners n)).1
    obtain ⟨posF,dirF⟩ := (staircase (corners (n+1))).1
    rcases e with even|odd
  · rw [even,←Nat.mul_succ,posN,posS]
    simp [add]
  · rw [odd,show 2*n+1+2=2*(n+1)+1 by omega]
    change (step _).pos = add (step _).pos _
    rw [posE,posF]
    simp [add]
  · rw [even,←Nat.mul_succ,dirS,dirN]
  · rw [odd,show 2*n+1+2=2*(n+1)+1 by omega]
    change (step _).dir = (step _).dir
    rw [dirE,dirF]

end Highway
