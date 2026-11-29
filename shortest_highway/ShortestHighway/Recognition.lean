import ShortestHighway.Classification

namespace Highway

def placed (r : Rotation) (o p : Pos) := add (r.pos p) o

theorem placed_inj (r : Rotation) (o p q : Pos) : placed r o p = placed r o q ↔ p = q := by
  cases r <;> simp [placed, Rotation.pos, add, Prod.ext_iff] <;> omega

theorem turn_rot (r : Rotation) (d : Dir) (b : Bool) :
    (r.dir d).turn b = r.dir (d.turn b) := by
  cases d <;> cases r <;> cases b <;> rfl

theorem move_placed (r : Rotation) (o : Pos) (d : Dir) (p : Pos) :
    (r.dir d).move (placed r o p) = placed r o (d.move p) := by
  cases d <;> cases r <;> apply Prod.ext <;> simp [Rotation.dir, Rotation.pos, Dir.turn,
    Dir.move, placed, add] <;> omega

/-- All 104 phases and their future copies are covered by this agreement.
    Bits outside the placed rays are arbitrary. -/
def MatchesStandardSeed (s : State) (r : Rotation) (offset : Pos) : Prop :=
  s.pos = placed r offset standardSeed.pos ∧ s.dir = r.dir standardSeed.dir ∧
  ∀ q, onRay q → s.board (placed r offset q) = standardSeed.board q

theorem matched_motion {s r o} (h : MatchesStandardSeed s r o) (t : Nat) :
    (run s t).pos = placed r o (run standardSeed t).pos ∧
    (run s t).dir = r.dir (run standardSeed t).dir ∧
    ∀ q, onRay q → (run s t).board (placed r o q) = (run standardSeed t).board q := by
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨hp, hd, hb⟩ := ih
    have here := hb _ (standard_future_onRay t)
    exact ⟨by simp [run, step, hp, hd, here, turn_rot, move_placed],
           by simp [run, step, hp, hd, here, turn_rot],
           by intro q hq; simp only [run, step, hp, placed_inj, hb q hq]⟩

def CertifiedBy (s : State) (t : Nat) : Prop :=
  ∃ k ≤ t, ∃ r o, MatchesStandardSeed (run s k) r o

theorem standard_of_certifiedBy {s t} (cert : CertifiedBy s t) : Standard s := by
  obtain ⟨k, _, r, o, h⟩ := cert
  refine ⟨k, 0, r, o, ?_⟩
  intro n
  have m := matched_motion h n
  rw [run_add]
  simpa [placed] using And.intro m.1 m.2.1

end Highway
