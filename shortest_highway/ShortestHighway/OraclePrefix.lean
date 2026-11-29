import ShortestHighway.OracleBounds

namespace Highway.Crossing
namespace Prefix

/-- Coordinates of a physical point in a proper rotation sending the chosen
inward axis to east and its virgin cut to the vertical line x=0. -/
def place (a : Dir) (c : Int) (p : Pos) : Pos :=
  match a with
  | .east => (c+p.1,p.2)
  | .north => (-p.2,c+p.1)
  | .west => (-(c+p.1),-p.2)
  | .south => (p.2,-(c+p.1))

def localPos (a : Dir) (c : Int) (p : Pos) : Pos :=
  match a with
  | .east => (p.1-c,p.2)
  | .north => (p.2-c,-p.1)
  | .west => (-p.1-c,-p.2)
  | .south => (-p.2-c,p.1)

def localDir (a d : Dir) : Dir :=
  match a with
  | .east => d
  | .north => d.turn false
  | .west => (d.turn true).turn true
  | .south => d.turn true

theorem inv_place (a : Dir) (c : Int) (p : Pos) : place a c (localPos a c p) = p := by
  cases a <;> apply Prod.ext <;> simp [place, localPos] <;> omega

theorem inv_local (a : Dir) (c : Int) (p : Pos) : localPos a c (place a c p) = p := by
  cases a <;> apply Prod.ext <;> simp [place, localPos] <;> omega

theorem local_x (a : Dir) (c : Int) (p : Pos) : (localPos a c p).1 = coord a p - c := by
  cases a <;> rfl

theorem norm_turn (a d : Dir) (b : Bool) :
    localDir a (d.turn b) = (localDir a d).turn b := by
  cases a <;> cases d <;> cases b <;> rfl

theorem norm_move (a : Dir) (c : Int) (p : Pos) (d : Dir) :
    localPos a c (d.move p) = (localDir a d).move (localPos a c p) := by
  cases a <;> cases d <;> apply Prod.ext <;> simp [localDir, localPos, Dir.turn, Dir.move] <;> omega

private theorem norm_pos_eq (a : Dir) (c : Int) (p q : Pos) :
    place a c q = p ↔ q = localPos a c p :=
  ⟨fun h => by rw [← h, inv_local], fun h => by rw [h, inv_place]⟩

def status (p : Pos) (d : Dir) : Option (Pos × Dir) :=
  if 0 ≤ p.1 then some (p,d) else none

def normPose (a : Dir) (c : Int) : Option (Pos × Dir) → Option (Pos × Dir) :=
  Option.map fun (p,d) => (localPos a c p, localDir a d)

private theorem norm_active (a : Dir) (c : Int) (s : State) :
    normPose a c (active a c s) = status (localPos a c s.pos) (localDir a s.dir) := by
  by_cases h : c ≤ coord a s.pos <;> simp [active, h, normPose, status, local_x] <;> split <;> omega

/-- Finite certificates in local coordinates. A returned impulse permits an
arbitrary new inlet row. This overapproximates the native checker restriction. -/
inductive Safe (K : Nat) (depth parity : Int) : Nat → Option (Pos × Dir) → (Pos → Bool) → Prop where
  | done {B} : Safe K depth parity K none B
  | outside {k B} : (∀ y : Int, y % 2 = parity → Safe K depth parity (k+1) (some ((0,y),Dir.east)) B) →
      Safe K depth parity k none B
  | inside {k p d B} : p.1 < depth →
      Safe K depth parity k (status (step ⟨p,d,B⟩).pos (step ⟨p,d,B⟩).dir) (step ⟨p,d,B⟩).board →
      Safe K depth parity k (some (p,d)) B

private theorem closed_step {K depth parity k p d B} (h : @Safe K depth parity k (some (p,d)) B) :
    Safe K depth parity k (status (step ⟨p,d,B⟩).pos (step ⟨p,d,B⟩).dir) (step ⟨p,d,B⟩).board :=
  by cases h with | inside _ h => exact h

private theorem closed_entry {K depth parity k B} (h : @Safe K depth parity k none B) (hk : k < K) (y : Int) (hy : y % 2 = parity) :
    Safe K depth parity (k+1) (some ((0,y),Dir.east)) B := by
  cases h with
  | done => omega
  | outside h => exact h y hy

theorem bounded_of_safe {K depth}
    (certificate : ∀ parity : Int, Safe K depth parity 0 none (fun _ => false)) : BoundedDepth K depth := by
  intro a c cls k p d B reach bound
  let parity := (cls - c - (if a.horizontal then 1 else 0)) % 2
  have along {j pose ink} (h : Oracle a c cls j pose ink) (hj : j ≤ K) :
      Safe K depth parity j (normPose a c pose) (ink ∘ place a c) := by
    induction h with
    | blank => exact certificate parity
    | @enter k B p prev hcut hclass ih =>
      have hpclass : (localPos a c p).2 % 2 = parity := by
        dsimp [parity]
        cases a <;> simp_all [coord, entryClass, localPos, Dir.horizontal] <;> omega
      have h := closed_entry (ih (by omega)) (by omega) (localPos a c p).2 hpclass
      have hp : localPos a c p = (0,(localPos a c p).2) := Prod.ext (by rw [local_x,hcut]; omega) rfl
      have hd : localDir a a = .east := by cases a <;> rfl
      change Safe _ _ _ _ (some (localPos a c p, localDir a a)) _
      rw [hd, hp]
      exact h
    | @tick k p d B prev ih =>
      have h := closed_step (ih hj)
      rw [norm_active]
      have hcol : (B ∘ place a c) (localPos a c p) = B p := by simp [inv_place]
      have hb : (step ⟨p,d,B⟩).board ∘ place a c =
          (step ⟨localPos a c p, localDir a d, B ∘ place a c⟩).board := by
        funext q; simp [step, norm_pos_eq]
      rw [hb]
      simpa only [step, hcol, norm_turn, norm_move] using h
  have h := along reach bound
  change Safe K depth parity k (some (localPos a c p, localDir a d)) _ at h
  cases h with | inside hx _ => rw [local_x] at hx; omega

end Prefix
end Highway.Crossing
