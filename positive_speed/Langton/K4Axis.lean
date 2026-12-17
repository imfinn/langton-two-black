import Langton.K4Normal
import Langton.B92SourceMotion
import Langton.B92Rec

/-! # A common transverse coordinate without an asymptotic velocity limit

Choose a single source and use its integer displacement. A joint return
carries one marked call of this source along with the root. Thus arbitrarily
late root displacements have bounded transverse coordinate, even when the
root is in a different role. A periodic path can do that only at zero
transverse drift. -/
namespace Langton.F63.B92.Replay
open K4 Finset
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

def slopeSize (v : Point) := v.1.natAbs + v.2.natAbs

def Moves (x : Film) (w : Word) (p : ℕ) (e : Point) :=
  ∀ t : ℤ, pos x (w*tick^(t+p)) = pos x (w*tick^t) + e

theorem copied_moves {w : Word} {U : Motion} (cp : CopyAt x U w) :
    Moves x w U.P U.drift := by
  intro t
  rw [(cp _).1,(cp t).1,U.moves,add_assoc]

include h
private theorem from_root (v : Point) (w : Word) (n : ℕ) :
    (normal v (pos x (w*tick^n)) - normal v (pos x w)).natAbs ≤ slopeSize v * n := by
  apply normal_lip
  induction n with
  | zero => simp [Near]
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    have ne : Near (pos x (w*tick^n*tick)) (pos x (w*tick^n)) 1 :=
      ⟨h.tick_dist _ true,h.tick_dist _ false⟩
    unfold Near at *
    omega

theorem bounded_normal {w : Word} {p : ℕ} {v e : Point}
    (hp : 0 < p) (move : Moves x w p e) (zero : normal v e = 0)
    {u : Word} (same : h.role u = h.role w) :
    (normal v (pos x u) - normal v (pos x w)).natAbs ≤ slopeSize v * p := by
  obtain ⟨z,eq,_⟩ := h.at_offset same
  let f (t : ℤ) := normal v (pos x (w*tick^t))
  have per : Function.Periodic f (p : ℤ) := by
    intro i
    simp only [f,move i,map_add,zero,add_zero]
  have red : f (z % p) = f z := by
    rw [Int.emod_def,mul_comm]
    simpa using per.sub_int_mul_eq (x:=z) (z / (p:ℤ))
  have a := Int.emod_nonneg z (by omega : (p:ℤ) ≠ 0)
  have b := Int.emod_lt_of_pos z (by omega : (0:ℤ) < p)
  rw [eq,← show f (z % p) = normal v (pos x (w*tick^z)) from red]
  let n := (z % p).toNat
  have hn : z%p = (n : ℤ) := by unfold n; omega
  rw [hn]
  unfold f
  rw [zpow_natCast]
  exact (h.from_root v w n).trans (Nat.mul_le_mul_left _ (by omega))

variable [LocallyFiniteOrder h.Role]

theorem common_normal (pr : h.Priority) (esc : Escapes x) (joint : Returns x) :
    ∃ v : Point, 0 < v.1 ∧ v.2 ≠ 0 ∧
      ∀ w : Word, ∀ p : ℕ, 0 < p → ∀ e : Point, Moves x w p e → normal v e = 0 := by
  obtain ⟨s,_,pure⟩ := h.source_below pr (h.role 1)
  obtain ⟨a,rfl⟩ := h.surj s
  obtain ⟨U,_,cp⟩ := h.motion esc a pure
  have dx : U.drift.1 ≠ 0 := U.tilted true
  have dy : U.drift.2 ≠ 0 := U.tilted false
  obtain ⟨v,vx,vy,axis⟩ : ∃ v : Point, 0 < v.1 ∧ v.2 ≠ 0 ∧ normal v U.drift = 0 := by
    rcases lt_or_gt_of_ne dx with neg|pos
    · exact ⟨-U.drift,by simpa,by simpa,by simp [normal_apply];ring⟩
    · exact ⟨U.drift,pos,dy,normal_self _⟩
  refine ⟨v,vx,vy,?_⟩
  intro w p hp e move
  let B := slopeSize v * U.P
  let C := slopeSize v * p
  obtain ⟨i,late,_,cop⟩ := (h.repeat_sites joint w {a} ((B+C+1)*p)).1
  obtain ⟨z,sz,_,d⟩ := cop a (mem_singleton_self _)
  have ret : (normal v (pos x (w*tick^i)) - normal v (pos x w)).natAbs ≤ B := by
    have eq : pos x (w*tick^i) - pos x w = pos x z - pos x a := by
      rw [sub_eq_sub_iff_add_eq_add] at d ⊢
      exact (add_comm _ _).trans d.symm
    rw [← map_sub,eq,map_sub]
    exact h.bounded_normal U.positive (copied_moves cp) axis sz
  let r := i % p
  let n := i / p
  have hn : B+C+1 ≤ n := (Nat.le_div_iff_mul_le hp).mpr late
  have small : (normal v (pos x (w*tick^r)) - normal v (pos x w)).natAbs ≤ C :=
    (h.from_root v w r).trans (Nat.mul_le_mul_left _ (Nat.mod_lt i hp).le)
  have step (m : ℕ) : normal v (pos x (w*tick^(r+p*m))) =
      normal v (pos x (w*tick^r)) + (m:ℤ) * normal v e := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,← add_assoc,← zpow_natCast, Nat.cast_add,move,map_add,zpow_natCast,ih]
      push_cast
      ring
  have eq := step n
  rw [show r+p*n=i from Nat.mod_add_div i p] at eq
  by_contra nonzero
  have positive : 0 < (normal v e).natAbs := by omega
  have high : n ≤ ((n:ℤ)*normal v e).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ positive
  omega
end Langton.F63.B92.Replay
