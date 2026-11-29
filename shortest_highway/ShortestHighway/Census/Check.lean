import ShortestHighway.ShortCalls
import PeriodicWordFast

namespace Highway.Census
open LangtonsAnt (Point Direction move turn wordTrace wordPos checkEarlierPhase ConsistentWord)

structure Row where
  period : Nat
  word : Nat
  witness : Nat
  path : Nat
  deriving DecidableEq

def bits (e : Row) := e.word.testBit

/-- Each 16-bit field packs one pose. Signed coordinates are biased by 64,
    separately checked through their decoded transition equations. -/
def pose (packed i : Nat) : Point × Direction :=
  let z := packed >>> (16*i)
  let d := match z%4 with
    | 0 => Direction.north | 1 => .east | 2 => .south | _ => .west
  (((((z>>>9)%128 : Nat) : Int)-64, (((z>>>2)%128 : Nat) : Int)-64),d)

def pathOK (e : Row) : Bool :=
  pose e.path 0 == ((0,0),Direction.north) && (List.range e.period).all fun i =>
    let cur := pose e.path i
    let next := turn (bits e i) cur.2
    pose e.path (i+1) == (move cur.1 next, next)

private theorem pathOK_spec {e : Row} (h : pathOK e = true) :
    ∀ j ≤ e.period, pose e.path j = wordTrace (bits e) j := by
  unfold pathOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨start, steps⟩ := h
  intro j hj
  induction j with
  | zero => exact beq_iff_eq.mp start
  | succ j ih =>
    have hh := beq_iff_eq.mp (List.all_eq_true.mp steps j (List.mem_range.mpr (by omega)))
    have before := ih (by omega)
    simpa only [before, wordTrace] using hh

/-- Compact replay of the causal-parity obstruction at the supplied phase.
    A certificate alternatively supplies a cyclic phase of the standard word
    by storing 104 plus that phase. -/
def passes (e : Row) : Bool := Id.run do
  let i := e.witness
  let P := e.period
  if i < P then
    let pos := fun j => (pose e.path j).1
    let earlier := (List.range P).filter (checkEarlierPhase pos (pos P) i)
    return pathOK e && (bits e i != decide (earlier.length%2 = 1))
  return P == 104 && (List.range 104).all (fun j =>
    bits e ((e.witness-104+j)%104) == standardBits.testBit j)
where
  standardBits : Nat := 0x30d86b698679a17842f090f42c

theorem passes_sound {e : Row} (h : passes e = true) (hw : ConsistentWord e.period (bits e)) :
    e.period = 104 ∧ WordCriterion.matchesWord (bits e) = true := by
  unfold passes at h
  simp only [Id.run, pure, Pure.pure] at h
  split at h
  · rename_i small
    simp only [Bool.and_eq_true] at h
    obtain ⟨path, rejection⟩ := h
    have spec (j : Nat) (hj : j ≤ e.period) :
        (pose e.path j).1 = wordPos (bits e) j :=
      congrArg Prod.fst (pathOK_spec path j hj)
    have all : (List.range e.period).filter
        (checkEarlierPhase (fun j => (pose e.path j).1)
          (pose e.path e.period).1 e.witness) =
        LangtonsAnt.priorPhases e.period (bits e) e.witness := by
      apply List.filter_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      simp only [checkEarlierPhase, spec _ (Nat.le_refl _), spec _ (Nat.le_of_lt small),
        spec _ (Nat.le_of_lt hj'), LangtonsAnt.wordDrift]
      rfl
    simp only [all, hw.2.2 _ small, bne_self_eq_false] at rejection
    contradiction
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hp,hh⟩ := h
    have ep := beq_iff_eq.mp hp
    refine ⟨ep,List.any_eq_true.mpr ?_⟩
    refine ⟨(e.witness-104)%104,List.mem_range.mpr (by omega),List.all_eq_true.mpr ?_⟩
    intro j hj
    have rr := List.all_eq_true.mp hh j hj
    have modEq : ((e.witness-104)%104+j)%104 = (e.witness-104+j)%104 := by omega
    rw [modEq]
    have ref : ∀ i : Fin 104, passes.standardBits.testBit i.val =
        WordCriterion.readAt standardSeed i.val := by decide +kernel
    rw [←ref ⟨j,List.mem_range.mp hj⟩]
    exact rr

end Highway.Census
