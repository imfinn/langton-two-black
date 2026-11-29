import ShortestHighway.Basic

namespace Highway

/-- An executable finite-board representation, used to certify a single block. -/
structure Frame where
  pos : Pos
  dir : Dir
  paint : List Pos
  deriving DecidableEq

def Frame.advance (f : Frame) : Frame :=
  let b := f.paint.contains f.pos
  let d := f.dir.turn b
  ⟨d.move f.pos, d, if b then f.paint.erase f.pos else f.pos :: f.paint⟩

def starter : Frame :=
  ⟨(0,0), .north, [(-1,1),(-1,2),(0,2),(0,3),(0,4),(0,5),(1,-1),(1,1),
    (1,2),(1,4),(2,-1),(2,2),(2,3),(3,0)]⟩

def reference : Nat → Frame
  | 0 => starter
  | n+1 => (reference n).advance

def standardSeed : State := ⟨starter.pos, starter.dir, starter.paint.contains⟩

theorem standardSeed_finite : FinitePaint standardSeed :=
  ⟨starter.paint, fun _ h => List.contains_iff_mem.mp h⟩

/-- The union of the forward rays of the block. On each diagonal and each
    x-parity, a ray starts at the first x-coordinate in this table. -/
def rayStart (j r : Int) : Int :=
  if j = -4 then 4+r else if j = -3 then 2+r else
  if j = -2 ∨ j = -1 then 2-r else if j = 2 ∨ j = 3 then -r else r

def onRay (p : Pos) : Bool :=
  decide (-4 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 6 ∧ rayStart (p.2-p.1) (p.1%2) ≤ p.1)

def pitch : Pos := (2,2)

private theorem ray_closed (q : Pos) (h : onRay q) : onRay (add q pitch) := by
  simp [onRay, add, pitch] at *
  have e : q.2 + 2 - (q.1+2) = q.2-q.1 := by omega
  rw [e]
  omega

private theorem visits : ∀ i : Fin 104, onRay (reference i.val).pos = true := by
  decide +kernel

private theorem nodups : ∀ i : Fin 104, (reference i.val).paint.Nodup := by
  decide +kernel

private theorem endPose : (reference 104).pos = pitch ∧ (reference 104).dir = .north := by
  decide +kernel

/-- At the end of a block all discrepancies with the shifted starter lie
    off the next block's entire forward read set. Check the two finite supports. -/
private theorem paintCheck :
    (reference 104).paint.all (fun p =>
      let q := (p.1-2,p.2-2)
      !onRay q || starter.paint.contains q) = true ∧
    starter.paint.all (fun q =>
      !onRay q || (reference 104).paint.contains (add q pitch)) = true := by
  decide +kernel

private theorem paint_agrees (q : Pos) (hr : onRay q) :
    (reference 104).paint.contains (add q pitch) = starter.paint.contains q := by
  have ha := List.all_eq_true.mp paintCheck.1
  have hb := List.all_eq_true.mp paintCheck.2
  cases hl : (reference 104).paint.contains (add q pitch) <;>
    cases hs : starter.paint.contains q <;> try rfl
  · have := hb q (List.contains_iff_mem.mp hs)
    simp [hr] at this
    exact (hl.symm.trans (List.contains_iff_mem.mpr this))
  · have := ha (add q pitch) (List.contains_iff_mem.mp hl)
    simp [add, pitch, hr] at this
    exact (List.contains_iff_mem.mpr this).symm.trans hs

private def Fits (s : State) (o : Pos) (f : Frame) : Prop :=
  s.pos = add f.pos o ∧ s.dir = f.dir ∧
  ∀ q, onRay q → s.board (add q o) = f.paint.contains q

private theorem move_add (d : Dir) (p o : Pos) :
    d.move (add p o) = add (d.move p) o := by
  cases d <;> apply Prod.ext <;> simp [Dir.move, add] <;> omega

private theorem same_offset (p q o : Pos) : add p o = add q o ↔ p = q := by
  simp [add, Prod.ext_iff]

private theorem advance_fits {s o f} (h : Fits s o f) (hr : onRay f.pos)
    (hn : f.paint.Nodup) : Fits (step s) o f.advance := by
  obtain ⟨hp, hd, hb⟩ := h
  have hc := hb f.pos hr
  refine ⟨?_, ?_, ?_⟩
  · simp [step, Frame.advance, hd, hp, hc, move_add]
  · simp [step, Frame.advance, hd, hp, hc]
  · intro q hq
    simp only [step, hp, same_offset, hb q hq, Frame.advance]
    by_cases b : f.paint.contains f.pos = true
    · have hm := List.contains_iff_mem.mp b
      simp only [b, ↓reduceIte]
      by_cases eq : q = f.pos
      · subst q
        simp [hm, hn.not_mem_erase]
      · have he : q ∈ f.paint.erase f.pos ↔ q ∈ f.paint := List.mem_erase_of_ne eq
        simp [eq, he]
    · have hm : f.pos ∉ f.paint := fun h => b (List.contains_iff_mem.mpr h)
      by_cases eq : q = f.pos
      · subst q
        simp [hm]
      · simp [hm, eq]

private theorem follow {s o} (h : Fits s o starter) (n : Nat) (hn : n ≤ 104) :
    Fits (run s n) o (reference n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact advance_fits (ih (by omega)) (visits ⟨n, by omega⟩) (nodups ⟨n, by omega⟩)

theorem reference_dir (n : Nat) (hn : n ≤ 104) :
    (run standardSeed n).dir = (reference n).dir :=
  (follow (show Fits standardSeed (0,0) starter by simp [Fits, standardSeed, add]) n hn).2.1

theorem reference_pos (n : Nat) (hn : n ≤ 104) :
    (run standardSeed n).pos = (reference n).pos := by
  have h := (follow (show Fits standardSeed (0,0) starter by simp [Fits, standardSeed, add]) n hn).1
  simpa [add] using h

private theorem restart {s o} (h : Fits s o starter) :
    Fits (run s 104) (add pitch o) starter := by
  obtain ⟨hp, hd, hb⟩ := follow h 104 (by decide)
  refine ⟨?_, hd.trans endPose.2, ?_⟩
  · rw [hp, endPose.1]
    simp [starter, add]
  · intro q hr
    have eq : add q (add pitch o) = add (add q pitch) o := by simp [add, Int.add_assoc]
    rw [eq, hb _ (ray_closed _ hr), paint_agrees q hr]

theorem standardSeed_translates : Translates standardSeed 0 104 (2,2) := by
  have init : Fits standardSeed (0,0) starter := by simp [Fits, standardSeed, add]
  have blocks (k : Nat) : Fits (run standardSeed (104*k)) ((2: Int)*k, (2: Int)*k) starter := by
    induction k with
    | zero => simpa [run] using init
    | succ k ih =>
      have h := restart ih
      rw [←run_add] at h
      simpa [Nat.mul_succ, add, pitch, Int.mul_add, Int.add_comm] using h
  have atTime (k r : Nat) (hr : r < 104) :
      Fits (run standardSeed (104*k+r)) (2*(k:Int),2*(k:Int)) (reference r) := by
    rw [run_add]
    exact follow (blocks k) r (by omega)
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> intro t <;> simp only [Nat.zero_add]
  all_goals
    have a := atTime (t/104) (t%104) (by omega)
    have b := atTime (t/104+1) (t%104) (by omega)
    rw [show 104*(t/104)+t%104 = t by omega] at a
    rw [show 104*(t/104+1)+t%104 = t+104 by omega] at b
  · rw [b.1, a.1]
    apply Prod.ext <;> simp [add, Int.mul_add] <;> omega
  · exact b.2.1.trans a.2.1.symm

theorem standard_future_onRay (t : Nat) : onRay (run standardSeed t).pos := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < 104
    · rw [reference_pos t (by omega)]
      exact visits ⟨t, ht⟩
    · have sh := standardSeed_translates.pos_shift (t-104)
      simp only [Nat.zero_add] at sh
      rw [show t-104+104=t by omega] at sh
      rw [sh]
      exact ray_closed _ (ih (t-104) (by omega))

end Highway
