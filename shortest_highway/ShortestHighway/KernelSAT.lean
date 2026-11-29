import ShortestHighway.KernelSATByte
import ShortestHighway.SixAdmissions
import ShortestHighway.Census.Ends

namespace Highway.KernelCensus
open LangtonsAnt (ConsistentWord wordTrace wordDrift Direction)
open Highway.Census

private def inv : LangtonsAnt.Direction → Dir
 | .north => .north | .east => .east | .south => .south | .west => .west

private def unmap (s : LangtonsAnt.State) : State := ⟨s.pos,inv s.dir,s.board⟩

private theorem invert (s : LangtonsAnt.State) : toPrior (unmap s) = s := by
  obtain ⟨_,_,d⟩ := s; cases d <;> rfl

private theorem dirInv (s : State) : inv (toPrior s).dir = s.dir := by
  obtain ⟨_,d,_⟩ := s; cases d <;> rfl

private theorem realize {P : Nat} {w : Nat → Bool} (pos : 0<P) (hw : ConsistentWord P w) :
    ∃ s, FinitePaint s ∧ Translates s 0 P (wordDrift P w) := by
  obtain ⟨a,fa,tr,_⟩ := hw.realizable pos
  let s := unmap a
  have e : toPrior s = a := invert a
  refine ⟨s,fa,⟨pos,hw.2.1,?_,?_⟩⟩ <;> intro t
  · have h := (tr t (by omega)).1
    rw [←e,toPrior_run,toPrior_run] at h; simpa [toPrior,add] using h
  · have h := (tr t (by omega)).2
    rw [←e,toPrior_run,toPrior_run] at h
    simpa [dirInv] using congrArg inv h

def eligible (P : Nat) (q : Pose) : Bool :=
  let x := q.1.1
  let y := q.1.2
  decide (q.2 = .north ∧ (2 ≤ x ∨ 2 ≤ -x ∨ 2 ≤ y ∨ 2 ≤ -y) ∧
    26*x ≤ (P:Int) ∧ 26*(-x) ≤ (P:Int) ∧ 26*y ≤ (P:Int) ∧ 26*(-y) ≤ (P:Int))

private theorem eligible_of_consistent {P w} (pos : 0<P) (hw : ConsistentWord P w) :
    eligible P (wordTrace w P) = true := by
  obtain ⟨s,fs,tr⟩ := realize pos hw
  obtain ⟨a,large⟩ := Crossing.large_coordinate fs tr
  have bound (d : Dir) : 26*Crossing.coord d (wordDrift P w) ≤ (P:Int) :=
    Crossing.slope_of_affine tr d 26 (Crossing.affine_of_admissions
      (Crossing.cuts_of_boundedDepth Crossing.sixAdmissions (by decide) fs) d)
  have e := bound .east; have w' := bound .west
  have n := bound .north; have s' := bound .south
  simp only [Crossing.coord] at e w' n s'
  apply decide_eq_true
  exact ⟨hw.1,by cases a <;> simp only [Crossing.coord] at large <;> simp_all [wordDrift,LangtonsAnt.wordPos],e,w',n,s'⟩

structure Entry where
  word : Nat
  hints : Nat
  path : Nat

def rowAt (e : Entry) (k : Nat) : Row :=
  ⟨2*(k+1), e.word, (e.hints >>> (8*k))%256, e.path⟩

def checkEntry (e : Entry) : Bool :=
  (List.range 52).all fun k =>
    let p := 2*(k+1)
    !echo e.word p || !eligible p (quickPose e.word p) || passes (rowAt e k)

theorem good_of_entry {e : Entry} (valid : checkEntry e = true) : goodPrefix e.word = true := by
  apply List.all_eq_true.mpr
  intro k hk
  let P := 2*(k+1)
  have h := List.all_eq_true.mp valid k hk
  change (!echo e.word P || !eligible P (quickPose e.word P) || passes (rowAt e k)) = true at h
  change (!echo e.word P || !LangtonsAnt.fastCheck P e.word.testBit ||
    (decide (P=104) && WordCriterion.matchesWord e.word.testBit)) = true
  cases ec : echo e.word P <;> simp [ec] at h ⊢
  rw [LangtonsAnt.fastCheck_eq]
  cases fc : LangtonsAnt.checkConsistentWord P e.word.testBit <;> simp
  have hw := (LangtonsAnt.checkConsistentWord_iff _ _).mp fc
  have el := eligible_of_consistent (show 0<P by dsimp [P]; omega) hw
  rw [quickPose_spec,el] at h
  exact passes_sound (by simpa using h) hw

inductive Index where
  | leaf (words : List Nat)
  | fork (split : Nat) (left right : Index)

def Index.contains : Index → Nat → Bool
  | .leaf words,w => words.contains w
  | .fork k l r,w => if w < k then l.contains w else r.contains w

def Safe (ix : Index) := ∀ w, ix.contains w = true → goodPrefix w = true

theorem leafSafe {es : List Entry} (h : es.all checkEntry = true) :
    Safe (.leaf (es.map Entry.word)) := by
  intro w hw
  have mem := List.contains_iff_mem.mp hw
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  exact good_of_entry (List.all_eq_true.mp h _ he)

theorem forkSafe {k l r} (hl : Safe l) (hr : Safe r) : Safe (.fork k l r) := by
  intro w hw; simp only [Index.contains] at hw
  split at hw
  · exact hl _ hw
  · exact hr _ hw

end Highway.KernelCensus
