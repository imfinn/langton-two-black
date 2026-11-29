import ShortestHighway.Recognition
import PeriodicWordReduction

/-! An exact finite decision problem for the period lower bound and equality
case. Its very large Boolean search is defined here, not evaluated. -/
namespace Highway.WordCriterion

def readAt (s : State) (n : Nat) : Bool := (run s n).board (run s n).pos

private theorem dir_next (s : State) (n : Nat) :
    (run s (n+1)).dir = (run s n).dir.turn (readAt s n) := rfl

private theorem pos_next (s : State) (n : Nat) :
    (run s (n+1)).pos = (run s (n+1)).dir.move (run s n).pos := rfl

private theorem same_turn (d : Dir) (a b : Bool) (h : d.turn a = d.turn b) : a = b := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

theorem period_reads {s o P v} (tr : Translates s o P v) (t : Nat) :
    readAt s (o+t+P) = readAt s (o+t) := by
  have h := tr.dir_shift (t+1)
  rw [show o+(t+1)+P = (o+t+P)+1 by omega, show o+(t+1) = (o+t)+1 by omega,
      dir_next, dir_next, tr.dir_shift t] at h
  exact same_turn _ _ _ h

private theorem read_mod {s o v} (tr : Translates s o 104 v) (t : Nat) :
    readAt s (o+t) = readAt s (o+t%104) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 104
    · rw [Nat.mod_eq_of_lt h]
    · have eq := period_reads tr (t-104)
      rw [show o+(t-104)+104=o+t by omega] at eq
      rw [eq, ih (t-104) (by omega), show (t-104)%104=t%104 by omega]

private theorem standard_mod (n : Nat) : readAt standardSeed n = readAt standardSeed (n%104) := by
  simpa only [Nat.zero_add] using read_mod standardSeed_translates n

private theorem reaches_dir (d e : Dir) : ∃ r : Rotation, r.dir d = e := by
  cases d <;> cases e <;> first | exact ⟨.id,rfl⟩ | exact ⟨.ccw,rfl⟩ | exact ⟨.half,rfl⟩ | exact ⟨.cw,rfl⟩

private theorem standard_of_same_reads {s : State} (t : Nat)
    (hr : ∀ n, readAt s (t+n) = readAt standardSeed n) : Standard s := by
  obtain ⟨r,hd⟩ := reaches_dir (run standardSeed 0).dir (run s t).dir
  let p := r.pos (run standardSeed 0).pos
  let z : Pos := ((run s t).pos.1-p.1,(run s t).pos.2-p.2)
  refine ⟨t,0,r,z,?_⟩
  intro n
  simp only [Nat.zero_add]
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by apply Prod.ext <;> simp [p,z,add] <;> omega, hd.symm⟩
  | succ n ih =>
    rw [← Nat.add_assoc]
    have dirEq : (run s (t+n+1)).dir = r.dir (run standardSeed (n+1)).dir := by
      rw [dir_next s, dir_next standardSeed, ih.2, hr, turn_rot]
    exact ⟨by rw [pos_next s, pos_next standardSeed, dirEq, ih.1]; exact move_placed r z _ _, dirEq⟩

private theorem reads_of_match {s : State} {t ph : Nat} {r : Rotation} {z : Pos}
    (hr : ∀ n, (run s (t+n)).pos = add (r.pos (run standardSeed (ph+n)).pos) z ∧
      (run s (t+n)).dir = r.dir (run standardSeed (ph+n)).dir) (n : Nat) :
    readAt s (t+n) = readAt standardSeed (ph+n) := by
  have h := (hr (n+1)).2
  rw [←Nat.add_assoc, ←Nat.add_assoc, dir_next s, dir_next standardSeed, (hr n).2,
      ←turn_rot] at h
  exact same_turn _ _ _ h

/-- The finite word has a cyclic phase that agrees with the reference's 104 reads. -/
def matchesWord (w : Nat → Bool) : Bool :=
  (List.range 104).any fun a =>
    (List.range 104).all fun i => w ((a+i)%104) == readAt standardSeed i

theorem matches_iff_standard {s o v} (tr : Translates s o 104 v) :
    matchesWord (fun i => readAt s (o+i)) = true ↔ Standard s := by
  constructor
  · intro hm
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hm
    apply standard_of_same_reads (o+a)
    intro n
    have h := List.all_eq_true.mp ha (n%104) (List.mem_range.mpr (by omega))
    have he := beq_iff_eq.mp h
    rw [Nat.add_assoc, read_mod tr, standard_mod n]
    simpa only [show (a+n%104)%104 = (a+n)%104 by omega] using he
  · rintro ⟨t,ph,r,z,hr⟩
    let m := 104*(t+o+ph+1)+t-ph
    have hmo : o ≤ m := by dsimp [m]; omega
    have hmt : t ≤ m := by dsimp [m]; omega
    apply List.any_eq_true.mpr
    refine ⟨(m-o)%104,List.mem_range.mpr (by omega),List.all_eq_true.mpr ?_⟩
    intro i hi
    apply beq_iff_eq.mpr
    have hi' := List.mem_range.mp hi
    have hx := reads_of_match hr (m-t+i)
    rw [show t+(m-t+i) = o+(m-o+i) by omega, read_mod tr, standard_mod] at hx
    have h1 : ((m-o)%104+i)%104 = (m-o+i)%104 := by omega
    have h2 : (ph+(m-t+i))%104 = i := by dsimp [m] at *; omega
    simpa only [h1,h2] using hx

private def fromPriorDir : LangtonsAnt.Direction → Dir
  | .north => .north | .east => .east | .south => .south | .west => .west

private def fromPrior (s : LangtonsAnt.State) : State :=
  ⟨s.pos,fromPriorDir s.dir,s.board⟩

private theorem roundtrip (s : LangtonsAnt.State) : toPrior (fromPrior s) = s := by
  obtain ⟨b,p,d⟩ := s
  cases d <;> rfl

private theorem dir_roundtrip (s : State) : fromPriorDir (toPrior s).dir = s.dir := by
  obtain ⟨p,d,b⟩ := s
  cases d <;> rfl

private theorem read_bridge (s : State) (n : Nat) :
    LangtonsAnt.readColor (toPrior s) n = readAt s n := by
  rw [LangtonsAnt.readColor, toPrior_run]
  rfl

theorem actual_word_consistent {s o P v} (f : FinitePaint s) (tr : Translates s o P v) :
    LangtonsAnt.ConsistentWord P (fun i => readAt s (o+i)) := by
  have h := LangtonsAnt.periodic_tail_consistent_at_start (s := toPrior s) f tr.positive (toPrior_translates tr)
  simpa only [read_bridge] using h

private theorem word_realizable {P : Nat} {w : Nat → Bool} (hP : 0 < P)
    (hw : LangtonsAnt.ConsistentWord P w) :
    ∃ s, FinitePaint s ∧ Translates s 0 P (LangtonsAnt.wordDrift P w) ∧
      ∀ n, readAt s n = w (n%P) := by
  obtain ⟨a,ha,ht,hr⟩ := hw.realizable hP
  let s := fromPrior a
  have e : toPrior s = a := roundtrip a
  refine ⟨s, ha, ⟨hP,hw.2.1,?_,?_⟩,?_⟩
  · intro n
    have h := (ht n (Nat.zero_le n)).1
    rw [←e,toPrior_run,toPrior_run] at h
    simpa only [Nat.zero_add, toPrior, add] using h
  · intro n
    have h := (ht n (Nat.zero_le n)).2
    rw [←e,toPrior_run,toPrior_run] at h
    simpa only [Nat.zero_add,dir_roundtrip] using congrArg fromPriorDir h
  · intro n
    simpa only [←e,read_bridge] using hr n

theorem matches_congr {w u : Nat → Bool} (h : ∀ i, i < 104 → w i = u i) :
    matchesWord w = true ↔ matchesWord u = true := by
  unfold matchesWord
  simp only [List.any_eq_true,List.all_eq_true,beq_iff_eq,List.mem_range]
  constructor <;> rintro ⟨a,ha,hh⟩ <;> refine ⟨a,ha,fun i hi => ?_⟩
  · rw [←h _ (by omega)]
    exact hh i hi
  · rw [h _ (by omega)]
    exact hh i hi

/-- At lengths below 104 every consistent word fails the requested claim.
At 104 only a word outside the standard cyclic class fails it. -/
def checkPeriod (P : Nat) : Bool :=
  (List.range (2^P)).all fun c =>
    !LangtonsAnt.checkConsistentWord P (fun i => c.testBit i) ||
      (decide (P = 104) && matchesWord (fun i => c.testBit i))

private theorem checkPeriod_iff {P : Nat} :
    checkPeriod P = true ↔
      ∀ w, LangtonsAnt.ConsistentWord P w → P = 104 ∧ matchesWord w = true := by
  constructor
  · intro h w hw
    let c := LangtonsAnt.encodeWord P w
    have agree : ∀ i, i < P → c.val.testBit i = w i :=
      fun i hi => LangtonsAnt.encodedWord_encodeWord w hi
    have hc := List.all_eq_true.mp h c.val (List.mem_range.mpr c.isLt)
    have hgood := (LangtonsAnt.checkConsistentWord_iff P _).mpr (hw.congr (fun i hi => (agree i hi).symm))
    simp only [hgood,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨rfl,hm⟩ := hc
    exact ⟨rfl,(matches_congr agree).mp hm⟩
  · intro h
    apply List.all_eq_true.mpr
    intro c _
    cases e : LangtonsAnt.checkConsistentWord P (fun i => c.testBit i) with
    | false => simp
    | true =>
      obtain ⟨rfl,hm⟩ := h _ ((LangtonsAnt.checkConsistentWord_iff _ _).mp e)
      simp [hm]

/-- There are 46 unchecked even lengths, from 14 to 104 inclusive.
The baseline and parity lemmas discharge all remaining lengths below 104. -/
def verifyShortest (numberOfCases : Nat) : Bool :=
  (List.range numberOfCases).all fun j => checkPeriod (14+2*j)

/-- The finite Boolean is true exactly when the universal lower bound and
the equality-case classification both hold for genuine finite-paint orbits. -/
theorem verifyShortest_iff :
    verifyShortest 46 = true ↔
      ∀ (s : State) (o P : Nat) (v : Pos), FinitePaint s → Translates s o P v →
        104 ≤ P ∧ (P = 104 → Standard s) := by
  constructor
  · intro h s o P v finite tr
    by_cases small : P ≤ 104
    · have h14 := fourteen_le_period finite tr
      have evenP := tr.parity.1
      have hp : 14+2*((P-14)/2) = P := by omega
      have hj := List.all_eq_true.mp h ((P-14)/2) (List.mem_range.mpr (by omega))
      rw [hp] at hj
      obtain ⟨rfl,hm⟩ := checkPeriod_iff.mp hj _ (actual_word_consistent finite tr)
      exact ⟨Nat.le_refl _,fun _ => (matches_iff_standard tr).mp hm⟩
    · exact ⟨by omega,by omega⟩
  · intro h
    apply List.all_eq_true.mpr
    intro j hj
    have hj' := List.mem_range.mp hj
    let P := 14+2*j
    change checkPeriod P = true
    apply checkPeriod_iff.mpr
    intro w hw
    obtain ⟨s,hs,tr,hr⟩ := word_realizable (P := P) (by dsimp [P]; omega) hw
    have ⟨lb,unique⟩ := h s 0 P _ hs tr
    have eq : P = 104 := by dsimp [P] at *; omega
    refine ⟨eq,?_⟩
    have hm := (matches_iff_standard (eq ▸ tr : Translates s 0 104 _)).mpr (unique eq)
    apply (matches_congr (w := fun i => readAt s (0+i)) (u := w) ?_).mp hm
    intro i hi
    simp only [Nat.zero_add,hr,eq,Nat.mod_eq_of_lt hi]

end Highway.WordCriterion
