import ShortestHighway.Census.Goal

namespace Highway
open WordCriterion

/-- The entire tail from the specified onset follows one placed, rotated
    phase of the explicit standard highway. -/
def StandardFrom (s : State) (o : Nat) : Prop :=
  ∃ (phase : Fin 104) (r : Rotation) (offset : Pos), ∀ n,
    (run s (o+n)).pos = placed r offset (run standardSeed (phase.val+n)).pos ∧
    (run s (o+n)).dir = r.dir (run standardSeed (phase.val+n)).dir

private theorem mod_reads {s o v} (tr : Translates s o 104 v) (i : Nat) :
    readAt s (o+i) = readAt s (o+i%104) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<104
    · rw [Nat.mod_eq_of_lt h]
    · have sh := period_reads tr (i-104)
      rw [show o+(i-104)+104=o+i by omega] at sh
      rw [sh,ih _ (show i-104<i by omega),show (i-104)%104=i%104 by omega]

theorem standard_at_given_onset {s o v} (tr : Translates s o 104 v) (std : Standard s) :
    StandardFrom s o := by
  have hm := (matches_iff_standard tr).mpr std
  obtain ⟨a,ha,hword⟩ := List.any_eq_true.mp hm
  let b := (104-a)%104
  have readEq (n : Nat) : readAt s (o+n) = readAt standardSeed (b+n) := by
    have hn : (b+n)%104 < 104 := by omega
    have eq := beq_iff_eq.mp (List.all_eq_true.mp hword _ (List.mem_range.mpr hn))
    have aLt := List.mem_range.mp ha
    have ha' : (a+(b+n)%104)%104 = n%104 := by dsimp [b]; omega
    rw [ha'] at eq
    have sh := mod_reads standardSeed_translates (b+n)
    simp only [Nat.zero_add] at sh
    exact (mod_reads tr n).trans (eq.trans sh.symm)
  have choose (d e : Dir) : ∃ r : Rotation, r.dir d=e := by
    cases d <;> cases e <;> first | exact ⟨.id,rfl⟩ | exact ⟨.ccw,rfl⟩ | exact ⟨.half,rfl⟩ | exact ⟨.cw,rfl⟩
  obtain ⟨r,hd⟩ := choose (run standardSeed b).dir (run s o).dir
  let p := r.pos (run standardSeed b).pos
  let off : Pos := ((run s o).pos.1-p.1,(run s o).pos.2-p.2)
  refine ⟨⟨b,by dsimp [b]; omega⟩,r,off,?_⟩
  intro n
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by apply Prod.ext <;> simp [placed,add,off,p] <;> omega,hd.symm⟩
  | succ n ih =>
    have prev (st : State) (i : Nat) : (run st (i+1)).dir = (run st i).dir.turn (readAt st i) := rfl
    have next (st : State) (i : Nat) : (run st (i+1)).pos = (run st (i+1)).dir.move (run st i).pos := rfl
    simp only [←Nat.add_assoc]
    have dirEq : (run s (o+n+1)).dir = r.dir (run standardSeed (b+n+1)).dir := by
      rw [prev, ih.2, readEq, turn_rot, prev]
    exact ⟨by rw [next, next standardSeed, dirEq, ih.1, move_placed],dirEq⟩

end Highway
