import ShortestHighway.ShortCalls
import PeriodicWordFast

namespace Highway.Census

/-- Check whether two overlapping pieces of a 104-read prefix agree. -/
def echo (w P : Nat) : Bool :=
  ((w >>> P) % 2^(104-P)) == w % 2^(104-P)

theorem echo_of_reads {w P : Nat} (h : ∀ i, i+P < 104 → w.testBit (i+P) = w.testBit i) :
    echo w P = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases small : i < 104-P
  · simp [small, Nat.add_comm P i, h i (by omega)]
  · simp [small]

/-- Test all even lengths that could be an eligible period. The test is
    deliberately independent of heading and drift filters from the C++ census. -/
def goodPrefix (w : Nat) : Bool :=
  (List.range 52).all fun n =>
    let P := 2*(n+1)
    !echo w P || !LangtonsAnt.fastCheck P w.testBit ||
      (decide (P=104) && WordCriterion.matchesWord w.testBit)

/-- The list is an untrusted speed hint. Membership certifies only prefixes
    that pass the mathematical test. Omission can only make the checker fail. -/
private def hexLine (s : String) : Nat :=
  s.toList.foldl (fun a c => 16*a + if c ≤ '9' then c.toNat-48 else c.toNat-87) 0

/-- An optional starting cache generated from an independent prototype. The
    file stores successive positive differences of numerically sorted words. -/
def rawPrefixes : List Nat := Id.run do
  let mut last := 0
  let mut out := []
  for line in (include_str "../../short_census/prefix-cache.hex").splitOn "\n" do
    unless line.isEmpty do
      last := last + hexLine line
      out := last :: out
  return out

def checkedPrefixes : Std.HashSet Nat := Std.HashSet.ofList (rawPrefixes.filter goodPrefix)
/-- The fallback checks additional prefixes admitted by a conservative
    overapproximation of the real inlet histories. -/
def endsOkay (w : Nat) : Bool := checkedPrefixes.contains w || goodPrefix w

theorem endsOkay_sound {w P : Nat} (ok : endsOkay w = true) (pos : 0<P) (short : P≤104)
    (evenP : P%2=0) (periodic : ∀ i, i+P<104 → w.testBit (i+P)=w.testBit i) :
    WordCriterion.competingWord P w.testBit = false := by
  have hgood : goodPrefix w = true := by
    rcases Bool.or_eq_true_iff.mp ok with cached | checked
    · have mem := Std.HashSet.contains_iff_mem.mp cached
      have listed := List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp mem)
      exact (List.mem_filter.mp listed).2
    · exact checked
  let n := P/2-1
  have hp : 2*(n+1)=P := by dsimp [n]; omega
  have h := List.all_eq_true.mp hgood n (List.mem_range.mpr (by dsimp [n]; omega))
  rw [hp] at h
  dsimp only at h
  rw [echo_of_reads periodic,LangtonsAnt.fastCheck_eq] at h
  simp only [WordCriterion.competingWord]
  cases hcheck : LangtonsAnt.checkConsistentWord P w.testBit <;> simp_all

theorem endsOkay_excludes {w P} {reads : Nat → Bool} (ok : endsOkay w = true)
    (pos : 0<P) (short : P≤104) (evenP : P%2=0)
    (periodic : ∀ i, i+P<104 → w.testBit (i+P)=w.testBit i)
    (hr : ∀ i<P, w.testBit i = reads i) :
    WordCriterion.competingWord P reads = false := by
  have hw := endsOkay_sound ok pos short evenP periodic
  have iffcheck : LangtonsAnt.checkConsistentWord P w.testBit = true ↔
      LangtonsAnt.checkConsistentWord P reads = true := by
    simp only [LangtonsAnt.checkConsistentWord_iff]
    exact ⟨fun h => h.congr hr, fun h => h.congr (fun i hi => (hr i hi).symm)⟩
  unfold WordCriterion.competingWord at *
  cases hc : LangtonsAnt.checkConsistentWord P reads with
  | false => simp
  | true =>
    have hleft := iffcheck.mpr hc
    by_cases hp : P = 104
    · subst P
      have eq := WordCriterion.matches_congr hr
      simp_all
    · simp_all

end Highway.Census
