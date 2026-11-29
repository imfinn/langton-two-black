import ShortestHighway.KernelContact

namespace Highway.Census.KernelContact

/-- Work for one theorem can be divided into small independent batches. The
checker uses one source record per natural number in a half-open range. -/
def checkRange (test : Nat → Bool) (first : Nat) : Nat → Bool
  | 0 => true
  | len+1 => test first && checkRange test (first+1) len

theorem range_of_check {P : Nat → Prop} {test : Nat → Bool}
    (sound : ∀ i, test i = true → P i) {first len}
    (ok : checkRange test first len = true) : Range P first len := by
  induction len generalizing first with
  | zero => intro i hlo hhi; omega
  | succ n ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    intro i hi hhi
    by_cases eq : i=first
    · exact eq ▸ sound first one
    · exact ih more i (by omega) (by omega)

end Highway.Census.KernelContact
