import ExactTwoBlack
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

#check TwoBlack.exact_standard_highway
#check TwoBlack.exact_standard_word
#check TwoBlack.least_eventual_translating_period
#print axioms Highway.standard_from_of_period_104
#print axioms TwoBlack.exact_standard_from_of_permanent
#print axioms TwoBlack.exact_standard_highway

/- Compare the transitive axiom sets in this environment. The native checks are
those already used by Theorem A; the standard-word identification adds no axiom. -/
run_cmd
  let family ← collectAxioms ``TwoBlack.theoremA
  let classifier ← collectAxioms ``Highway.standard_from_of_period_104
  let combined ← collectAxioms ``TwoBlack.exact_standard_highway
  let word ← collectAxioms ``TwoBlack.exact_standard_word
  let least ← collectAxioms ``TwoBlack.least_eventual_translating_period
  let onset ← collectAxioms ``TwoBlack.exact_standard_from_of_permanent
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  unless classifier.size == standard.size && standard.all classifier.contains do
    throwError m!"Unexpected dependencies for the period-104 classification: {classifier}"
  unless onset.size == standard.size && standard.all onset.contains do
    throwError m!"Unexpected dependencies for the exact word at a given onset: {onset}"
  let native := family.filter fun a => !standard.contains a
  unless family.size == 64 && native.size == 61 &&
      native.all (fun a => a.toString.contains ".native_decide.ax_") do
    throwError m!"Unexpected dependencies for the two-black theorem: {family}"
  unless combined.size == family.size && combined.all family.contains do
    throwError m!"The combined theorem's axiom set differs from Theorem A's."
  unless word.size == family.size && word.all family.contains do
    throwError m!"The exact-word corollary’s axiom set differs from Theorem A’s."
  unless least.size == family.size && least.all family.contains do
    throwError m!"The least-period corollary’s axiom set differs from Theorem A’s."
  logInfo m!"The combined theorem uses exactly Theorem A's {family.size} axioms: \
    {standard.size} standard and {native.size} generated native computations."
