import Langton.MarkersReplay

/-!
Exact lifetime counts on three concrete boards. The only compiler-trusted
step here is the conjunction of the three finite replay checks.  The
classification of *other* one- or two-mark boards is not asserted.
-/

namespace Langton.Markers

open Records

private theorem certificates :
    (verify [] 15000 4542 ⟨false, -110, 8⟩ &&
     verify [(7,7)] 120000 56163 ⟨true, 263, 95⟩ &&
     verify [(-36,-11), (-2,-58)] 280000 146154 ⟨true, 308, 11⟩) = true := by
  native_decide

/-- The blank board, one mark at (7,7), and the indicated pair, respectively.
The head in each case starts at the origin facing north. -/
theorem record_witnesses :
    ExactlyDefects (seed []) 4542 ∧
    ExactlyDefects (seed [(7,7)]) 56163 ∧
    ExactlyDefects (seed [(-36,-11), (-2,-58)]) 146154 := by
  have hc := certificates
  simp only [Bool.and_eq_true] at hc
  exact ⟨(verify_sound hc.1.1).1, (verify_sound hc.1.2).1, (verify_sound hc.2).1⟩

/-- Certified phases at the specified cutoffs. No minimality of the
cutoffs is needed in counting all overlapping windows. -/
theorem record_phases :
    (∀ i, read (seed []) (15000+i) = standardBit (8+i)) ∧
    (∀ i, read (seed [(7,7)]) (120000+i) = standardBit (95+i)) ∧
    (∀ i, read (seed [(-36,-11), (-2,-58)]) (280000+i) = standardBit (11+i)) := by
  have hc := certificates
  simp only [Bool.and_eq_true] at hc
  exact ⟨(verify_sound hc.1.1).2, (verify_sound hc.1.2).2, (verify_sound hc.2).2⟩

end Langton.Markers
