import ShortestHighway.Census.Batch00
import ShortestHighway.Census.Batch01
import ShortestHighway.Census.Batch02
import ShortestHighway.Census.Batch03
import ShortestHighway.Census.Batch04
import ShortestHighway.Census.Batch05
import ShortestHighway.Census.Batch06
import ShortestHighway.Census.Batch07
import ShortestHighway.Census.Batch08
import ShortestHighway.Census.Batch09
import ShortestHighway.Census.Batch10
import ShortestHighway.Census.Batch11
import ShortestHighway.Census.Batch12
import ShortestHighway.Census.Batch13
import ShortestHighway.Census.Batch14
import ShortestHighway.Census.Batch15
import ShortestHighway.Census.Batch16
import ShortestHighway.Census.Batch17
import ShortestHighway.Census.Batch18
import ShortestHighway.Census.Batch19
import ShortestHighway.Census.Batch20
import ShortestHighway.Census.Batch21
import ShortestHighway.Census.Batch22
import ShortestHighway.Census.Batch23
import ShortestHighway.Census.Batch24
import ShortestHighway.Census.Batch25
import ShortestHighway.Census.Batch26
import ShortestHighway.Census.Batch27
import ShortestHighway.Census.Batch28
import ShortestHighway.Census.Batch29

namespace Highway.Census

def table : List Row := [batch00, batch01, batch02, batch03, batch04, batch05, batch06, batch07, batch08, batch09, batch10, batch11, batch12, batch13, batch14, batch15, batch16, batch17, batch18, batch19, batch20, batch21, batch22, batch23, batch24, batch25, batch26, batch27, batch28, batch29].flatten
theorem table_valid : table.all passes = true := by
  simp [table, batch00_valid, batch01_valid, batch02_valid, batch03_valid, batch04_valid, batch05_valid, batch06_valid, batch07_valid, batch08_valid, batch09_valid, batch10_valid, batch11_valid, batch12_valid, batch13_valid, batch14_valid, batch15_valid, batch16_valid, batch17_valid, batch18_valid, batch19_valid, batch20_valid, batch21_valid, batch22_valid, batch23_valid, batch24_valid, batch25_valid, batch26_valid, batch27_valid, batch28_valid, batch29_valid]

theorem listed_word {e : Row} (member : e ∈ table)
    (hw : LangtonsAnt.ConsistentWord e.period (bits e)) :
    e.period = 104 ∧ WordCriterion.matchesWord (bits e) = true :=
  passes_sound (List.all_eq_true.mp table_valid e member) hw

end Highway.Census
