import Langton.MarkersPhysical
import Langton.MarkersWord

/-!
The complete length-ten census. `standardWord` is the literal 104-turn
dictionary used by `LangtonsAnt.highwayWord` in the shortest-highway project,
with 0 = white/right and 1 = black/left.  The second component of each
marker entry is a witness offset inside one copy of the 2,752-turn word.
-/

namespace Langton.Markers

def witnesses : List (List Bool × ℕ) :=
  [
    (bits "01010", 0),
    (bits "010011", 20),
    (bits "101001", 223),
    (bits "110111", 201),
    (bits "111011", 97),
    (bits "0100101", 701),
    (bits "1001001", 147),
    (bits "1001101", 21),
    (bits "1010111", 74),
    (bits "1100100", 146),
    (bits "1110010", 145),
    (bits "1110101", 379),
    (bits "00110011", 1462),
    (bits "00110101", 22),
    (bits "01011010", 2251),
    (bits "01100110", 1333),
    (bits "10010111", 102),
    (bits "10011001", 1461),
    (bits "10101101", 1663),
    (bits "10110010", 99),
    (bits "10110100", 580),
    (bits "10111101", 197),
    (bits "11011001", 98),
    (bits "11011011", 556),
    (bits "11100111", 139),
    (bits "000101101", 311),
    (bits "001000010", 84),
    (bits "001011000", 57),
    (bits "001101101", 554),
    (bits "100101100", 272),
    (bits "101000011", 27),
    (bits "101011001", 1324),
    (bits "101101100", 314),
    (bits "110000101", 109),
    (bits "0100001001", 15),
    (bits "1100001000", 80)
  ]

def dictionary : List (List Bool) := witnesses.map Prod.fst

def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

def onHighway (w : List Bool) : Bool :=
  ((List.range 104).map fun k => window standardBit k w.length).contains w

def hasMarker (w : List Bool) : Bool :=
  dictionary.any fun m => decide (m <:+: w)

def realizableTen := (allWords 10).filter physical

def standardTens := (List.range 104).map fun t => window standardBit t 10

def legal (w : List Bool) := standardTens.contains w

def legalTen := realizableTen.filter legal

def defectTen := realizableTen.filter fun w => !legal w

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem standard_length : standardWord.length = 104 := by decide +kernel

theorem dictionary_size : dictionary.length = 36 ∧ dictionary.Nodup := by decide +kernel

theorem witness_check : (witnesses.all fun p =>
    decide (p.2 + p.1.length ≤ 2752) &&
    (window waveBit p.2 p.1.length == p.1)) = true := by decide +kernel

theorem marker_check : (dictionary.all fun m =>
    decide (5 ≤ m.length ∧ m.length ≤ 10) && physical m && !onHighway m &&
    onHighway m.dropLast && onHighway m.tail) = true := by decide +kernel

end Langton.Markers
