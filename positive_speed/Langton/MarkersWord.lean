import Langton.Core

/-!
The 2,752-turn word, with the phase chosen at the first turn of the
three-cell episode (offset 306 in BLIND2752_WORD.txt).  The first turn
occupies the least significant bit.  A set bit means black, hence left.
-/

namespace Langton

def wavePacked : ℕ :=
  0x5b34f2685e10bc2cbd61a1ecd986619af78554f24f21ebc2a4af535bc266b0de10a685861bd0f5642ca5e17856186cc335e1661986685e10bc2bd9e6190ad0af661986685e10bc2b0d543d86a87b49a17842f0942f095e130cbc243dea17842f0a6193cf2161b7856f095e10bd861a87a17842cd0f4f3ca13cf27961b7bc2f0bc26f5ec9a10f7ada9e43d2795e90926f084f3c84d3c9e795e13ca1ef6d3c9087b326961a59618687a1e85861acbd61a1ecd35e10bc2b2161a619e685e130cbc243dea17842f0a6193cf2161aa1ecbc243dea17842f0a6193cf2161aa1ebc2797bc210f5861b42f0ac858698679a1784c32f090f7a85e10bc29864f3c8586a87a543d0ade121784279e424285e10bc2def0bdb279e485861bd7bc243dea17842f0a6193cf2161aa1ebc2797bc210f5861b42f0ac858698679a1784c32f090f7a85e10bc29864f3c8586a87a6f0843d618685e10bc2b2161aa

def waveBit (n : ℕ) : Bool := wavePacked.testBit (n % 2752)

/-- A contiguous finite episode of the ordinary orbit, with no wraparound
assumption on either side of the episode. -/
def HasWave (s : State) (onset copies : ℕ) : Prop :=
  ∀ i, i < copies * 2752 → read s (onset + i) = waveBit i

namespace Markers

/-- The binary spelling of the 104-turn word in LangtonsAnt.highwayWord, in the same phase. -/
def bits (text : String) : List Bool := text.toList.map (· == '1')

def standardWord : List Bool :=
  bits "11010000101111000010010000111101000010000111101000010110011110011000011001011011010110000110110000110000"

def standardBit (n : ℕ) : Bool := standardWord[n % 104]?.getD false

end Markers

end Langton
