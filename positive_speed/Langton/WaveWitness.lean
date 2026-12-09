import Langton.WaveTail

/-!
The finite witness for duplication. The two cuts lie at x + y = -200
and x + y = -240. At every crossing we record the first pose in the new
region and the optional phase of the 2752-bit word. All three replays
must agree on this same list, translated by (-20,-20) at the second cut.
The last replay also checks a continuation to the standard highway.
-/

namespace Langton.Wave

def delta : Point := (-20, -20)

/-- A square of side 677 + 20j, including its boundary. -/
def box (j : ℕ) (p : Point) : Prop :=
  -640 - 20*(j : ℤ) ≤ p.1 ∧ p.1 ≤ 36 ∧ -640 - 20*(j : ℤ) ≤ p.2 ∧ p.2 ≤ 36

instance (j : ℕ) (p : Point) : Decidable (box j p) := by unfold box; infer_instance

def east (p : Point) : Bool := decide (-200 ≤ p.1 + p.2 ∧ box 0 p)

def strip (p : Point) : Bool := decide (-240 ≤ p.1 + p.2 ∧ p.1 + p.2 < -200 ∧ box 0 p)

def far (p : Point) : Bool := decide (p.1+p.2 < -240 ∧ box 0 p)

def zeroHead : Head := ⟨(0, 0), .north, none⟩

def stopHead : Head := ⟨(-186, -208), .north, some 587⟩

def seedMap : Table :=
  (((∅ : Table).insert (-399, -372) true).insert (-600, -579) true).insert (-200, -217) true

def gate : Head := ⟨(-112, -89), .west, none⟩

set_option maxRecDepth 4096 in
def rest : List Head := [
  ⟨(-112, -88), .north, none⟩,
  ⟨(-112, -89), .west, none⟩,
  ⟨(-111, -89), .north, none⟩,
  ⟨(-112, -89), .west, none⟩,
  ⟨(-110, -90), .north, none⟩,
  ⟨(-110, -91), .west, none⟩,
  ⟨(-110, -90), .north, none⟩,
  ⟨(-112, -89), .west, none⟩,
  ⟨(-112, -88), .north, none⟩,
  ⟨(-114, -87), .west, none⟩,
  ⟨(-114, -86), .north, none⟩,
  ⟨(-114, -87), .west, none⟩,
  ⟨(-112, -88), .north, none⟩,
  ⟨(-113, -88), .west, none⟩,
  ⟨(-111, -89), .north, none⟩,
  ⟨(-112, -89), .west, none⟩,
  ⟨(-111, -89), .north, none⟩,
  ⟨(-113, -88), .west, none⟩,
  ⟨(-78, -122), .north, none⟩,
  ⟨(-78, -123), .west, none⟩,
  ⟨(-78, -122), .north, none⟩,
  ⟨(-79, -122), .west, none⟩,
  ⟨(-79, -121), .north, none⟩,
  ⟨(-79, -122), .west, none⟩,
  ⟨(-78, -122), .north, none⟩,
  ⟨(-79, -122), .west, none⟩,
  ⟨(-79, -121), .north, none⟩,
  ⟨(-80, -121), .west, none⟩,
  ⟨(-80, -120), .north, none⟩,
  ⟨(-80, -121), .west, none⟩,
  ⟨(-76, -124), .north, none⟩,
  ⟨(-76, -125), .west, none⟩,
  ⟨(-76, -124), .north, none⟩,
  ⟨(-77, -124), .west, none⟩,
  ⟨(-77, -123), .north, none⟩,
  ⟨(-78, -123), .west, none⟩,
  ⟨(-77, -123), .north, none⟩,
  ⟨(-77, -124), .west, none⟩,
  ⟨(-77, -123), .north, none⟩,
  ⟨(-78, -123), .west, none⟩,
  ⟨(-78, -122), .north, none⟩,
  ⟨(-79, -122), .west, none⟩,
  ⟨(-78, -122), .north, none⟩,
  ⟨(-79, -122), .west, none⟩,
  ⟨(-79, -121), .north, none⟩,
  ⟨(-79, -122), .west, none⟩,
  ⟨(-77, -123), .north, none⟩,
  ⟨(-77, -124), .west, none⟩,
  ⟨(-77, -123), .north, none⟩,
  ⟨(-94, -107), .west, none⟩,
  ⟨(-94, -106), .north, none⟩,
  ⟨(-93, -108), .west, none⟩,
  ⟨(-93, -107), .north, none⟩,
  ⟨(-92, -109), .west, none⟩,
  ⟨(-92, -108), .north, none⟩,
  ⟨(-96, -105), .west, none⟩,
  ⟨(-96, -104), .north, none⟩,
  ⟨(-95, -106), .west, none⟩,
  ⟨(-95, -105), .north, none⟩,
  ⟨(-94, -107), .west, none⟩,
  ⟨(-93, -107), .north, none⟩,
  ⟨(-94, -107), .west, none⟩,
  ⟨(-92, -108), .north, none⟩,
  ⟨(-93, -108), .west, none⟩,
  ⟨(-93, -107), .north, none⟩,
  ⟨(-93, -108), .west, none⟩,
  ⟨(-92, -108), .north, none⟩,
  ⟨(-93, -108), .west, none⟩,
  ⟨(-93, -107), .north, none⟩,
  ⟨(-95, -106), .west, none⟩,
  ⟨(-94, -106), .north, none⟩,
  ⟨(-95, -106), .west, none⟩,
  ⟨(-95, -105), .north, none⟩,
  ⟨(-96, -105), .west, none⟩,
  ⟨(-95, -105), .north, none⟩,
  ⟨(-95, -106), .west, none⟩,
  ⟨(-95, -105), .north, none⟩,
  ⟨(-96, -105), .west, none⟩,
  ⟨(-93, -107), .north, none⟩,
  ⟨(-94, -107), .west, none⟩,
  ⟨(-94, -106), .north, none⟩,
  ⟨(-95, -106), .west, none⟩,
  ⟨(-86, -114), .north, none⟩,
  ⟨(-86, -115), .west, none⟩,
  ⟨(-86, -114), .north, none⟩,
  ⟨(-87, -114), .west, none⟩,
  ⟨(-87, -113), .north, none⟩,
  ⟨(-87, -114), .west, none⟩,
  ⟨(-86, -114), .north, none⟩,
  ⟨(-87, -114), .west, none⟩,
  ⟨(-87, -113), .north, none⟩,
  ⟨(-88, -113), .west, none⟩,
  ⟨(-88, -112), .north, none⟩,
  ⟨(-88, -113), .west, none⟩,
  ⟨(-84, -116), .north, none⟩,
  ⟨(-84, -117), .west, none⟩,
  ⟨(-84, -116), .north, none⟩,
  ⟨(-85, -116), .west, none⟩,
  ⟨(-85, -115), .north, none⟩,
  ⟨(-86, -115), .west, none⟩,
  ⟨(-85, -115), .north, none⟩,
  ⟨(-85, -116), .west, none⟩,
  ⟨(-85, -115), .north, none⟩,
  ⟨(-86, -115), .west, none⟩,
  ⟨(-86, -114), .north, none⟩,
  ⟨(-87, -114), .west, none⟩,
  ⟨(-86, -114), .north, none⟩,
  ⟨(-87, -114), .west, none⟩,
  ⟨(-87, -113), .north, none⟩,
  ⟨(-87, -114), .west, none⟩,
  ⟨(-85, -115), .north, none⟩,
  ⟨(-85, -116), .west, none⟩,
  ⟨(-85, -115), .north, none⟩,
  ⟨(-98, -103), .west, some 850⟩,
  ⟨(-98, -102), .north, some 851⟩,
  ⟨(-97, -104), .west, some 868⟩,
  ⟨(-97, -103), .north, some 869⟩,
  ⟨(-95, -106), .west, some 888⟩,
  ⟨(-95, -105), .north, some 889⟩,
  ⟨(-94, -107), .west, some 894⟩,
  ⟨(-91, -109), .north, some 905⟩,
  ⟨(-92, -109), .west, some 906⟩,
  ⟨(-90, -110), .north, some 915⟩,
  ⟨(-92, -109), .west, some 922⟩,
  ⟨(-92, -108), .north, some 923⟩,
  ⟨(-92, -109), .west, some 934⟩,
  ⟨(-74, -126), .north, some 1251⟩,
  ⟨(-74, -127), .west, some 1254⟩,
  ⟨(-74, -126), .north, some 1255⟩,
  ⟨(-75, -126), .west, some 1256⟩,
  ⟨(-75, -125), .north, some 1257⟩,
  ⟨(-76, -125), .west, some 1258⟩,
  ⟨(-75, -125), .north, some 1269⟩,
  ⟨(-75, -126), .west, some 1272⟩,
  ⟨(-75, -125), .north, some 1273⟩,
  ⟨(-76, -125), .west, some 1274⟩,
  ⟨(-77, -123), .north, some 1289⟩,
  ⟨(-77, -124), .west, some 1292⟩,
  ⟨(-77, -123), .north, some 1293⟩,
  ⟨(-78, -123), .west, some 1294⟩,
  ⟨(-78, -122), .north, some 1295⟩,
  ⟨(-82, -119), .west, some 1318⟩,
  ⟨(-82, -118), .north, some 1319⟩,
  ⟨(-82, -119), .west, some 1326⟩,
  ⟨(-78, -122), .north, some 1567⟩,
  ⟨(-79, -122), .west, some 1568⟩,
  ⟨(-79, -121), .north, some 1569⟩,
  ⟨(-80, -121), .west, some 1646⟩,
  ⟨(-79, -121), .north, some 1649⟩,
  ⟨(-80, -121), .west, some 1650⟩,
  ⟨(-80, -120), .north, some 1651⟩,
  ⟨(-80, -121), .west, some 1654⟩,
  ⟨(-77, -123), .north, some 1669⟩,
  ⟨(-75, -126), .west, some 1816⟩,
  ⟨(-74, -126), .north, some 1819⟩,
  ⟨(-75, -126), .west, some 1820⟩,
  ⟨(-75, -125), .north, some 1821⟩,
  ⟨(-75, -126), .west, some 1824⟩,
  ⟨(-73, -127), .north, some 2129⟩,
  ⟨(-74, -127), .west, some 2130⟩,
  ⟨(-74, -126), .north, some 2131⟩,
  ⟨(-75, -126), .west, some 2132⟩,
  ⟨(-74, -126), .north, some 2135⟩,
  ⟨(-74, -127), .west, some 2138⟩,
  ⟨(-74, -126), .north, some 2139⟩,
  ⟨(-75, -126), .west, some 2140⟩,
  ⟨(-75, -125), .north, some 2141⟩,
  ⟨(-76, -125), .west, some 2142⟩,
  ⟨(-76, -124), .north, some 2143⟩,
  ⟨(-77, -124), .west, some 2144⟩,
  ⟨(-77, -123), .north, some 2145⟩,
  ⟨(-78, -123), .west, some 2146⟩,
  ⟨(-77, -123), .north, some 2153⟩,
  ⟨(-77, -124), .west, some 2160⟩,
  ⟨(-77, -123), .north, some 2161⟩,
  ⟨(-73, -128), .west, some 2372⟩,
  ⟨(-73, -127), .north, some 2373⟩,
  ⟨(-76, -125), .west, some 2398⟩,
  ⟨(-75, -125), .north, some 2405⟩,
  ⟨(-76, -125), .west, some 2406⟩,
  ⟨(-74, -126), .north, some 2543⟩,
  ⟨(-72, -129), .west, some 2554⟩,
  ⟨(-77, -123), .north, some 2585⟩,
  ⟨(-78, -123), .west, some 2586⟩]

def startCheck : Option Table :=
  replay east 60000 ∅ zeroHead 44878 9707 [] (gate :: rest)

def slabCheck : Option Table :=
  replay strip 8000 ∅ gate 4160 2752 rest ((gate :: rest).map (Head.shift delta))

def endCheck : Option Table :=
  replay far 130000 seedMap (gate.shift delta) 117999 10144
    (rest.map (Head.shift delta)) [stopHead]

def onwards (out : Table) : Bool :=
  paint out stopHead.pos &&
  match walk terminalRegion (fun _ _ => true) 39736 0 out stopHead with
  | none => false
  | some (t, h) => cycleCheck t h

def certificate : Bool :=
  (startCheck.isSome && slabCheck.isSome) && (endCheck.map onwards).getD false

theorem certificate_ok : certificate = true := by native_decide

end Langton.Wave
