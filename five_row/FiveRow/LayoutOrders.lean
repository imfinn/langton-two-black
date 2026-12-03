import FiveRow.Layout
import FiveRow.LocalOrders

namespace FiveRow

private abbrev ValidList (enter : Bool) (exit : Option Bool) (cs : List Col) :=
    ∀ c ∈ cs, LocalOrder c enter exit

private theorem validCons {b e c cs} (hc : LocalOrder c b e) (hs : ValidList b e cs) :
    ValidList b e (c::cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact hc
  · exact hs _ h

private theorem validNil {b e} : ValidList b e [] := by simp [ValidList]

private theorem validCat {b e cs ds} (hc : ValidList b e cs) (hd : ValidList b e ds) :
    ValidList b e (cs ++ ds) := by
  intro c h
  exact (List.mem_append.mp h).elim (hc c) (hd c)

private theorem validWestPairs (i r : ℕ) : ValidList false (some true) (westPairs i r) := by
  induction r generalizing i with
  | zero => exact validCons (orderWPair0Last i) (validCons (orderWPair1Last i) validNil)
  | succ r ih => exact validCons (orderWPair0More i r) (validCons (orderWPair1More i r) (ih _))

private theorem validWestEarlier (u : ℕ) : ValidList false (some true) (westEarlier u) := by
  induction u with
  | zero => exact validNil
  | succ u ih =>
    exact validCat (validCat ih (validWestPairs _ _))
      (validCons (orderWDel0 u) (validCons (orderWDel1 u) validNil))

theorem westOrders (t : ℕ) : ∀ c ∈ westHalf t, LocalOrder c false (some true) :=
  validCat (validCat (validCat
    (validCons orderWCap0 (validCons orderWCap1 (validCons orderWCap2 (validCons orderWCap3
    (validCons orderWCap4 (validCons orderWCap5 validNil)))))) (validWestEarlier _)) (validWestPairs _ _))
    (validCons (orderWDel0 (t+2)) (validCons (orderWMid0 t) (validCons (orderWMid1 t) validNil)))

private theorem validEastPairs (b : Bool) (i r : ℕ) : ValidList true (some b) (eastPairs b i r) := by
  induction r generalizing i with
  | zero =>
    cases b
    · exact validCons (orderEPair0InnerLast i) (validCons (orderEPair1InnerLast i) validNil)
    · exact validCons (orderEPair0TopLast i) (validCons (orderEPair1TopLast i) validNil)
  | succ r ih =>
    cases b
    · exact validCons (orderEPair0InnerMore i r) (validCons (orderEPair1InnerMore i r) (ih _))
    · exact validCons (orderEPair0TopMore i r) (validCons (orderEPair1TopMore i r) (ih _))

def beforeTerminal (t : ℕ) := eastCenter (t+4) ++ eastPairs true 0 (t+2)
def terminal (t : ℕ) := ed 0 (t+3) true false
def afterTerminal (t : ℕ) :=
  [ed 1 (t+3) true false, ed 2 (t+3) true false, ed 3 (t+3) true false] ++ eastInner (t+1)

theorem eastSplit (t : ℕ) : eastHalf t = beforeTerminal t ++ terminal t :: afterTerminal t := by
  simp [eastHalf, beforeTerminal, afterTerminal, terminal, eastDel, List.append_assoc]

theorem beforeOrders (t : ℕ) : ∀ c ∈ beforeTerminal t, LocalOrder c true (some true) :=
  validCat (validCons (orderEMid0 t) (validCons (orderEMid1 t) (validCons (orderEMid2 t)
    (validCons (orderEMid3 t) (validCons (orderEMid4 t) validNil))))) (validEastPairs true _ _)

theorem terminalOrder (t : ℕ) : LocalOrder (terminal t) true none := orderEDel0TopMore (t+1)

private theorem validEastInner (u : ℕ) : ValidList true (some false) (eastInner u) := by
  induction u with
  | zero =>
    exact validCat (validEastPairs false 0 0)
      (validCons orderEDel0InnerBottom (validCons orderEDel1InnerBottom (validCons orderEDel2InnerBottom
      (validCons orderEDel3InnerBottom (validCons orderEDel4InnerBottom (validCons orderEDel5InnerBottom validNil))))))
  | succ u ih =>
    exact validCat (validCat (validEastPairs false _ _)
      (validCons (orderEDel0InnerMore u) (validCons (orderEDel1InnerMore u)
        (validCons (orderEDel2InnerMore u) (validCons (orderEDel3InnerMore u) validNil))))) ih

theorem afterOrders (t : ℕ) : ∀ c ∈ afterTerminal t, LocalOrder c true (some false) :=
  validCat (validCons (orderEDel1TopMore _) (validCons (orderEDel2TopMore _)
    (validCons (orderEDel3TopMore (t+1)) validNil))) (validEastInner _)

private theorem replay_inputs (m : ℕ) (ds : List ℕ) : (replay m ds).2.map Tx.input = ds := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih => simp [replay, ih]

theorem terminal_last_digit (t : ℕ) :
    (records (terminal t)).getLast?.map Tx.input = some 4 := by
  rw [← List.getLast?_map, records, replay_inputs]
  simp [terminal, ed, word, List.getLast?_append, wordPow]

theorem before_length (t : ℕ) : (beforeTerminal t).length = 2*(t+4)+3 := by
  simp [beforeTerminal, eastCenter]; omega

end FiveRow
