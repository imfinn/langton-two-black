import FiveRow.Segments
import FiveRow.Interfaces

namespace FiveRow

theorem verifiedInterfaces : InterfaceRules where
  cap j hj := by
    interval_cases j
    · exact glueWCap0
    · exact glueWCap1
    · exact glueWCap2
    · exact glueWCap3
    · exact glueWCap4
  capPair := glueWCapPair
  wpPair i r := by cases r with
                   | zero => exact glueWPairLast i
                   | succ v => exact glueWPairMore i v
  wpNext i r := by cases r with
                   | zero => exact glueWNextLast i
                   | succ v => exact glueWNextMore i v
  wpDel := glueWPairDel
  wdDel := glueWDel
  wdNext := glueWNewGroup
  wMid := glueWDelMid
  wCenter := glueWMid
  initial := glueCenter
  center t j hj := by
    interval_cases j
    · exact glueEMid0 t
    · exact glueEMid1 t
    · exact glueEMid2 t
    · exact glueEMid3 t
  eStart := glueEMidPair
  epPair b i r := by
    cases b <;> cases r with
    | zero => first | exact glueEPairInnerLast i | exact glueEPairTopLast i
    | succ v => first | exact glueEPairInnerMore i v | exact glueEPairTopMore i v
  epNext b i r := by
    cases b <;> cases r with
    | zero => first | exact glueENextInnerLast i | exact glueENextTopLast i
    | succ v => first | exact glueENextInnerMore i v | exact glueENextTopMore i v
  epDel b := by cases b <;> first | exact glueEPairDelInnerMore | exact glueEPairDelTopMore
  epBottom := glueEPairDelInnerBottom
  edDel b k j hj := by
    cases b <;> interval_cases j
    · exact glueEDel0InnerMore k
    · exact glueEDel1InnerMore k
    · exact glueEDel2InnerMore k
    · exact glueEDel0TopMore k
    · exact glueEDel1TopMore k
    · exact glueEDel2TopMore k
  bottomDel j hj := by
    interval_cases j
    · exact glueEDel0InnerBottom
    · exact glueEDel1InnerBottom
    · exact glueEDel2InnerBottom
    · exact glueEDel3InnerBottom
    · exact glueEDel4InnerBottom
  edNext b := by
    cases b
    · exact glueENewInnerMore
    · exact glueENewTopMore
  edBottom := glueENewInnerLast
  leftWall := by decide
  rightWall := by decide

end FiveRow
