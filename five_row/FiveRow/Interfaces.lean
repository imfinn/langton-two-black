import FiveRow.Profile

/-! # Adjacent column crossing streams

For each interface, the certificate extracts affine repetition counts and checks
its two stream encodings in the kernel. The center has a distinguished initial
crossing, digit 1. All other streams match directly.
-/

namespace FiveRow
open Symbolic

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

local macro "affine_family" : tactic => `(tactic|
  (intro u v
   dsimp [realize, profile, Aff.val, wcap, wp, wd, wm, em, ep, ed]
   all_goals simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm]))

theorem glueWCap0 : rightEdge (records (wcap 0)) = leftEdge (records (wcap 1)) := by
  decide +kernel

theorem glueWCap1 : rightEdge (records (wcap 1)) = leftEdge (records (wcap 2)) := by
  decide +kernel

theorem glueWCap2 : rightEdge (records (wcap 2)) = leftEdge (records (wcap 3)) := by
  decide +kernel

theorem glueWCap3 : rightEdge (records (wcap 3)) = leftEdge (records (wcap 4)) := by
  decide +kernel

theorem glueWCap4 : rightEdge (records (wcap 4)) = leftEdge (records (wcap 5)) := by
  decide +kernel

theorem glueWCapPair : rightEdge (records (wcap 5)) = leftEdge (records (wp 0 0 1 false)) := by
  decide +kernel

theorem glueWPairLast (u : Nat) : rightEdge (records (wp 0 u 0 true)) = leftEdge (records (wp 1 u 0 true)) := by
  exact ordinary_glue
    (fun u v => (wp 0 u 0 true))
    (fun u v => (wp 1 u 0 true))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueWNextLast (u : Nat) : rightEdge (records (wp 1 u 1 false)) = leftEdge (records (wp 0 (u+1) 0 true)) := by
  exact ordinary_glue
    (fun u v => (wp 1 u 1 false))
    (fun u v => (wp 0 (u+1) 0 true))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueWPairMore (u v : Nat) : rightEdge (records (wp 0 u (v+1) false)) = leftEdge (records (wp 1 u (v+1) false)) := by
  exact ordinary_glue
    (fun u v => (wp 0 u (v+1) false))
    (fun u v => (wp 1 u (v+1) false))
    (by affine_family) (by affine_family) (by decide +kernel) u v

theorem glueWNextMore (u v : Nat) : rightEdge (records (wp 1 u (v+2) false)) = leftEdge (records (wp 0 (u+1) (v+1) false)) := by
  exact ordinary_glue
    (fun u v => (wp 1 u (v+2) false))
    (fun u v => (wp 0 (u+1) (v+1) false))
    (by affine_family) (by affine_family) (by decide +kernel) u v

theorem glueWPairDel (u : Nat) : rightEdge (records (wp 1 (u+1) 0 true)) = leftEdge (records (wd 0 (u+2))) := by
  exact ordinary_glue
    (fun u v => (wp 1 (u+1) 0 true))
    (fun u v => (wd 0 (u+2)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueWDel (u : Nat) : rightEdge (records (wd 0 (u+2))) = leftEdge (records (wd 1 (u+2))) := by
  exact ordinary_glue
    (fun u v => (wd 0 (u+2)))
    (fun u v => (wd 1 (u+2)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueWNewGroup (u : Nat) : rightEdge (records (wd 1 (u+2))) = leftEdge (records (wp 0 0 (u+2) false)) := by
  exact ordinary_glue
    (fun u v => (wd 1 (u+2)))
    (fun u v => (wp 0 0 (u+2) false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueWDelMid (u : Nat) : rightEdge (records (wd 0 (u+4))) = leftEdge (records (wm 0 (u+4))) := by
  exact ordinary_glue
    (fun u v => (wd 0 (u+4)))
    (fun u v => (wm 0 (u+4)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueWMid (u : Nat) : rightEdge (records (wm 0 (u+4))) = leftEdge (records (wm 1 (u+4))) := by
  exact ordinary_glue
    (fun u v => (wm 0 (u+4)))
    (fun u v => (wm 1 (u+4)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueCenter (u : Nat) : [1] ++ rightEdge (records (wm 1 (u+4))) = leftEdge (records (em 0 (u+4))) := by
  exact glue_sound [1]
    (fun u v => (wm 1 (u+4)))
    (fun u v => (em 0 (u+4)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEMid0 (u : Nat) : rightEdge (records (em 0 (u+4))) = leftEdge (records (em 1 (u+4))) := by
  exact ordinary_glue
    (fun u v => (em 0 (u+4)))
    (fun u v => (em 1 (u+4)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEMid1 (u : Nat) : rightEdge (records (em 1 (u+4))) = leftEdge (records (em 2 (u+4))) := by
  exact ordinary_glue
    (fun u v => (em 1 (u+4)))
    (fun u v => (em 2 (u+4)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEMid2 (u : Nat) : rightEdge (records (em 2 (u+4))) = leftEdge (records (em 3 (u+4))) := by
  exact ordinary_glue
    (fun u v => (em 2 (u+4)))
    (fun u v => (em 3 (u+4)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEMid3 (u : Nat) : rightEdge (records (em 3 (u+4))) = leftEdge (records (em 4 (u+4))) := by
  exact ordinary_glue
    (fun u v => (em 3 (u+4)))
    (fun u v => (em 4 (u+4)))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEMidPair (u : Nat) : rightEdge (records (em 4 (u+4))) = leftEdge (records (ep 0 0 (u+2) true false)) := by
  exact ordinary_glue
    (fun u v => (em 4 (u+4)))
    (fun u v => (ep 0 0 (u+2) true false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEPairInnerLast (u : Nat) : rightEdge (records (ep 0 u 0 false true)) = leftEdge (records (ep 1 u 0 false true)) := by
  exact ordinary_glue
    (fun u v => (ep 0 u 0 false true))
    (fun u v => (ep 1 u 0 false true))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueENextInnerLast (u : Nat) : rightEdge (records (ep 1 u 1 false false)) = leftEdge (records (ep 0 (u+1) 0 false true)) := by
  exact ordinary_glue
    (fun u v => (ep 1 u 1 false false))
    (fun u v => (ep 0 (u+1) 0 false true))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEPairInnerMore (u v : Nat) : rightEdge (records (ep 0 u (v+1) false false)) = leftEdge (records (ep 1 u (v+1) false false)) := by
  exact ordinary_glue
    (fun u v => (ep 0 u (v+1) false false))
    (fun u v => (ep 1 u (v+1) false false))
    (by affine_family) (by affine_family) (by decide +kernel) u v

theorem glueENextInnerMore (u v : Nat) : rightEdge (records (ep 1 u (v+2) false false)) = leftEdge (records (ep 0 (u+1) (v+1) false false)) := by
  exact ordinary_glue
    (fun u v => (ep 1 u (v+2) false false))
    (fun u v => (ep 0 (u+1) (v+1) false false))
    (by affine_family) (by affine_family) (by decide +kernel) u v

theorem glueEPairDelInnerMore (u : Nat) : rightEdge (records (ep 1 (u+1) 0 false true)) = leftEdge (records (ed 0 (u+2) false false)) := by
  exact ordinary_glue
    (fun u v => (ep 1 (u+1) 0 false true))
    (fun u v => (ed 0 (u+2) false false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEDel0InnerMore (u : Nat) : rightEdge (records (ed 0 (u+2) false false)) = leftEdge (records (ed 1 (u+2) false false)) := by
  exact ordinary_glue
    (fun u v => (ed 0 (u+2) false false))
    (fun u v => (ed 1 (u+2) false false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEDel1InnerMore (u : Nat) : rightEdge (records (ed 1 (u+2) false false)) = leftEdge (records (ed 2 (u+2) false false)) := by
  exact ordinary_glue
    (fun u v => (ed 1 (u+2) false false))
    (fun u v => (ed 2 (u+2) false false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEDel2InnerMore (u : Nat) : rightEdge (records (ed 2 (u+2) false false)) = leftEdge (records (ed 3 (u+2) false false)) := by
  exact ordinary_glue
    (fun u v => (ed 2 (u+2) false false))
    (fun u v => (ed 3 (u+2) false false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEPairDelInnerBottom : rightEdge (records (ep 1 0 0 false true)) = leftEdge (records (ed 0 1 false true)) := by
  decide +kernel

theorem glueEDel0InnerBottom : rightEdge (records (ed 0 1 false true)) = leftEdge (records (ed 1 1 false true)) := by
  decide +kernel

theorem glueEDel1InnerBottom : rightEdge (records (ed 1 1 false true)) = leftEdge (records (ed 2 1 false true)) := by
  decide +kernel

theorem glueEDel2InnerBottom : rightEdge (records (ed 2 1 false true)) = leftEdge (records (ed 3 1 false true)) := by
  decide +kernel

theorem glueEDel3InnerBottom : rightEdge (records (ed 3 1 false true)) = leftEdge (records (ed 4 1 false true)) := by
  decide +kernel

theorem glueEDel4InnerBottom : rightEdge (records (ed 4 1 false true)) = leftEdge (records (ed 5 1 false true)) := by
  decide +kernel

theorem glueENewInnerLast : rightEdge (records (ed 3 2 false false)) = leftEdge (records (ep 0 0 0 false true)) := by
  decide +kernel

theorem glueENewInnerMore (u : Nat) : rightEdge (records (ed 3 (u+3) false false)) = leftEdge (records (ep 0 0 (u+1) false false)) := by
  exact ordinary_glue
    (fun u v => (ed 3 (u+3) false false))
    (fun u v => (ep 0 0 (u+1) false false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEPairTopLast (u : Nat) : rightEdge (records (ep 0 u 0 true true)) = leftEdge (records (ep 1 u 0 true true)) := by
  exact ordinary_glue
    (fun u v => (ep 0 u 0 true true))
    (fun u v => (ep 1 u 0 true true))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueENextTopLast (u : Nat) : rightEdge (records (ep 1 u 1 true false)) = leftEdge (records (ep 0 (u+1) 0 true true)) := by
  exact ordinary_glue
    (fun u v => (ep 1 u 1 true false))
    (fun u v => (ep 0 (u+1) 0 true true))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEPairTopMore (u v : Nat) : rightEdge (records (ep 0 u (v+1) true false)) = leftEdge (records (ep 1 u (v+1) true false)) := by
  exact ordinary_glue
    (fun u v => (ep 0 u (v+1) true false))
    (fun u v => (ep 1 u (v+1) true false))
    (by affine_family) (by affine_family) (by decide +kernel) u v

theorem glueENextTopMore (u v : Nat) : rightEdge (records (ep 1 u (v+2) true false)) = leftEdge (records (ep 0 (u+1) (v+1) true false)) := by
  exact ordinary_glue
    (fun u v => (ep 1 u (v+2) true false))
    (fun u v => (ep 0 (u+1) (v+1) true false))
    (by affine_family) (by affine_family) (by decide +kernel) u v

theorem glueEPairDelTopMore (u : Nat) : rightEdge (records (ep 1 (u+1) 0 true true)) = leftEdge (records (ed 0 (u+2) true false)) := by
  exact ordinary_glue
    (fun u v => (ep 1 (u+1) 0 true true))
    (fun u v => (ed 0 (u+2) true false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEDel0TopMore (u : Nat) : rightEdge (records (ed 0 (u+2) true false)) = leftEdge (records (ed 1 (u+2) true false)) := by
  exact ordinary_glue
    (fun u v => (ed 0 (u+2) true false))
    (fun u v => (ed 1 (u+2) true false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEDel1TopMore (u : Nat) : rightEdge (records (ed 1 (u+2) true false)) = leftEdge (records (ed 2 (u+2) true false)) := by
  exact ordinary_glue
    (fun u v => (ed 1 (u+2) true false))
    (fun u v => (ed 2 (u+2) true false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueEDel2TopMore (u : Nat) : rightEdge (records (ed 2 (u+2) true false)) = leftEdge (records (ed 3 (u+2) true false)) := by
  exact ordinary_glue
    (fun u v => (ed 2 (u+2) true false))
    (fun u v => (ed 3 (u+2) true false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

theorem glueENewTopLast : rightEdge (records (ed 3 2 true false)) = leftEdge (records (ep 0 0 0 false true)) := by
  decide +kernel

theorem glueENewTopMore (u : Nat) : rightEdge (records (ed 3 (u+3) true false)) = leftEdge (records (ep 0 0 (u+1) false false)) := by
  exact ordinary_glue
    (fun u v => (ed 3 (u+3) true false))
    (fun u v => (ep 0 0 (u+1) false false))
    (by affine_family) (by affine_family) (by decide +kernel) u 0

end FiveRow
