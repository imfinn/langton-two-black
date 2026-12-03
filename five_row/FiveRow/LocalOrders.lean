import FiveRow.Chronology

namespace FiveRow
open Symbolic

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

local macro "affine_family" : tactic => `(tactic|
  (intro u v
   dsimp [realize, profile, Aff.val, wcap, wp, wd, wm, em, ep, ed]
   all_goals simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm]))

theorem orderWCap0 : LocalOrder (wcap 0) false (some true) :=
  localOrder_sound (fun u v => (wcap 0)) false (some true)
    (by affine_family) (by decide +kernel) 0 0

theorem orderWCap1 : LocalOrder (wcap 1) false (some true) :=
  localOrder_sound (fun u v => (wcap 1)) false (some true)
    (by affine_family) (by decide +kernel) 0 0

theorem orderWCap2 : LocalOrder (wcap 2) false (some true) :=
  localOrder_sound (fun u v => (wcap 2)) false (some true)
    (by affine_family) (by decide +kernel) 0 0

theorem orderWCap3 : LocalOrder (wcap 3) false (some true) :=
  localOrder_sound (fun u v => (wcap 3)) false (some true)
    (by affine_family) (by decide +kernel) 0 0

theorem orderWCap4 : LocalOrder (wcap 4) false (some true) :=
  localOrder_sound (fun u v => (wcap 4)) false (some true)
    (by affine_family) (by decide +kernel) 0 0

theorem orderWCap5 : LocalOrder (wcap 5) false (some true) :=
  localOrder_sound (fun u v => (wcap 5)) false (some true)
    (by affine_family) (by decide +kernel) 0 0

theorem orderWPair0Last (u : Nat) : LocalOrder (wp 0 u 0 true) false (some true) :=
  localOrder_sound (fun u v => (wp 0 u 0 true)) false (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderWPair1Last (u : Nat) : LocalOrder (wp 1 u 0 true) false (some true) :=
  localOrder_sound (fun u v => (wp 1 u 0 true)) false (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderWPair0More (u v : Nat) : LocalOrder (wp 0 u (v+1) false) false (some true) :=
  localOrder_sound (fun u v => (wp 0 u (v+1) false)) false (some true)
    (by affine_family) (by decide +kernel) u v

theorem orderWPair1More (u v : Nat) : LocalOrder (wp 1 u (v+1) false) false (some true) :=
  localOrder_sound (fun u v => (wp 1 u (v+1) false)) false (some true)
    (by affine_family) (by decide +kernel) u v

theorem orderWDel0 (u : Nat) : LocalOrder (wd 0 (u+2)) false (some true) :=
  localOrder_sound (fun u v => (wd 0 (u+2))) false (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderWMid0 (u : Nat) : LocalOrder (wm 0 (u+4)) false (some true) :=
  localOrder_sound (fun u v => (wm 0 (u+4))) false (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderWDel1 (u : Nat) : LocalOrder (wd 1 (u+2)) false (some true) :=
  localOrder_sound (fun u v => (wd 1 (u+2))) false (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderWMid1 (u : Nat) : LocalOrder (wm 1 (u+4)) false (some true) :=
  localOrder_sound (fun u v => (wm 1 (u+4))) false (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderEMid0 (u : Nat) : LocalOrder (em 0 (u+4)) true (some true) :=
  localOrder_sound (fun u v => (em 0 (u+4))) true (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderEMid1 (u : Nat) : LocalOrder (em 1 (u+4)) true (some true) :=
  localOrder_sound (fun u v => (em 1 (u+4))) true (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderEMid2 (u : Nat) : LocalOrder (em 2 (u+4)) true (some true) :=
  localOrder_sound (fun u v => (em 2 (u+4))) true (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderEMid3 (u : Nat) : LocalOrder (em 3 (u+4)) true (some true) :=
  localOrder_sound (fun u v => (em 3 (u+4))) true (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderEMid4 (u : Nat) : LocalOrder (em 4 (u+4)) true (some true) :=
  localOrder_sound (fun u v => (em 4 (u+4))) true (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderEPair0InnerLast (u : Nat) : LocalOrder (ep 0 u 0 false true) true (some false) :=
  localOrder_sound (fun u v => (ep 0 u 0 false true)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem orderEPair1InnerLast (u : Nat) : LocalOrder (ep 1 u 0 false true) true (some false) :=
  localOrder_sound (fun u v => (ep 1 u 0 false true)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem orderEPair0InnerMore (u v : Nat) : LocalOrder (ep 0 u (v+1) false false) true (some false) :=
  localOrder_sound (fun u v => (ep 0 u (v+1) false false)) true (some false)
    (by affine_family) (by decide +kernel) u v

theorem orderEPair1InnerMore (u v : Nat) : LocalOrder (ep 1 u (v+1) false false) true (some false) :=
  localOrder_sound (fun u v => (ep 1 u (v+1) false false)) true (some false)
    (by affine_family) (by decide +kernel) u v

theorem orderEDel0InnerMore (u : Nat) : LocalOrder (ed 0 (u+2) false false) true (some false) :=
  localOrder_sound (fun u v => (ed 0 (u+2) false false)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem orderEDel1InnerMore (u : Nat) : LocalOrder (ed 1 (u+2) false false) true (some false) :=
  localOrder_sound (fun u v => (ed 1 (u+2) false false)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem orderEDel2InnerMore (u : Nat) : LocalOrder (ed 2 (u+2) false false) true (some false) :=
  localOrder_sound (fun u v => (ed 2 (u+2) false false)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem orderEDel3InnerMore (u : Nat) : LocalOrder (ed 3 (u+2) false false) true (some false) :=
  localOrder_sound (fun u v => (ed 3 (u+2) false false)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem orderEDel0InnerBottom : LocalOrder (ed 0 1 false true) true (some false) :=
  localOrder_sound (fun u v => (ed 0 1 false true)) true (some false)
    (by affine_family) (by decide +kernel) 0 0

theorem orderEDel1InnerBottom : LocalOrder (ed 1 1 false true) true (some false) :=
  localOrder_sound (fun u v => (ed 1 1 false true)) true (some false)
    (by affine_family) (by decide +kernel) 0 0

theorem orderEDel2InnerBottom : LocalOrder (ed 2 1 false true) true (some false) :=
  localOrder_sound (fun u v => (ed 2 1 false true)) true (some false)
    (by affine_family) (by decide +kernel) 0 0

theorem orderEDel3InnerBottom : LocalOrder (ed 3 1 false true) true (some false) :=
  localOrder_sound (fun u v => (ed 3 1 false true)) true (some false)
    (by affine_family) (by decide +kernel) 0 0

theorem orderEDel4InnerBottom : LocalOrder (ed 4 1 false true) true (some false) :=
  localOrder_sound (fun u v => (ed 4 1 false true)) true (some false)
    (by affine_family) (by decide +kernel) 0 0

theorem orderEDel5InnerBottom : LocalOrder (ed 5 1 false true) true (some false) :=
  localOrder_sound (fun u v => (ed 5 1 false true)) true (some false)
    (by affine_family) (by decide +kernel) 0 0

theorem orderEPair0TopLast (u : Nat) : LocalOrder (ep 0 u 0 true true) true (some true) :=
  localOrder_sound (fun u v => (ep 0 u 0 true true)) true (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderEPair1TopLast (u : Nat) : LocalOrder (ep 1 u 0 true true) true (some true) :=
  localOrder_sound (fun u v => (ep 1 u 0 true true)) true (some true)
    (by affine_family) (by decide +kernel) u 0

theorem orderEPair0TopMore (u v : Nat) : LocalOrder (ep 0 u (v+1) true false) true (some true) :=
  localOrder_sound (fun u v => (ep 0 u (v+1) true false)) true (some true)
    (by affine_family) (by decide +kernel) u v

theorem orderEPair1TopMore (u v : Nat) : LocalOrder (ep 1 u (v+1) true false) true (some true) :=
  localOrder_sound (fun u v => (ep 1 u (v+1) true false)) true (some true)
    (by affine_family) (by decide +kernel) u v

theorem orderEDel0TopMore (u : Nat) : LocalOrder (ed 0 (u+2) true false) true none :=
  localOrder_sound (fun u v => (ed 0 (u+2) true false)) true none
    (by affine_family) (by decide +kernel) u 0

theorem orderEDel1TopMore (u : Nat) : LocalOrder (ed 1 (u+2) true false) true (some false) :=
  localOrder_sound (fun u v => (ed 1 (u+2) true false)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem orderEDel2TopMore (u : Nat) : LocalOrder (ed 2 (u+2) true false) true (some false) :=
  localOrder_sound (fun u v => (ed 2 (u+2) true false)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem orderEDel3TopMore (u : Nat) : LocalOrder (ed 3 (u+2) true false) true (some false) :=
  localOrder_sound (fun u v => (ed 3 (u+2) true false)) true (some false)
    (by affine_family) (by decide +kernel) u 0

theorem centralHead (u : Nat) :
    (records (em 0 (u+4))).head?.map Tx.input = some 1 := by
  rfl

end FiveRow
