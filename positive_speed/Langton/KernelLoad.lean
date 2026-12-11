import Lean
namespace Langton.BoardUpper.Sharp
open Lean Elab Term
private partial def makeIndex (a : Array Nat) (lo hi width size : Nat) : Expr :=
  let n := Lean.mkConst ``Nat
  if hi-lo ≤ 1 then
    mkLambda `i .default n (mkRawNatLit a[lo]!)
  else
    let m := (lo+hi)/2
    let test := mkApp2 (Lean.mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit (m*size-1))
    let ret := mkLambda `b .default (Lean.mkConst ``Bool) (mkForall `i .default n n)
    mkLambda `i .default n (mkApp5 (Lean.mkConst ``Bool.rec [levelOne]) ret
      (makeIndex a m hi width size) (makeIndex a lo m width size) test (mkBVar 0))

/-- Elaborate packed rows to a closed tree of natural-number literals.
This elaborator provides data only. All certificates are checked on the resulting terms. -/
elab "packedRows " path:str width:num size:num : term => do
  let p := System.FilePath.mk (← getFileName)
  let buf ← IO.FS.readBinFile (p.parent.getD "." / path.getString)
  let sz := size.getNat
  let width := width.getNat
  let mut blocks := #[]
  let mut offset := 0
  let mut z := 0
  let mut r := 0
  for c in buf do
    if c == 10 then
      z := z ||| (r <<< (offset*width))
      offset := offset+1
      r := 0
      if offset == sz then
        blocks := blocks.push z
        z := 0
        offset := 0
    else
      r := (r <<< 6) + (c.toNat-48)
  if offset > 0 then blocks := blocks.push z
  let index := makeIndex blocks 0 blocks.size width sz
  let off := mkApp2 (Lean.mkConst ``Nat.mul) (mkRawNatLit width)
    (mkApp2 (Lean.mkConst ``Nat.land) (mkBVar 0) (mkRawNatLit (sz-1)))
  let selected := mkApp2 (Lean.mkConst ``Nat.shiftRight) (mkApp index (mkBVar 0)) off
  return mkLambda `i .default (Lean.mkConst ``Nat)
    (mkApp2 (Lean.mkConst ``Nat.land) selected (mkRawNatLit ((1 <<< width)-1)))
end Langton.BoardUpper.Sharp
