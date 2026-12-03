import FiveRow.LocalCore

namespace FiveRow
private def WA : List Nat := [7, 7, 7, 2, 7, 0, 2, 4, 9, 4, 7, 5, 7, 9]
private def WB : List Nat := [6, 6, 6, 1, 6, 3, 1, 3, 3, 1, 1, 3, 8, 3]
private def X : List Nat := [5, 2, 9, 7, 7, 0, 2, 4, 9, 4]
private def Y : List Nat := [6, 6, 3, 8, 3, 6, 3, 3, 3, 6]
private def EU : List Nat := [4, 9, 4, 7, 5, 7, 9, 7, 7, 7, 2, 7, 0, 2]
private def EV : List Nat := [3, 3, 1, 1, 3, 8, 3, 6, 6, 6, 1, 6, 3, 1]
private def EA : List Nat := [4, 9, 4, 7, 5, 7, 9, 7, 7, 7, 2, 7, 4, 9, 4, 7, 9, 7, 7, 7, 2, 7, 0, 2]
private def EB : List Nat := [3, 3, 1, 1, 3, 8, 3, 6, 6, 6, 1, 6, 3, 1, 3, 3, 3, 8, 3, 6, 1, 6, 3, 1]
private def EP : List Nat := [4, 9, 4, 5, 2, 0, 2, 9, 7, 7]
private def EQ : List Nat := [3, 3, 6, 3, 8, 3, 6, 6, 6, 3]
private def ER : List Nat := [2, 7, 4, 9, 4, 7, 9, 7, 7, 7, 2, 7, 0, 2]
private def EH : List Nat := [1, 3, 3, 3, 8, 3, 6, 1, 6, 3, 1]

def wcap (c : Nat) : Col :=
  match c with
  | 0 => ⟨22, [([7, 7, 9], 1)]⟩
  | 1 => ⟨9, [([6, 6, 6, 1, 6, 3, 8, 3], 1)]⟩
  | 2 => ⟨7, [([7, 7, 7, 2, 7, 0, 2, 4, 9, 4, 7, 5, 7, 9, 7], 1)]⟩
  | 3 => ⟨17, [([6, 6, 6, 1, 6, 3, 1, 3, 3, 1, 1, 3, 8, 3, 6, 6, 6, 1], 1)]⟩
  | 4 => ⟨18, [([5, 2, 0, 2, 9, 7, 7, 4, 9, 4, 5, 2, 0, 2, 9], 1)]⟩
  | _ => ⟨8, [([6, 6, 3, 8, 3, 6, 3, 3, 3, 6, 6, 6, 3, 8, 3], 1)]⟩

def wp (c i r : Nat) (last : Bool) : Col :=
  match c, last with
  | 0, false => ⟨7, [(WA, i), ([7, 7, 7, 2, 7, 4, 9, 4, 7, 9], 1), (WA, r)]⟩
  | 0, true => ⟨7, [(WA, i), ([7, 7, 7, 2, 7, 4, 9, 4, 7, 9], 1), (WA, r), ([7], 1)]⟩
  | _, false => ⟨17, [(WB, i), ([6, 6, 6, 1, 6, 3, 1, 3, 3, 3, 8, 3, 6, 1, 6, 3, 1, 3, 3, 1, 1, 3, 8, 3], 1), (WB, r - 1)]⟩
  | _, true => ⟨17, [(WB, i), ([6, 6, 6, 1, 6, 3, 1, 3, 3, 3, 8, 3, 6, 1], 1)]⟩

def wd (c k : Nat) : Col :=
  match c with
  | 0 => ⟨22, [(X, k), ([5, 2, 9], 1)]⟩
  | _ => ⟨8, [(Y, k), ([6, 6, 3, 8, 3], 1)]⟩

def wm (c n : Nat) : Col :=
  match c with
  | 0 => ⟨11, [([6], 1), (Y, n), ([6, 6, 3, 8, 3], 1)]⟩
  | _ => ⟨13, [([7, 0, 2, 4, 9, 4, 7, 5, 7, 9], 1), (WA, n), ([7], 1)]⟩

def em (c n : Nat) : Col :=
  match c with
  | 0 => ⟨30, [([1, 3, 3, 1, 1, 3, 8, 3, 6, 6, 6, 1, 6, 3], n), ([1, 3, 3, 1, 1, 3, 8, 3, 6, 6, 6, 1], 1)]⟩
  | 1 => ⟨10, [(EP, n), ([4, 9, 4, 5, 2, 0, 2, 9], 1)]⟩
  | 2 => ⟨30, [(EQ, n), ([3, 3, 6, 3, 8, 3], 1)]⟩
  | 3 => ⟨11, [(ER, 1), (EU, n - 1), ([4, 9, 4, 7, 5, 7, 9], 1)]⟩
  | _ => ⟨30, [(EH, 1), (EV, n - 1), ([3, 3, 1, 1, 3, 8, 3], 1)]⟩

def ep (c i r : Nat) (first last : Bool) : Col :=
  match c, first, last with
  | 0, false, false => ⟨14, [(EU, i), (EA, 1), (EU, r)]⟩
  | 0, false, true => ⟨14, [(EU, i), (EA, 1), (EU, r)]⟩
  | 0, true, false => ⟨14, [(EU, i), (EA, 1), (EU, r), ([4, 9, 4, 7, 5, 7, 9], 1)]⟩
  | 0, true, true => ⟨14, [(EU, i), (EA, 1), (EU, r), ([4, 9, 4, 7, 5, 7], 1)]⟩
  | _, false, false => ⟨24, [(EV, i), (EB, 1), (EV, r)]⟩
  | _, false, true => ⟨24, [(EV, i), (EB, 1), (EV, r)]⟩
  | _, true, false => ⟨24, [(EV, i), (EB, 1), (EV, r), ([3, 3, 1, 1, 3, 8, 3], 1)]⟩
  | _, true, true => ⟨24, [(EV, i), (EB, 1), (EV, r), ([3, 3, 1, 1, 3], 1)]⟩

def ed (c k : Nat) (top bottom : Bool) : Col :=
  match c, top, bottom with
  | 0, false, false => ⟨10, [(EP, k), ([4, 9, 4, 5, 2], 1)]⟩
  | 0, false, true => ⟨10, [(EP, k), ([4, 9, 4, 5, 2], 1)]⟩
  | 0, true, false => ⟨10, [(EP, k), ([4, 9, 4, 5, 2], 1), ([4], 1)]⟩
  | 0, true, true => ⟨10, [(EP, k), ([4, 9, 4, 5, 2], 1), ([4], 1)]⟩
  | 1, false, false => ⟨30, [(EQ, k), ([3, 3, 6], 1)]⟩
  | 1, false, true => ⟨30, [(EQ, k), ([3, 3, 6], 1)]⟩
  | 1, true, false => ⟨30, [(EQ, k), ([3, 3, 6], 1)]⟩
  | 1, true, true => ⟨30, [(EQ, k), ([3, 3, 6], 1)]⟩
  | 2, false, false => ⟨11, [(ER, 1), (EU, k - 1)]⟩
  | 2, false, true => ⟨8, [([2, 4, 9, 4, 7, 5, 7, 9, 7, 7, 7, 2, 7, 0, 2], 1)]⟩
  | 2, true, false => ⟨11, [(ER, 1), (EU, k - 1)]⟩
  | 2, true, true => ⟨8, [([2, 4, 9, 4, 7, 5, 7, 9, 7, 7, 7, 2, 7, 0, 2], 1)]⟩
  | 3, false, false => ⟨30, [(EH, 1), (EV, k - 1)]⟩
  | 3, false, true => ⟨24, [(EV, 1)]⟩
  | 3, true, false => ⟨30, [(EH, 1), (EV, k - 1)]⟩
  | 3, true, true => ⟨24, [(EV, 1)]⟩
  | 4, false, true => ⟨13, [([4, 9, 4, 7, 2, 7, 0, 2], 1)]⟩
  | 4, true, true => ⟨13, [([4, 9, 4, 7, 2, 7, 0, 2], 1)]⟩
  | _, false, true => ⟨26, [([3, 3, 1], 1)]⟩
  | _, true, true => ⟨26, [([3, 3, 1], 1)]⟩
  | _, _, false => ⟨30, [(EH, 1), (EV, k - 1)]⟩

end FiveRow
