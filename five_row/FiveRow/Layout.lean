import FiveRow.Columns
import FiveRow.Boards

namespace FiveRow

/-- Physical column lists read west to east. In a group, i pairs precede the
current pair and r pairs follow it. Group indices count pairs. -/
def westPairs (i : ℕ) : ℕ → List Col
  | 0 => [wp 0 i 0 true, wp 1 i 0 true]
  | r+1 => wp 0 i (r+1) false :: wp 1 i (r+1) false :: westPairs (i+1) r

def eastPairs (top : Bool) (i : ℕ) : ℕ → List Col
  | 0 => [ep 0 i 0 top true, ep 1 i 0 top true]
  | r+1 => ep 0 i (r+1) top false :: ep 1 i (r+1) top false :: eastPairs top (i+1) r

def westCap := [wcap 0, wcap 1, wcap 2, wcap 3, wcap 4, wcap 5]

def westEarlier : ℕ → List Col
  | 0 => []
  | u+1 => westEarlier u ++ westPairs 0 (u+1) ++ [wd 0 (u+2), wd 1 (u+2)]

def westHalf (t : ℕ) := westCap ++ westEarlier (t+2) ++ westPairs 0 (t+3) ++
  [wd 0 (t+4), wm 0 (t+4), wm 1 (t+4)]

def eastCenter (n : ℕ) := [em 0 n, em 1 n, em 2 n, em 3 n, em 4 n]

def eastDel (k : ℕ) (top : Bool) :=
  [ed 0 k top false, ed 1 k top false, ed 2 k top false, ed 3 k top false]

def eastBottom := eastPairs false 0 0 ++ (List.range 6).map (fun j => ed j 1 false true)

def eastInner : ℕ → List Col
  | 0 => eastBottom
  | u+1 => eastPairs false 0 (u+1) ++ eastDel (u+2) false ++ eastInner u

def eastHalf (t : ℕ) := eastCenter (t+4) ++ eastPairs true 0 (t+2) ++
  eastDel (t+3) true ++ eastInner (t+1)

/-- This parameterization has n = t+4. The exceptional boards use direct simulation. -/
def layout (t : ℕ) := westHalf t ++ eastHalf t

private def runCount : List (List ℕ × ℕ) → ℕ
  | [] => 0
  | (w,k)::rest => w.length * k + runCount rest

def weight (c : Col) := runCount c.2
def visits : List Col → ℕ
  | [] => 0
  | c::cs => weight c + visits cs

theorem length_wordPow {α} (w : List α) (n : ℕ) : (wordPow w n).length = w.length * n := by
  induction n with
  | zero => simp [wordPow]
  | succ n ih => simp [wordPow, ih, Nat.mul_succ, Nat.add_comm]

private theorem runCount_eq (xs : List (List ℕ × ℕ)) :
    (xs.flatMap (fun p => wordPow p.1 p.2)).length = runCount xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rcases a with ⟨w,k⟩; simp [runCount, ih, length_wordPow]

theorem weight_eq_word_length (c : Col) : weight c = (word c).length := (runCount_eq c.2).symm

@[simp] theorem visits_append (xs ys : List Col) : visits (xs ++ ys) = visits xs + visits ys := by
  induction xs with
  | nil => simp [visits]
  | cons x xs ih => simp [visits, ih, Nat.add_assoc]

private theorem westPair_last (i : ℕ) :
    weight (wp 0 i 0 true) + weight (wp 1 i 0 true) = 28*i+25 := by
  change (14*i+10*1+(14*0+(1*1+0))) + (14*i+(14*1+0)) = _
  ring

private theorem westPair_count (i r : ℕ) :
    weight (wp 0 i (r+1) false) + weight (wp 1 i (r+1) false) = 28*(i+r+1)+20 := by
  change (14*i+(10*1+(14*(r+1)+0))) + (14*i+(24*1+(14*r+0))) = _
  ring

private theorem visits_westPairs (i r : ℕ) :
    visits (westPairs i r) = (r+1)*(28*(i+r)+20)+5 := by
  induction r generalizing i with
  | zero => simpa [westPairs, visits] using westPair_last i
  | succ r ih =>
    simp only [westPairs, visits, ← Nat.add_assoc, westPair_count, ih]
    ring

private theorem visits_eastPairs (top : Bool) (i r : ℕ) :
    visits (eastPairs top i r) = (r+1)*(28*(i+r)+48) + (if top then 14*r+11 else 0) := by
  induction r generalizing i with
  | zero =>
    cases top
    · change (14*i+24)+(14*i+24+0) = _; simp; ring
    · change (14*i+30)+(14*i+29+0) = _; simp; ring
  | succ r ih =>
    simp only [eastPairs, visits, ih]
    cases top <;>
      change (14*i+(24+(14*(r+1)+_)))+((14*i+(24+(14*(r+1)+_)))+_) = _ <;>
      norm_num [runCount] <;> ring

private theorem visits_westDel (k : ℕ) : visits [wd 0 k, wd 1 k] = 20*k+8 := by
  change (10*k+3)+((10*k+5)+0) = _
  ring

private theorem visits_westEarlier (u : ℕ) :
    3*visits (westEarlier u) = 28*u^3+144*u^2+275*u := by
  induction u with
  | zero => decide
  | succ u ih =>
    simp only [westEarlier, visits_append, visits_westPairs, visits_westDel]
    nlinarith only [ih]

private theorem visits_eastDel (u : ℕ) (top : Bool) :
    visits (eastDel (u+1) top) = 48*(u+1) + (if top then 6 else 5) := by
  cases top
  · change (10*(u+1)+5)+((10*(u+1)+3)+((14+14*u)+((11+14*u)+0))) = _
    simp; ring
  · change (10*(u+1)+6)+((10*(u+1)+3)+((14+14*u)+((11+14*u)+0))) = _
    simp; ring

private theorem visits_eastInner (u : ℕ) :
    3*visits (eastInner u) = 28*u^3+228*u^2+503*u+348 := by
  induction u with
  | zero => decide
  | succ u ih =>
    simp only [eastInner, visits_append, visits_eastPairs, visits_eastDel (u+1)]
    simp
    nlinarith only [ih]

private theorem west_last (t : ℕ) :
    visits [wd 0 (t+4), wm 0 (t+4), wm 1 (t+4)] = 34*(t+4)+20 := by
  change (10*(t+4)+3)+((1+(10*(t+4)+5))+((10+(14*(t+4)+1))+0)) = _
  ring

private theorem east_center (t : ℕ) : visits (eastCenter (t+4)) = 62*(t+4)+37 := by
  change (14*(t+4)+12)+((10*(t+4)+8)+((10*(t+4)+6)+
    ((14+(14*(t+3)+7))+((11+(14*(t+3)+7))+0)))) = _
  ring

/-- Exact count from the printed column words for every large board. -/
theorem layout_time (t : ℕ) : 2*visits (layout t) = time (t+4)+1 := by
  have cap : visits westCap = 74 := by decide
  simp only [layout, westHalf, eastHalf, visits_append, cap, visits_westPairs,
    visits_eastPairs, west_last, east_center, visits_eastDel (t+2), if_true, Bool.true_eq]
  nlinarith only [visits_westEarlier (t+2), visits_eastInner (t+1), three_time (t+4)]

@[simp] theorem westPairs_width (i r : ℕ) : (westPairs i r).length = 2*(r+1) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [westPairs, ih]; omega

@[simp] theorem eastPairs_width (top : Bool) (i r : ℕ) : (eastPairs top i r).length = 2*(r+1) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [eastPairs, ih]; omega

private theorem westEarlier_width (u : ℕ) : (westEarlier u).length = u^2+5*u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [westEarlier, ih]; ring

private theorem eastInner_width (u : ℕ) : (eastInner u).length = u^2+7*u+8 := by
  induction u with
  | zero => rfl
  | succ u ih => simp [eastInner, ih, eastDel]; ring

@[simp] theorem westHalf_width (t : ℕ) : (westHalf t).length = halfWidth (t+4) := by
  simp [westHalf, westEarlier_width, halfWidth, westCap]; ring

@[simp] theorem eastHalf_width (t : ℕ) : (eastHalf t).length = halfWidth (t+4) := by
  simp [eastHalf, eastInner_width, halfWidth, eastCenter, eastDel]; ring

theorem layout_width (t : ℕ) : (layout t).length = width (t+4) := by
  simp [layout, width, two_mul]

end FiveRow
