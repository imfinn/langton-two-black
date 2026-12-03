import FiveRow.Layout

namespace FiveRow

abbrev Link (a b : Col) := rightEdge (records a) = leftEdge (records b)
abbrev finalPair (r : ℕ) := decide (r = 0)

/-- The finite types of interfaces of the physical board, indexed by their free
parameters. At the center, digit 1 encodes the initial eastward arrival. -/
structure InterfaceRules : Prop where
  cap : ∀ j < 5, Link (wcap j) (wcap (j+1))
  capPair : Link (wcap 5) (wp 0 0 1 false)
  wpPair : ∀ i r, Link (wp 0 i r (finalPair r)) (wp 1 i r (finalPair r))
  wpNext : ∀ i r, Link (wp 1 i (r+1) false) (wp 0 (i+1) r (finalPair r))
  wpDel : ∀ k, Link (wp 1 (k+1) 0 true) (wd 0 (k+2))
  wdDel : ∀ k, Link (wd 0 (k+2)) (wd 1 (k+2))
  wdNext : ∀ k, Link (wd 1 (k+2)) (wp 0 0 (k+2) false)
  wMid : ∀ t, Link (wd 0 (t+4)) (wm 0 (t+4))
  wCenter : ∀ t, Link (wm 0 (t+4)) (wm 1 (t+4))
  initial : ∀ t, 1 :: rightEdge (records (wm 1 (t+4))) = leftEdge (records (em 0 (t+4)))
  center : ∀ t j, j < 4 → Link (em j (t+4)) (em (j+1) (t+4))
  eStart : ∀ t, Link (em 4 (t+4)) (ep 0 0 (t+2) true false)
  epPair : ∀ b i r, Link (ep 0 i r b (finalPair r)) (ep 1 i r b (finalPair r))
  epNext : ∀ b i r, Link (ep 1 i (r+1) b false) (ep 0 (i+1) r b (finalPair r))
  epDel : ∀ b k, Link (ep 1 (k+1) 0 b true) (ed 0 (k+2) b false)
  epBottom : Link (ep 1 0 0 false true) (ed 0 1 false true)
  edDel : ∀ b k j, j < 3 → Link (ed j (k+2) b false) (ed (j+1) (k+2) b false)
  bottomDel : ∀ j < 5, Link (ed j 1 false true) (ed (j+1) 1 false true)
  edNext : ∀ b k, Link (ed 3 (k+3) b false) (ep 0 0 (k+1) false false)
  edBottom : Link (ed 3 2 false false) (ep 0 0 0 false true)
  leftWall : leftEdge (records (wcap 0)) = []
  rightWall : rightEdge (records (ed 5 1 false true)) = []

/-- Exposed endpoints make it possible to concatenate a parameterized number
of columns without evaluating an unbounded word. -/
structure Segment (l : List Col) (first last : Col) : Prop where
  chain : l.Chain' Link
  head : l.head? = some first
  tail : l.getLast? = some last

namespace Segment

theorem one (a : Col) : Segment [a] a a := ⟨by simp, rfl, rfl⟩

theorem cat {l r : List Col} {a b c d : Col} (hl : Segment l a b) (hr : Segment r c d)
    (boundary : Link b c) : Segment (l ++ r) a d := by
  refine ⟨hl.chain.append hr.chain ?_, ?_, ?_⟩
  · simpa [hl.tail, hr.head] using boundary
  · simp [List.head?_append, hl.head]
  · simp [List.getLast?_append, hr.tail]

theorem prepend {l : List Col} {a b c : Col} (bound : Link a b) (h : Segment l b c) :
    Segment (a::l) a c := cat (one a) h bound

end Segment

namespace InterfaceRules
variable (h : InterfaceRules)
include h
private theorem wPairs (i r : ℕ) :
    Segment (westPairs i r) (wp 0 i r (finalPair r)) (wp 1 (i+r) 0 true) := by
  induction r generalizing i with
  | zero => exact Segment.prepend (h.wpPair i 0) (Segment.one _)
  | succ r ih =>
    have p := Segment.prepend (h.wpPair i (r+1)) (Segment.prepend (h.wpNext i r) (ih (i+1)))
    rw [show i+1+r = i+(r+1) by omega] at p
    exact p

private theorem ePairs (b : Bool) (i r : ℕ) :
    Segment (eastPairs b i r) (ep 0 i r b (finalPair r)) (ep 1 (i+r) 0 b true) := by
  induction r generalizing i with
  | zero => exact Segment.prepend (h.epPair b i 0) (Segment.one _)
  | succ r ih =>
    have p := Segment.prepend (h.epPair b i (r+1))
      (Segment.prepend (h.epNext b i r) (ih (i+1)))
    rw [show i+1+r = i+(r+1) by omega] at p
    exact p

private theorem wGroup (k : ℕ) : Segment
    (westPairs 0 (k+1) ++ [wd 0 (k+2), wd 1 (k+2)]) (wp 0 0 (k+1) false) (wd 1 (k+2)) :=
  (h.wPairs 0 (k+1)).cat (Segment.prepend (h.wdDel k) (.one _))
    (by simpa using h.wpDel k)

private theorem wEarlier (u : ℕ) : Segment (westEarlier (u+1)) (wp 0 0 1 false) (wd 1 (u+2)) := by
  induction u with
  | zero => exact h.wGroup 0
  | succ u ih =>
    simpa only [westEarlier, List.append_assoc] using ih.cat (h.wGroup (u+1)) (h.wdNext u)

theorem westSegment (t : ℕ) : Segment (westHalf t) (wcap 0) (wm 1 (t+4)) := by
  have cap : Segment westCap (wcap 0) (wcap 5) :=
    .prepend (h.cap 0 (by decide)) (.prepend (h.cap 1 (by decide)) (.prepend (h.cap 2 (by decide))
    (.prepend (h.cap 3 (by decide)) (.prepend (h.cap 4 (by decide)) (.one _)))))
  have mid := Segment.prepend (h.wMid t) (Segment.prepend (h.wCenter t) (.one _))
  exact ((cap.cat (h.wEarlier (t+1)) h.capPair).cat (h.wPairs 0 (t+3)) (h.wdNext (t+1))).cat
    mid (by simpa using h.wpDel (t+2))

private theorem delSegment (b : Bool) (k : ℕ) :
    Segment (eastDel (k+2) b) (ed 0 (k+2) b false) (ed 3 (k+2) b false) :=
  .prepend (h.edDel b k 0 (by decide)) (.prepend (h.edDel b k 1 (by decide))
    (.prepend (h.edDel b k 2 (by decide)) (.one _)))

private theorem bottom : Segment eastBottom (ep 0 0 0 false true) (ed 5 1 false true) := by
  apply (h.ePairs false 0 0).cat _ h.epBottom
  exact .prepend (h.bottomDel 0 (by decide)) (.prepend (h.bottomDel 1 (by decide))
    (.prepend (h.bottomDel 2 (by decide)) (.prepend (h.bottomDel 3 (by decide))
    (.prepend (h.bottomDel 4 (by decide)) (.one _)))))

private theorem eInner (u : ℕ) : Segment (eastInner u) (ep 0 0 u false (finalPair u))
    (ed 5 1 false true) := by
  induction u with
  | zero => exact h.bottom
  | succ u ih =>
    apply ((h.ePairs false 0 (u+1)).cat (h.delSegment false u)
      (by simpa using h.epDel false u)).cat ih
    cases u with
    | zero => exact h.edBottom
    | succ k => exact h.edNext false k

theorem eastSegment (t : ℕ) : Segment (eastHalf t) (em 0 (t+4)) (ed 5 1 false true) := by
  have center : Segment (eastCenter (t+4)) (em 0 (t+4)) (em 4 (t+4)) :=
    .prepend (h.center t 0 (by decide)) (.prepend (h.center t 1 (by decide))
    (.prepend (h.center t 2 (by decide)) (.prepend (h.center t 3 (by decide)) (.one _))))
  exact ((center.cat (h.ePairs true 0 (t+2)) (h.eStart t)).cat (h.delSegment true (t+1))
    (by simpa using h.epDel true (t+1))).cat (h.eInner (t+1)) (h.edNext true t)

end InterfaceRules
end FiveRow
