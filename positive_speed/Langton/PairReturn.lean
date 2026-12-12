import Langton.PairGate

namespace Langton.PairGate
open BoardUpper

def inside (w : ℤ) (s : State) : Prop := s.pos.1 = w ∨ s.pos.1 = w+1
instance (w : ℤ) (s : State) : Decidable (inside w s) := by unfold inside; infer_instance

def orient (a : Bool) (k : ℤ) : ℤ := if a then k else -k
def vertical (a : Bool) : Dir := if a then .north else .south

/-- The row number is signed distance from the entry height. Each bit
says whether forward vertical travel allows the internal horizontal turn. -/
def bits (w y : ℤ) (a : Bool) (s : State) : Bits :=
  fun j i => s.board (w+i,y+orient a j) == (a == decide (i = 1))

def v (w y : ℤ) (a : Bool) (s : State) : Prop :=
  ∃ (k : ℤ) (d : Bool), Seen (bits w y a s) k d ∧
    s.pos = (w+k%2, y+orient a k) ∧ s.dir = vertical (a == d)

theorem v.axis {w y a s} (h : v w y a s) : horizontal s.dir = false := by
  obtain ⟨_,_,_,_,dir⟩ := h
  rw [dir]; unfold vertical; split <;> rfl

theorem start {w : ℤ} {s : State} (x : s.pos.1 = w+1) (inward : s.dir = .west) :
    v w s.pos.2 (!(s.board s.pos)) (step s) := by
  refine ⟨1,true,Seen.first (by decide) ?_ (by intro j h h'; omega),?_,?_⟩
  · have eq : (w+1,s.pos.2) = s.pos := by rw [← x]
    simp [bits,orient,eq,step]
  · change s.pos + vec (turn (s.board s.pos) s.dir) = _
    rw [inward]
    apply Prod.ext <;> cases s.board s.pos <;> simp [turn,left,right,vec,orient,x]
  · change turn (s.board s.pos) s.dir = _
    rw [inward]; cases s.board s.pos <;> rfl

private theorem cross_axis {w y k : ℤ} {a d : Bool} {s : State}
    (p : s.pos = (w+k%2,y+orient a k)) (dir : s.dir = vertical (a == d))
    (h : inside w (step s)) :
    bits w y a s k (k%2) = d ∧
    (step s).pos = (w+(1-k%2),y+orient a k) ∧
    (step s).dir = (if k%2 = 0 then Dir.east else Dir.west) := by
  have e : (step s).pos = s.pos + vec (turn (s.board s.pos) s.dir) := rfl
  have f : (step s).dir = turn (s.board s.pos) s.dir := rfl
  unfold inside at h
  unfold bits
  rw [← p,e,f,dir]
  rw [e,dir] at h
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with r|r <;>
    cases a <;> cases d <;> cases c : s.board s.pos <;>
    simp [p, r,vertical,vec,turn,left,right] at c <;>
    simp [p,r,vertical,vec,turn,left,right,c] at h ⊢ <;> omega

private theorem changed {w y k : ℤ} {a : Bool} {s : State}
    (p : s.pos = (w+k%2,y+orient a k))
    (p' : (step s).pos = (w+(1-k%2),y+orient a k)) :
    (∀ j, j ≠ k → bits w y a (step (step s)) j = bits w y a s j) ∧
    (∀ i, i = 0 ∨ i = 1 → bits w y a (step (step s)) k i = !(bits w y a s k i)) := by
  have updates (t : State) (z : Point) : (step t).board z =
      if z = t.pos then !(t.board z) else t.board z := rfl
  constructor
  · intro j ne
    funext i
    have dif : orient a j ≠ orient a k := by cases a <;> simp [orient,ne]
    simp only [bits,updates,p',p,Prod.mk.injEq,add_right_inj,dif,and_false,if_false]
  · intro i hi
    have one : i = k%2 ∨ i = 1-k%2 := by omega
    simp only [bits,updates,p',p,Prod.mk.injEq,add_right_inj,and_true]
    have neg (b c : Bool) : ((!b) == c) = !(b == c) := by cases b <;> cases c <;> rfl
    split_ifs <;> first | omega | exact neg _ _

private theorem leave_axis {w y k : ℤ} {a : Bool} {s : State}
    (p : s.pos = (w+k%2,y+orient a k))
    (p' : (step s).pos = (w+(1-k%2),y+orient a k))
    (h : (step s).dir = (if k%2 = 0 then Dir.east else Dir.west)) :
    let e := bits w y a s k (1-k%2)
    let j := k + if e then 1 else -1
    (step (step s)).pos = (w+j%2,y+orient a j) ∧
      (step (step s)).dir = vertical (a == e) := by
  have nei : (step s).pos ≠ s.pos := by rw [p,p']; simp; omega
  have c : (step s).board (step s).pos = s.board (step s).pos := by
    change (if (step s).pos = s.pos then _ else _) = _
    rw [if_neg nei]
  have e : (step (step s)).pos = (step s).pos + vec (turn ((step s).board (step s).pos) (step s).dir) := rfl
  have f : (step (step s)).dir = turn ((step s).board (step s).pos) (step s).dir := rfl
  dsimp only [bits]
  rw [← p',e,f,c,h]
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with r|r <;>
    cases a <;> cases c' : s.board (step s).pos <;>
    simp [p',r,vertical,vec,orient,turn,left,right] <;> omega

theorem v.cross {w y a s} (hv : v w y a s) (h : inside w (step s)) :
    v w y a (step (step s)) := by
  obtain ⟨k,d,g,p,dir⟩ := hv
  obtain ⟨b,p',h'⟩ := cross_axis p dir h
  obtain ⟨same,flip⟩ := changed p p'
  exact ⟨_,_,g.cross b rfl same flip,leave_axis p p' h'⟩

/-- Exit on the entry side forces the original vertical heading and
strict displacement in that heading. -/
theorem v.exit {w y a s} (hv : v w y a s) (h : (step s).pos.1 = w+2) :
    s.dir = vertical a ∧ 0 < orient a (s.pos.2-y) := by
  obtain ⟨k,d,g,p,dir⟩ := hv
  have outbound : k%2 = 1 ∧ bits w y a s k 1 ≠ d := by
    change (s.pos + vec (turn (s.board s.pos) s.dir)).1 = w+2 at h
    rw [dir] at h
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with r|r
    · cases a <;> cases d <;> cases c : s.board s.pos <;>
        simp [p,r,vertical,turn,left,right,vec] at c <;>
        simp [p,r,c,vertical,turn,left,right,vec] at h
    · refine ⟨r,?_⟩
      have p' : s.pos = (w+1,y+orient a k) := by rw [p,r]
      unfold bits; rw [← p']
      cases a <;> cases d <;> cases c : s.board s.pos <;>
        simp [p',vertical,turn,left,right,vec] at c <;>
        simp [p',c,vertical,turn,left,right,vec] at h ⊢
  obtain ⟨hk,rfl⟩ := g.exit outbound.1 outbound.2
  cases a <;> simp [dir,p,orient,hk]

end Langton.PairGate
