import Langton.TwinRoute

/-!
# Alternating reflected strips

Reflecting the horizontal coordinate about x = c/2 and complementing all
colors preserves the dynamics. The intermediate plane can have infinite
ink. The final square theorem uses only the restricted finite coloring.
-/
namespace Langton.Packed
open Stack

def flip (c : ℤ) (p : Point) : Point := (c-p.1,p.2)
def reverseX : Dir → Dir
  | .east => .west
  | .west => .east
  | .north => .north
  | .south => .south

def reflected (c : ℤ) (s : State) : State :=
  ⟨fun z => !(s.board (flip c z)), flip c s.pos, reverseX s.dir⟩

@[simp] theorem flip_flip (c : ℤ) (p : Point) : flip c (flip c p) = p := by simp [flip]
@[simp] theorem twice (d : Dir) : reverseX (reverseX d) = d := by cases d <;> rfl

private theorem turn_flip (b : Bool) (d : Dir) :
    turn (!b) (reverseX d) = reverseX (turn b d) := by
  cases b <;> cases d <;> rfl

private theorem move_flip (c : ℤ) (p : Point) (d : Dir) :
    flip c p + vec (reverseX d) = flip c (p + vec d) := by
  cases d <;> simp [flip,vec,reverseX,Prod.ext_iff] <;> omega

theorem reflected_run (c : ℤ) (s : State) (i : ℕ) :
    run (reflected c s) i = reflected c (run s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,ih,run]
    generalize run s i = x
    simp only [step, reflected,flip_flip,turn_flip,move_flip,State.mk.injEq,and_true]
    funext z
    have eq : z = flip c x.pos ↔ flip c z = x.pos := by
      constructor
      · intro h; simp [h]
      · intro h; rw [← h,flip_flip]
    simp only [eq]
    split <;> rfl

/-- Reflection of a route without a pair-count requirement. -/
theorem mirror {A : Point → Prop} {p q : Point} {d e : Dir} {t : ℕ}
    (route : Twin.Route A p d q e t 0) (c : ℤ) :
    Twin.Route (fun z => A (flip c z)) (flip c p) (reverseX d) (flip c q) (reverseX e) t 0 := by
  obtain ⟨ink,h⟩ := route
  refine ⟨fun z => !(ink (flip c z)), fun s hp hd hb => ?_⟩
  obtain ⟨stay,ending,dir,_⟩ := h (reflected c s) (by simp [reflected,hp])
    (by simp [reflected,hd]) (by
      intro z hz
      have := hb (flip c z) (by simpa using hz)
      simp [reflected,this])
  refine ⟨?_,?_,?_,Nat.zero_le _⟩
  · intro i hi
    have := stay i hi
    rw [reflected_run] at this
    exact this
  · rw [reflected_run] at ending
    simpa [reflected] using congrArg (flip c) ending
  · rw [reflected_run] at dir
    simpa [reflected] using congrArg reverseX dir

/-- One top strip and its connector, in coordinates local to the top strip. -/
def area (n : ℕ) (z : Point) :=
  -3 ≤ z.1 ∧ z.1 < 4*(n:ℤ)+8 ∧ -3 ≤ z.2 ∧ z.2 < 7 ∧
  (z.2 < -1 → z.1 < -1) ∧ (5 ≤ z.2 → 0 ≤ z.1)

def segment (n : ℕ) :=
  Twin.Route (area n) (4*(n:ℤ)+7,5) .west (-1,-3) .east
    ((40*n^2+160*n+83)+(4*n+17)) 0

def region (n k : ℕ) (z : Point) :=
  -3 ≤ z.1 ∧ z.1 < 4*(n:ℤ)+10 ∧ 0 ≤ z.2 ∧ z.2 < 8*(k:ℤ)+7 ∧
  (8*(k:ℤ)+5 ≤ z.2 → 0 ≤ z.1 ∧ z.1 < 4*(n:ℤ)+8)

def duration (n m : ℕ) := m*(40*n^2+160*n+83)+(m-1)*(4*n+17)

theorem tower {n : ℕ} (top : segment n)
    (bottom : Twin.Route (Rect 0 0 (4*(n:ℤ)+8) 7) (4*(n:ℤ)+7,5) .west
      (2*(n:ℤ)+4,-1) .south (40*n^2+160*n+83) 0) (k : ℕ) :
    ∃ x : ℤ, Twin.Route (region n k) (4*(n:ℤ)+7,8*(k:ℤ)+5) .west
      (x,-1) .south (duration n (k+1)) 0 := by
  induction k with
  | zero =>
    refine ⟨2*(n:ℤ)+4,?_⟩
    simp [duration]
    apply bottom.grow
    intro z hz
    simp only [region,Rect] at *
    omega
  | succ k ih =>
    obtain ⟨x,lower⟩ := ih
    have low := mirror lower (4*(n:ℤ)+6)
    have high := (show Twin.Route _ _ _ _ _ _ _ from top).move (0,8*((k:ℤ)+1))
    have ea : (-3:ℤ)+8*(k+1)=8*(k:ℤ)+5 := by omega
    have eb : (5:ℤ)+8*(k+1)=8*((k+1:ℕ):ℤ)+5 := by omega
    have ec : 4*(n:ℤ)+6-(4*(n:ℤ)+7) = -1 := by omega
    simp only [Prod.mk_add_mk,add_zero,ea,eb] at high
    simp only [flip,reverseX,ec] at low
    have all := high.join low (by
      intro z a b
      simp only [area,region,Prod.fst_sub,Prod.snd_sub] at a b
      omega)
    have dur : (40*n^2+160*n+83)+(4*n+17)+duration n (k+1) = duration n (k+1+1) := by
      simp [duration]
      ring
    rw [dur,add_zero] at all
    refine ⟨_,all.grow ?_⟩
    intro z hz
    simp only [area,region,Prod.fst_sub,Prod.snd_sub] at hz ⊢
    omega

theorem square {n m N : ℕ} (hm : 1 ≤ m) (hx : 4*n+13 ≤ N) (hy : 8*m ≤ N+1)
    (top : segment n)
    (bottom : Twin.Route (Rect 0 0 (4*(n:ℤ)+8) 7) (4*(n:ℤ)+7,5) .west
      (2*(n:ℤ)+4,-1) .south (40*n^2+160*n+83) 0) :
    ∃ s, StartsIn N N s ∧ FirstExit N N s (duration n m) := by
  classical
  obtain ⟨x,h⟩ := tower top bottom (m-1)
  rw [Nat.sub_add_cancel hm] at h
  obtain ⟨ink,tile⟩ := h.move (3,0)
  let A := fun z : Point => region n (m-1) (z-(3,0))
  let s : State := ⟨fun z => if A z then ink z else false, (4*(n:ℤ)+7,8*(((m-1:ℕ):ℤ))+5)+(3,0),.west⟩
  have sub {z : Point} (hz : A z) : InBoard N N z := by
    simp only [A,region,Prod.fst_sub,Prod.snd_sub] at hz
    unfold InBoard
    omega
  obtain ⟨stay,ending,_⟩ := tile s rfl rfl (fun _ hz => if_pos hz)
  refine ⟨s,⟨?_,?_⟩,firstExit_of_prefix (fun i hi => sub (stay i hi)) ?_⟩
  · simp only [s,InBoard,Prod.fst_add,Prod.snd_add]; omega
  · intro z hz
    by_contra out
    have na : ¬ A z := fun h => out (sub h)
    simp [s,na] at hz
  · rw [ending]; simp [InBoard]

end Langton.Packed
