import Langton.DiagonalVisits

/-!
# Two traversals joined across the first exit edge

The ant read sites are replayed in reverse order in a reflected copy of
the square. Complementing the final paint in the copy implements the
inverse dynamics. The two paths occupy disjoint squares with no gap.
-/
namespace Langton.Fold
open Stack

def reflect (N : ℕ) (d : Dir) (p : Point) : Point :=
  match d with
  | .east => (2*(N:ℤ)-1-p.1,p.2)
  | .west => (-1-p.1,p.2)
  | .north => (p.1,2*(N:ℤ)-1-p.2)
  | .south => (p.1,-1-p.2)

def off (N : ℕ) : Dir → Point
  | .west => (N,0)
  | .south => (0,N)
  | _ => (0,0)

def heading (d : Dir) (u : Dir) : Dir :=
  match d with
  | .east | .west => match u with
    | .south => .north
    | .north => .south
    | _ => u
  | .north | .south => match u with
    | .east => .west
    | .west => .east
    | _ => u

@[simp] theorem involution (N : ℕ) (d : Dir) (p : Point) :
    reflect N d (reflect N d p) = p := by cases d <;> simp [reflect]

private theorem inverse_turn (d u : Dir) (b : Bool) : turn b (heading d (turn b u)) =
    heading d u := by cases d <;> cases u <;> cases b <;> rfl

private theorem inverse_move (N : ℕ) (d u : Dir) (p : Point) :
    reflect N d p + vec (heading d u) = reflect N d (p - vec u) := by
  cases d <;> cases u <;> simp [reflect,vec,heading,Prod.ext_iff] <;> omega

def back (N : ℕ) (d : Dir) (s : State) : State :=
  ⟨fun z => !(s.board (reflect N d z)),reflect N d (s.pos - vec s.dir),heading d s.dir⟩

theorem undo (N : ℕ) (d : Dir) (s : State) : step (back N d (step s)) = back N d s := by
  simp only [back,step,add_sub_cancel_right,involution,if_true,Bool.not_not,
    inverse_turn,inverse_move,State.mk.injEq,and_true]
  funext p
  have eq : p = reflect N d s.pos ↔ reflect N d p = s.pos := by
    constructor
    · intro h; simp [h]
    · intro h; rw [← h, involution]
  simp only [eq]
  split <;> rfl

theorem undo_run (N : ℕ) (d : Dir) (s : State) (t i : ℕ) (hi : i ≤ t) :
    run (back N d (run s t)) i = back N d (run s (t-i)) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run,ih (by omega),show t-i=t-(i+1)+1 by omega,run,undo]

theorem back_pos (N : ℕ) (d : Dir) (s : State) (t i : ℕ) (hi : i < t) :
    (run (back N d (run s t)) i).pos = reflect N d (run s (t-1-i)).pos := by
  rw [undo_run N d s t i hi.le,show t-i=t-1-i+1 by omega]
  simp only [back,run,step,add_sub_cancel_right]

variable {N t : ℕ} {s : State}

theorem prior (ht : FirstExit N N s t) (i : ℕ) (hi : i < t) : InBoard N N (run s i).pos :=
  by_contra fun out => (not_le.mpr hi) (ht.2 out)

theorem fit (d : Dir) {p : Point} (h : InBoard N N p) :
    ¬InBoard N N (reflect N d p) ∧ InBoard (2*N) (2*N) (p + off N d) ∧
      InBoard (2*N) (2*N) (reflect N d p + off N d) := by
  cases d <;> simp only [InBoard,off,reflect,Prod.fst_add,Prod.snd_add] at * <;> omega

private theorem joint (hs : StartsIn N N s) (ht : FirstExit N N s t) :
    (back N (run s t).dir (run s t)).pos = (run s t).pos ∧
      (back N (run s t).dir (run s t)).dir = (run s t).dir := by
  have out : ¬InBoard N N (run s t).pos := ht.1
  cases t with
  | zero => exact (out hs.1).elim
  | succ t =>
    have h := prior ht t (by omega)
    rw [run] at out ⊢
    generalize run s t = u at *
    simp only [back,step,add_sub_cancel_right] at out ⊢
    generalize turn (u.board u.pos) u.dir = d at *
    cases d <;> simp only [InBoard,reflect,heading,vec,Prod.fst_add,Prod.snd_add,
      Prod.mk.injEq, and_true, true_and] at * <;> apply Prod.ext <;> simp <;> omega

private theorem follow {r s : State} {A : Point → Prop} (hp : r.pos = s.pos)
    (hd : r.dir = s.dir) (hb : ∀ p, A p → r.board p = s.board p)
    (ha : ∀ i < t, A (run s i).pos) (i : ℕ) (hi : i ≤ t) :
    (run r i).pos = (run s i).pos ∧ (run r i).dir = (run s i).dir ∧
      ∀ p, A p → (run r i).board p = (run s i).board p := by
  induction i with
  | zero => exact ⟨hp,hd,hb⟩
  | succ i ih =>
    obtain ⟨pos,dir,board⟩ := ih (by omega)
    have color := board _ (ha i hi)
    simp only [run,step,pos,dir,color,true_and]
    intro z hz
    rw [board z hz]

/-- Embed the forward and reversed portions into a finite square of side 2N. -/
theorem doubled (hs : StartsIn N N s) (ht : FirstExit N N s t) :
    ∃ r T, StartsIn (2*N) (2*N) r ∧ FirstExit (2*N) (2*N) r T ∧ 2*t ≤ T ∧
      ∀ i < t, (run r i).pos = (run s i).pos + off N (run s t).dir ∧
        (run r (t+i)).pos = reflect N (run s t).dir (run s (t-1-i)).pos + off N (run s t).dir := by
  classical
  let d := (run s t).dir
  let y := back N d (run s t)
  let x : State := ⟨fun z => if InBoard N N z then s.board z else y.board z,s.pos,s.dir⟩
  let a := off N d
  let r : State := ⟨fun z => if InBoard (2*N) (2*N) z then x.board (z-a) else false,
    s.pos+a,s.dir⟩
  have sr : StartsIn (2*N) (2*N) r := by
    refine ⟨(fit d hs.1).2.1,?_⟩
    intro z hz
    by_contra h
    simp [r,h] at hz
  have hx := follow (r:=shift a r) (s:=s) (A:=InBoard N N) (by simp [shift,r]) rfl
    (by
      intro p hp
      have h : InBoard (2*N) (2*N) (p+a) := (fit d hp).2.1
      simp [shift,r,h,x,hp]) (prior ht)
  have hy : ∀ i < t, InBoard N N (reflect N d (run y i).pos) := by
    intro i hi
    rw [show y = _ from (rfl : y = back N d (run s t)),back_pos _ _ _ _ _ hi,involution]
    exact prior ht _ (by omega)
  have he := joint hs ht
  have hz := follow (r:=run (shift a r) t) (s:=y) (A:=fun p => InBoard N N (reflect N d p))
    ((hx t le_rfl).1.trans he.1.symm) ((hx t le_rfl).2.1.trans he.2.symm)
    (by
      intro p hp
      have h := fit d hp
      rw [involution] at h
      have nt : ∀ i < t, (run (shift a r) i).pos ≠ p := by
        intro i hi eq
        apply h.1
        rw [← eq,(hx i hi.le).1]
        exact prior ht i hi
      rw [untouched nt]
      have sub : InBoard (2*N) (2*N) (p+a) := h.2.2
      simp [shift,r,sub,x,h.1]) hy
  have paths (i : ℕ) (hi : i < t) :
      (run r i).pos = (run s i).pos + a ∧
      (run r (t+i)).pos = reflect N d (run s (t-1-i)).pos + a := by
    have f := (hx i hi.le).1
    have b := (hz i hi.le).1
    rw [shift_run] at f
    rw [← run_add,shift_run] at b
    rw [show y = _ from (rfl : y = back N d (run s t)),back_pos _ _ _ _ _ hi] at b
    exact ⟨sub_eq_iff_eq_add.mp f,sub_eq_iff_eq_add.mp b⟩
  obtain ⟨T,hT,_⟩ := square_firstExit r (2*N)
  refine ⟨r,T,sr,hT,?_,paths⟩
  by_contra! lt
  apply hT.1
  by_cases h : T < t
  · rw [(paths T h).1]
    exact (fit d (prior ht T h)).2.1
  · rw [show T = t+(T-t) by omega,(paths _ (by omega)).2]
    exact (fit d (prior ht _ (by omega))).2.2


/-- Embed a run by translating all read cells into a larger square. -/
theorem relocate {M : ℕ} (hs : StartsIn N N s) (ht : FirstExit N N s t) (a : Point)
    (sub : ∀ p, InBoard N N p → InBoard M M (p+a)) :
    ∃ r T, StartsIn M M r ∧ FirstExit M M r T ∧ t ≤ T ∧
      ∀ i < t, (run r i).pos = (run s i).pos + a := by
  let r := shift (-a) s
  have sr : StartsIn M M r := by
    refine ⟨by simpa [r,shift] using sub _ hs.1,?_⟩
    intro p hp
    simpa [sub_eq_add_neg] using sub _ (hs.2 (p+ -a) hp)
  obtain ⟨T,hT,_⟩ := square_firstExit r M
  have path (i : ℕ) : (run r i).pos = (run s i).pos + a := by
    unfold r
    rw [shift_run]
    simp [shift]
  refine ⟨r,T,sr,hT,?_,fun i _ => path i⟩
  by_contra! h
  apply hT.1
  rw [path]
  exact sub _ (prior ht T h)

end Langton.Fold
