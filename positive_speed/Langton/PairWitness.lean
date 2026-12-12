import Langton.SquareSeam

/-! # A physical obstruction to controlling a seam just by its two neighbors

A segment can restore the head and all ink in two consecutive columns, with
arbitrarily many crossings between them but only four on each adjacent seam.
The construction uses the actual ant on a finite square. The paint *outside*
the two columns changes, so the segment cannot simply be repeated.
-/
namespace Langton.PairWitness
open SquareSeam BoardUpper
open scoped Classical

private abbrev Paint := ℤ → ℤ → Prop

private noncomputable def atPos (F : Paint) (x y d : ℤ) : State :=
  ⟨fun p => decide (F p.1 p.2), (x,y), if d = 1 then .east else .west⟩

private def cnt (s : State) (t i : ℕ) : ℕ := crossings s (t+1) i

/-- An in-square segment, with crossing counts at the three cuts.
The two tracked columns have x-coordinates 2 and 3. -/
private def Path (N : ℕ) (s : State) (l c r : ℕ) (z : State) : Prop :=
  ∃ t : ℕ, run s t = z ∧ (∀ j < t, InBoard N N (run s j).pos) ∧
    cnt s t 1 = l ∧ cnt s t 2 = c ∧ cnt s t 3 = r

private theorem cnt_add (s : State) (t u i : ℕ) :
    cnt s (t+u) i = cnt s t i + cnt (run s t) u i := by
  simp only [cnt,crossings,Nat.add_sub_cancel]
  induction u with
  | zero => simp [tally]
  | succ u ih =>
    rw [← Nat.add_assoc, tally, ih, tally, run_add s t u, Nat.add_assoc t u, run_add s t]
    omega

private theorem Path.join {N l c r l' c' r' : ℕ} {s z v : State}
    (a : Path N s l c r z) (b : Path N z l' c' r' v) :
    Path N s (l+l') (c+c') (r+r') v := by
  obtain ⟨t,rfl,h,l₁,c₁,r₁⟩ := a
  obtain ⟨u,rfl,g,l₂,c₂,r₂⟩ := b
  refine ⟨t+u,run_add ..,?_,by rw [cnt_add,l₁,l₂], by rw [cnt_add,c₁,c₂],by rw [cnt_add,r₁,r₂]⟩
  intro j hj
  by_cases hj' : j < t
  · exact h _ hj'
  · have eq : j = t + (j-t) := by omega
    rw [eq,run_add]
    exact g _ (by omega)

private theorem Path.nil (N : ℕ) (s : State) : Path N s 0 0 0 s :=
  ⟨0,rfl,by simp,rfl,rfl,rfl⟩

private theorem Path.cast {N l c r l' c' r' : ℕ} {s z : State} (h : Path N s l c r z)
    (hl : l=l') (hc : c=c') (hr : r=r') : Path N s l' c' r' z := by
  rwa [← hl,← hc,← hr]

private def cut (x X i : ℤ) := if x < i ↔ X < i then (0:ℕ) else 1

private theorem two {N l c r : ℕ} {x y d X Y D : ℤ} {F G : Paint}
    (bounds : 0 ≤ x ∧ x < N ∧ 0 ≤ y ∧ y < N ∧ 0 ≤ Y ∧ Y < N)
    (heading : (d = 1 ∨ d = -1) ∧ (D = 1 ∨ D = -1) ∧ X = x + D ∧
      (Y = y + 1 ∨ Y = y - 1))
    (colors : (F x y ↔ d = Y-y) ∧ (F x Y ↔ D ≠ Y-y))
    (flip : ∀ p q, G p q ↔ if p = x ∧ (q = y ∨ q = Y) then ¬ F p q else F p q)
    (cross : cut x X 2 = l ∧ cut x X 3 = c ∧ cut x X 4 = r) :
    Path N (atPos F x y d) l c r (atPos G X Y D) := by
  have ne : Y ≠ y := by omega
  let a := atPos F x y d
  have h0 : a.pos = (x,y) := rfl
  have h1 : (step a).pos = (x,Y) ∧ (step a).dir = if Y=y+1 then .north else .south := by
    obtain ⟨hd,_,_,hu⟩ := heading
    have hz : a.board a.pos = decide (d = Y-y) := by simp [a,atPos,colors.1]
    change a.pos + vec (turn (a.board a.pos) a.dir) = _ ∧ turn (a.board a.pos) a.dir = _
    rw [hz,h0]
    rcases hd with rfl|rfl <;> rcases hu with rfl|rfl <;>
      simp [a,atPos,turn,vec,right,left,Prod.mk_add_mk,sub_eq_add_neg]
  have h2 : (step (step a)).dir = (atPos G X Y D).dir ∧ (step (step a)).pos = (X,Y) := by
    have b : (step a).board (x,Y) = decide (F x Y) := by simp [a,atPos,step,ne]
    have hb : (step a).board (step a).pos = decide (D ≠ Y-y) := by rw [h1.1,b]; simp [colors.2]
    change turn ((step a).board (step a).pos) (step a).dir = _ ∧
      (step a).pos + vec (turn ((step a).board (step a).pos) (step a).dir) = _
    rw [hb,h1.1,h1.2]
    obtain ⟨_,hd,rfl,hu⟩ := heading
    rcases hd with rfl|rfl <;> rcases hu with rfl|rfl <;>
      simp [atPos,turn,vec,right,left,Prod.mk_add_mk,sub_eq_add_neg]
  have board : (step (step a)).board = (atPos G X Y D).board := by
    funext ⟨p,q⟩
    change (if (p,q) = (step a).pos then !((step a).board (p,q)) else (step a).board (p,q)) = _
    rw [h1.1]
    have neq : y ≠ Y := Ne.symm ne
    by_cases hp : p = x
    · subst p
      by_cases hq : q = y
      · subst q; simp [step,a,atPos,flip,neq]
      by_cases hv : q = Y
      · subst q; simp [step,a,atPos,flip,ne]
      simp [step,a,atPos,flip,hq,hv]
    · simp [step,a,atPos,flip,hp]
  refine ⟨2,?_,?_,?_,?_,?_⟩
  · change step (step a) = _
    change State.mk (step (step a)).board (step (step a)).pos (step (step a)).dir = _
    rw [board,h2.1,h2.2]
    rfl
  · intro i hi
    interval_cases i
    · exact ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1⟩
    · change InBoard N N (step a).pos
      rw [h1.1]
      exact ⟨bounds.1,bounds.2.1,bounds.2.2.2.2⟩
  all_goals
    try change cnt a 2 _ = _
    simp only [cnt,crossings,Nat.add_sub_cancel,tally,run,h2.2,h1.1,h0,iff_self, if_true, Nat.zero_add]
    first | exact cross.1 | exact cross.2.1 | exact cross.2.2

private structure Frame where
  x : ℤ
  y : ℤ
  d : ℤ
  l : ℕ
  c : ℕ
  r : ℕ
  F : Paint

private def Good (N : ℕ) (u v : Frame) : Prop :=
  (0 ≤ u.x ∧ u.x < N ∧ 0 ≤ u.y ∧ u.y < N ∧ 0 ≤ v.y ∧ v.y < N) ∧
  ((u.d = 1 ∨ u.d = -1) ∧ (v.d = 1 ∨ v.d = -1) ∧ v.x = u.x + v.d ∧
     (v.y = u.y + 1 ∨ v.y = u.y - 1)) ∧
  ((u.F u.x u.y ↔ u.d = v.y-u.y) ∧ (u.F u.x v.y ↔ v.d ≠ v.y-u.y)) ∧
  (∀ p q, v.F p q ↔ if p = u.x ∧ (q = u.y ∨ q = v.y) then ¬ u.F p q else u.F p q) ∧
  (u.l + cut u.x v.x 2 = v.l ∧ u.c + cut u.x v.x 3 = v.c ∧ u.r + cut u.x v.x 4 = v.r)

/-- A list of local frames can be played with arbitrary fixed paint
outside the indicated region. Each frame advances by two actual moves. -/
private theorem frames {N m : ℕ} (f : ℕ → Frame) (region Z : Paint)
    (start : (f 0).l = 0 ∧ (f 0).c = 0 ∧ (f 0).r = 0)
    (valid : ∀ i < m, Good N (f i) (f (i+1)) ∧ region (f i).x (f i).y ∧ region (f i).x (f (i+1)).y) :
    Path N (atPos (fun p q => if region p q then (f 0).F p q else Z p q)
      (f 0).x (f 0).y (f 0).d) (f m).l (f m).c (f m).r
      (atPos (fun p q => if region p q then (f m).F p q else Z p q)
        (f m).x (f m).y (f m).d) := by
  induction m with
  | zero =>
    rw [start.1,start.2.1,start.2.2]
    exact Path.nil ..
  | succ m ih =>
    specialize ih (fun j hj => valid j (by omega))
    obtain ⟨⟨h,b,a,j,t⟩,r,s⟩ := valid m (by omega)
    rw [← t.1,← t.2.1,← t.2.2]
    refine ih.join (two h b ?_ ?_ ⟨rfl,rfl,rfl⟩)
    · simp only [r,s,if_true]
      exact a
    · intro p q
      by_cases hr : region p q
      · simpa [hr] using j p q
      · have nt : ¬(p = (f m).x ∧ (q = (f m).y ∨ q = (f (m+1)).y)) := by
          rintro ⟨rfl,rfl|rfl⟩ <;> contradiction
        simp [hr,nt]

private def A (k x y : ℤ) : Prop := 2 ≤ x ∧ x ≤ 3 ∧ y ≤ k
private def U (k x y : ℤ) : Prop := 2 ≤ x ∧ x ≤ 3 ∧ k < y
private def L (x _ : ℤ) : Prop := x < 2
private def R (x _ : ℤ) : Prop := 4 ≤ x

/-- The tracked lower rows are 0 through k in columns 2 and 3.
After i horizontal moves, one column has processed a prefix of length
i + i%2, the other i - i%2. The flag distinguishes the two ascents. -/
private def up (k : ℕ) (b : Bool) (i : ℕ) : Frame :=
  let m : ℤ := k
  let j : ℤ := i
  ⟨if i < k then 2+j%2 else if b then 4 else 2, j,
   if i = k then (if b then 1 else -1) else if i = 0 ∧ b then 1 else if i % 2 = 0 then -1 else 1,
   0, if i=k ∧ b then i-1 else i, if i=k ∧ b then 1 else 0,
   fun p q =>
    (p = 2 ∧ ((q = 0 ∧ (b = true ↔ i = 0)) ∨ (1 ≤ q ∧ q < m ∧ q < j+j%2) ∨
      (q = m ∧ b = false))) ∨
    (p = 3 ∧ ((q = 0 ∧ b = false) ∨ (1 ≤ q ∧ q < m ∧ j-j%2 < q) ∨
      (q = m ∧ (b = true ↔ i = k))))⟩


/-- Downward sweep of the lower strip. The last such sweep exits right. -/
private def down (k : ℕ) (b : Bool) (i : ℕ) : Frame :=
  let m : ℤ := k
  let j : ℤ := i
  ⟨if i < k then 2+j%2 else if b then 4 else 2, m-j,
   if i=k then (if b then 1 else -1) else if (i=0 ∧ b=false) ∨ i%2=1 then 1 else -1,
   0, if i=k ∧ b then i-1 else i, if i=k ∧ b then 1 else 0,
   fun p q =>
    (p = 2 ∧ ((q = 0 ∧ b = true) ∨ (1 ≤ q ∧ q < m ∧ q ≤ m-j-j%2) ∨
      (q = m ∧ (b = true ↔ i = 0)))) ∨
    (p = 3 ∧ ((q = 0 ∧ (b = false ↔ i = k)) ∨ (1 ≤ q ∧ q < m ∧ m-j+j%2 ≤ q) ∨
      (q = m ∧ b = false)))⟩

/-- The ascent on the right takes the ant east along a diagonal and west
along a second diagonal, with a U-turn at the tip. -/
private def rise (k : ℕ) (i : ℕ) : Frame :=
  let m : ℤ := k
  let j : ℤ := i
  ⟨if 2*j ≤ m+2 then 4+j else 4+m+2-j, j, if 2*j ≤ m+2 then 1 else -1,
   0,0,if j=m+3 then 1 else 0,
   fun p q =>
    let a := p-4
    0 ≤ a ∧ 2*a ≤ m+2 ∧ (
      ((q=a ∧ j ≤ a) ∨ (q=a+1 ∧ 2*a < m+2 ∧ a < j)) ∨
      ((q=m+3-a ∧ j ≤ m+2-a) ∨ (q=m+2-a ∧ 2*a < m+2 ∧ m+2-a < j)))⟩

/-- The second visit to the left makes an alternating descent. -/
private def fall (k : ℕ) (i : ℕ) : Frame :=
  let m : ℤ := k
  let j : ℤ := i
  ⟨if i=k+1 then 2 else 1-j%2, m+1-j, if i=0 ∨ i%2=1 ∧ i<k+1 then -1 else 1,
   if i=k+1 then 1 else 0,0,0,
   fun p q =>
     (p=0 ∧ 1 ≤ q ∧ q ≤ m-j+j%2) ∨
     (p=1 ∧ (q=m+2 ∨ (q=m+1 ∧ i=0) ∨ (q=0 ∧ i<k+1) ∨
        (1 ≤ q ∧ q ≤ m ∧ m+1-j-j%2 < q)))⟩

set_option maxHeartbeats 4000000 in
private theorem up_good (k : ℕ) (hk : 2 ≤ k) (he : k % 2 = 0) (b : Bool) (i : ℕ) (hi : i < k) :
    Good (k+6) (up k b i) (up k b (i+1)) ∧
    A k (up k b i).x (up k b i).y ∧ A k (up k b i).x (up k b (i+1)).y := by
  cases b <;> simp only [Good,up,A,cut,Bool.false_eq_true,Bool.true_eq_false,eq_self,Nat.succ_ne_zero,if_false,if_true,
    and_false,false_and,true_and,and_true,false_or,or_false,true_or,or_true, true_iff,iff_true,
    false_iff,iff_false,not_true,not_false_eq_true, Nat.cast_add, Nat.cast_one]
  all_goals
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · intro p q
      split_ifs <;> omega
    · split_ifs <;> omega
    · omega
    · omega

set_option maxHeartbeats 4000000 in
private theorem down_good (k : ℕ) (hk : 2 ≤ k) (he : k % 2 = 0) (b : Bool) (i : ℕ) (hi : i < k) :
    Good (k+6) (down k b i) (down k b (i+1)) ∧
    A k (down k b i).x (down k b i).y ∧ A k (down k b i).x (down k b (i+1)).y := by
  cases b <;> simp only [Good,down,A,cut,Bool.false_eq_true,Bool.true_eq_false,eq_self,Nat.succ_ne_zero,if_false,if_true,
    and_false,false_and,true_and,and_true,false_or,or_false,true_or,or_true, true_iff,iff_true,
    false_iff,iff_false,not_true,not_false_eq_true, Nat.cast_add, Nat.cast_one]
  all_goals
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · intro p q
      split_ifs <;> omega
    · split_ifs <;> omega
    · omega
    · omega

set_option maxHeartbeats 4000000 in
private theorem rise_good (k : ℕ) (hk : 2 ≤ k) (he : k % 2 = 0) (i : ℕ) (hi : i < k+3) :
    Good (k+6) (rise k i) (rise k (i+1)) ∧
    R (rise k i).x (rise k i).y ∧ R (rise k i).x (rise k (i+1)).y := by
  simp only [Good,rise,R,cut,Bool.false_eq_true,Bool.true_eq_false,eq_self,Nat.succ_ne_zero,if_false,if_true,
    and_false,false_and,true_and,and_true,false_or,or_false,true_or,or_true, true_iff,iff_true,
    false_iff,iff_false,not_true,not_false_eq_true, Nat.cast_add, Nat.cast_one]
  all_goals
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · intro p q
      split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

set_option maxHeartbeats 4000000 in
private theorem fall_good (k : ℕ) (hk : 2 ≤ k) (he : k % 2 = 0) (i : ℕ) (hi : i < k+1) :
    Good (k+6) (fall k i) (fall k (i+1)) ∧
    L (fall k i).x (fall k i).y ∧ L (fall k i).x (fall k (i+1)).y := by
  simp only [Good,fall,L,cut,Bool.false_eq_true,Bool.true_eq_false,eq_self,Nat.succ_ne_zero,if_false,if_true,
    and_false,false_and,true_and,and_true,false_or,or_false,true_or,or_true, true_iff,iff_true,
    false_iff,iff_false,not_true,not_false_eq_true, Nat.cast_add, Nat.cast_one]
  all_goals
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · intro p q
      split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

/-- The first rightward exit returns one row higher. -/
private def turnR (k : ℕ) (i : ℕ) : Frame :=
  let F := (rise k 0).F
  if i=0 then ⟨4,k,1,0,0,0,fun p q => (p=4 ∧ (q=k ∨ q=(k:ℤ)+1)) ∨ F p q⟩
  else ⟨3,(k:ℤ)+1,-1,0,0,1,F⟩

/-- The first leftward exit returns three rows lower. -/
private def turnL (k : ℕ) : ℕ → Frame
  | 0 => ⟨1,(k:ℤ)+3,-1,0,0,0,fun p q =>
      (p=0 ∧ 1 ≤ q ∧ q ≤ (k:ℤ)+2) ∨ (p=1 ∧ (q=(k:ℤ)+3 ∨ q=k ∨ q=0))⟩
  | 1 => ⟨0,(k:ℤ)+2,-1,0,0,0,fun p q =>
      (p=0 ∧ 1 ≤ q ∧ q ≤ (k:ℤ)+2) ∨ (p=1 ∧ (q=(k:ℤ)+2 ∨ q=k ∨ q=0))⟩
  | 2 => ⟨1,(k:ℤ)+1,1,0,0,0,fun p q =>
      (p=0 ∧ 1 ≤ q ∧ q ≤ k) ∨ (p=1 ∧ (q=(k:ℤ)+2 ∨ q=k ∨ q=0))⟩
  | _ => ⟨2,k,1,1,0,0,(fall k 0).F⟩

/-- Two passages through the top three rows. -/
private def tip (k : ℕ) : ℕ → Frame
  | 0 => ⟨3,(k:ℤ)+1,-1,0,0,0,fun p q => p=2 ∧ q=(k:ℤ)+1 ∨ p=3 ∧ q=(k:ℤ)+2⟩
  | 1 => ⟨2,(k:ℤ)+2,-1,0,1,0,fun p q => (p=2 ∨ p=3) ∧ q=(k:ℤ)+1⟩
  | 2 => ⟨3,(k:ℤ)+3,1,0,2,0,fun p q => p=2 ∧ k<q ∧ q≤(k:ℤ)+3 ∨ p=3 ∧ q=(k:ℤ)+1⟩
  | 3 => ⟨2,(k:ℤ)+2,-1,0,3,0,fun p q => (p=2 ∨ p=3) ∧ k<q ∧ q≤(k:ℤ)+3⟩
  | 4 => ⟨3,(k:ℤ)+1,1,0,4,0,fun p q => p=2 ∧ q=(k:ℤ)+3 ∨ p=3 ∧ k<q ∧ q≤(k:ℤ)+3⟩
  | 5 => ⟨2,(k:ℤ)+2,-1,0,5,0,fun p q => (p=2 ∨ p=3) ∧ q=(k:ℤ)+3⟩
  | _ => ⟨1,(k:ℤ)+3,-1,1,5,0,fun p q => p=2 ∧ q=(k:ℤ)+2 ∨ p=3 ∧ q=(k:ℤ)+3⟩

private def tipBack (k : ℕ) : ℕ → Frame
  | 0 => ⟨3,(k:ℤ)+3,-1,0,0,0,(tip k 6).F⟩
  | 1 => ⟨2,(k:ℤ)+2,-1,0,1,0,fun p q => (p=2 ∨ p=3) ∧ q=(k:ℤ)+2⟩
  | _ => ⟨1,(k:ℤ)+1,-1,1,1,0,(tip k 0).F⟩

set_option maxHeartbeats 4000000 in
private theorem turnR_good (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < 1) :
    Good (k+6) (turnR k i) (turnR k (i+1)) ∧
    R (turnR k i).x (turnR k i).y ∧ R (turnR k i).x (turnR k (i+1)).y := by
  interval_cases i
  norm_num [Good,turnR,cut,R,rise]
  all_goals
    repeat' apply And.intro
    all_goals first | omega | (intro p q; split_ifs <;> omega)

set_option maxHeartbeats 4000000 in
private theorem turnL_good (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < 3) :
    Good (k+6) (turnL k i) (turnL k (i+1)) ∧
    L (turnL k i).x (turnL k i).y ∧ L (turnL k i).x (turnL k (i+1)).y := by
  interval_cases i <;>
    norm_num [Good,turnL,cut,L,fall]
  all_goals
    repeat' apply And.intro
    all_goals first | omega | (intro p q; split_ifs <;> omega)

set_option maxHeartbeats 4000000 in
private theorem tip_good (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < 6) :
    Good (k+6) (tip k i) (tip k (i+1)) ∧
    U k (tip k i).x (tip k i).y ∧ U k (tip k i).x (tip k (i+1)).y := by
  interval_cases i <;>
    norm_num [Good,tip,cut,U]
  all_goals
    repeat' apply And.intro
    all_goals first | omega | (intro p q; split_ifs <;> omega)

set_option maxHeartbeats 4000000 in
private theorem tipBack_good (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < 2) :
    Good (k+6) (tipBack k i) (tipBack k (i+1)) ∧
    U k (tipBack k i).x (tipBack k i).y ∧ U k (tipBack k i).x (tipBack k (i+1)).y := by
  interval_cases i <;>
    norm_num [Good,tipBack,cut,U,tip]
  all_goals
    repeat' apply And.intro
    all_goals first | omega | (intro p q; split_ifs <;> omega)

private def sheet (k : ℕ) (l a u r : Paint) : Paint := fun p q =>
  if L p q then l p q else if R p q then r p q else if A k p q then a p q else u p q

private def IsLayer (z : Paint) (g : Paint → Paint) :=
  ∀ F p q, g F p q ↔ if z p q then F p q else g (fun _ _ => False) p q

private theorem segment {N m l c r : ℕ} {x y d X Y D : ℤ} {F G : Paint}
    {f : ℕ → Frame} {z : Paint} (g : Paint → Paint)
    (layer : IsLayer z g)
    (valid : ∀ i < m, Good N (f i) (f (i+1)) ∧ z (f i).x (f i).y ∧ z (f i).x (f (i+1)).y)
    (start : f 0 = ⟨x,y,d,0,0,0,F⟩)
    (finish : f m = ⟨X,Y,D,l,c,r,G⟩) :
    Path N (atPos (g F) x y d) l c r (atPos (g G) X Y D) := by
  have g_eq (H : Paint) : (fun p q => if z p q then H p q else g (fun _ _ => False) p q) = g H :=
    funext fun p => funext fun q => propext (layer H p q).symm
  have h := frames f z (g (fun _ _ => False)) (by rw [start]; exact ⟨rfl,rfl,rfl⟩) valid
  rw [start,finish,g_eq,g_eq] at h
  exact h

private theorem layerA (k : ℕ) (l u r : Paint) :
    IsLayer (A k) (fun a => sheet k l a u r) := by
  intro F p q
  simp only [sheet,L,A,R]
  split_ifs <;> first | rfl | omega

private theorem layerU (k : ℕ) (l a r : Paint) :
    IsLayer (U k) (fun u => sheet k l a u r) := by
  intro F p q
  simp only [sheet,L,A,R,U]
  split_ifs <;> first | rfl | omega

private theorem layerL (k : ℕ) (a u r : Paint) :
    IsLayer L (fun l => sheet k l a u r) := by
  intro F p q
  simp only [sheet]
  split_ifs <;> rfl

private theorem layerR (k : ℕ) (l a u : Paint) :
    IsLayer R (fun r => sheet k l a u r) := by
  intro F p q
  simp only [sheet,L,R]
  split_ifs <;> first | rfl | omega

private theorem firstAscent (k : ℕ) (hk : 2 ≤ k) (he : k%2 = 0) (l u r : Paint) :
    Path (k+6) (atPos (sheet k l (up k true 0).F u r) 2 0 1) 0 (k-1) 1
      (atPos (sheet k l (down k false 0).F u r) 4 k 1) := by
  refine segment (m := k) (f := up k true) _ (layerA k l u r) (up_good k hk he true) ?_ ?_
  · simp [up,show k ≠ 0 by omega, show 0 < k by omega]; omega
  · simp [up,down,show k ≠ 0 by omega, show 0 < k by omega, Frame.mk.injEq]
    all_goals first | omega | (funext p q; apply propext; omega)

private theorem rightTurn (k : ℕ) (hk : 2 ≤ k) (l a u : Paint) :
    Path (k+6) (atPos (sheet k l a u (turnR k 0).F) 4 k 1) 0 0 1
      (atPos (sheet k l a u (rise k 0).F) 3 ((k:ℤ)+1) (-1)) := by
  refine segment (m := 1) (f := turnR k) _ (layerR k l a u) (turnR_good k hk) ?_ ?_
  · rfl
  · rfl

private theorem topLoop (k : ℕ) (hk : 2 ≤ k) (l a r : Paint) :
    Path (k+6) (atPos (sheet k l a (tip k 0).F r) 3 ((k:ℤ)+1) (-1)) 1 5 0
      (atPos (sheet k l a (tipBack k 0).F r) 1 ((k:ℤ)+3) (-1)) := by
  refine segment (m := 6) (f := tip k) _ (layerU k l a r) (tip_good k hk) ?_ ?_
  · rfl
  · rfl

private theorem leftTurn (k : ℕ) (hk : 2 ≤ k) (a u r : Paint) :
    Path (k+6) (atPos (sheet k (turnL k 0).F a u r) 1 ((k:ℤ)+3) (-1)) 1 0 0
      (atPos (sheet k (fall k 0).F a u r) 2 k 1) := by
  refine segment (m := 3) (f := turnL k) _ (layerL k a u r) (turnL_good k hk) ?_ ?_
  · rfl
  · rfl

private theorem firstDescent (k : ℕ) (hk : 2 ≤ k) (he : k%2 = 0) (l u r : Paint) :
    Path (k+6) (atPos (sheet k l (down k false 0).F u r) 2 k 1) 0 k 0
      (atPos (sheet k l (up k false 0).F u r) 2 0 (-1)) := by
  refine segment (m := k) (f := down k false) _ (layerA k l u r) (down_good k hk he false) ?_ ?_
  · simp [down,show k ≠ 0 by omega, show 0 < k by omega]; omega
  · simp [up,down,show k ≠ 0 by omega, show 0 < k by omega, Frame.mk.injEq]
    all_goals first | omega | (funext p q; apply propext; omega)

private theorem secondAscent (k : ℕ) (hk : 2 ≤ k) (he : k%2 = 0) (l u r : Paint) :
    Path (k+6) (atPos (sheet k l (up k false 0).F u r) 2 0 (-1)) 0 k 0
      (atPos (sheet k l (down k true 0).F u r) 2 k (-1)) := by
  refine segment (m := k) (f := up k false) _ (layerA k l u r) (up_good k hk he false) ?_ ?_
  · simp [up,show k ≠ 0 by omega, show 0 < k by omega]
  · simp [up,down,show k ≠ 0 by omega, show 0 < k by omega, Frame.mk.injEq]
    all_goals first | omega | (funext p q; apply propext; omega)

private theorem secondDescent (k : ℕ) (hk : 2 ≤ k) (he : k%2 = 0) (l u r : Paint) :
    Path (k+6) (atPos (sheet k l (down k true 0).F u r) 2 k (-1)) 0 (k-1) 1
      (atPos (sheet k l (up k true 0).F u r) 4 0 1) := by
  refine segment (m := k) (f := down k true) _ (layerA k l u r) (down_good k hk he true) ?_ ?_
  · simp [down,show k ≠ 0 by omega, show 0 < k by omega]; omega
  · simp [up,down,show k ≠ 0 by omega, show 0 < k by omega, Frame.mk.injEq]
    all_goals first | omega | (funext p q; apply propext; omega)

private theorem rightRise (k : ℕ) (hk : 2 ≤ k) (he : k%2 = 0) (l a u : Paint) :
    Path (k+6) (atPos (sheet k l a u (rise k 0).F) 4 0 1) 0 0 1
      (atPos (sheet k l a u (rise k (k+3)).F) 3 ((k:ℤ)+3) (-1)) := by
  refine segment (m := k+3) (f := rise k) _ (layerR k l a u) (rise_good k hk he) ?_ ?_
  · simp [rise,show k ≠ 0 by omega, show 0 < k by omega]; omega
  · simp [rise,show k ≠ 0 by omega, show 0 < k by omega, Frame.mk.injEq]
    split_ifs <;> omega

private theorem topReturn (k : ℕ) (hk : 2 ≤ k) (l a r : Paint) :
    Path (k+6) (atPos (sheet k l a (tipBack k 0).F r) 3 ((k:ℤ)+3) (-1)) 1 1 0
      (atPos (sheet k l a (tip k 0).F r) 1 ((k:ℤ)+1) (-1)) := by
  refine segment (m := 2) (f := tipBack k) _ (layerU k l a r) (tipBack_good k hk) ?_ ?_
  · rfl
  · rfl

private theorem leftFall (k : ℕ) (hk : 2 ≤ k) (he : k%2 = 0) (a u r : Paint) :
    Path (k+6) (atPos (sheet k (fall k 0).F a u r) 1 ((k:ℤ)+1) (-1)) 1 0 0
      (atPos (sheet k (fall k (k+1)).F a u r) 2 0 1) := by
  refine segment (m := k+1) (f := fall k) _ (layerL k a u r) (fall_good k hk he) ?_ ?_
  · simp [fall,show k ≠ 0 by omega, show 0 < k by omega]
  · simp [fall,show k ≠ 0 by omega, show 0 < k by omega, Frame.mk.injEq]

/-- Initial finite seed on a square of side k+6, with k even and k ≥ 2. -/
noncomputable def beginState (k : ℕ) := atPos
  (sheet k (turnL k 0).F (up k true 0).F (tip k 0).F (turnR k 0).F) 2 0 1

private noncomputable def endState (k : ℕ) := atPos
  (sheet k (fall k (k+1)).F (up k true 0).F (tip k 0).F (rise k (k+3)).F) 2 0 1

/-- Chronological composition. The four sweeps contribute k-1, k, k,
k-1 internal crossings. The two visits to the top contribute five and
one more. Each of the four exterior excursions costs two crossings
of its corresponding outer seam. -/
private theorem trip (k : ℕ) (hk : 2 ≤ k) (he : k%2=0) :
    Path (k+6) (beginState k) 4 (4*k+4) 4 (endState k) := by
  have a := firstAscent k hk he (turnL k 0).F (tip k 0).F (turnR k 0).F
  have b := a.join (rightTurn k hk _ _ _)
  have c := b.join (topLoop k hk _ _ _)
  have d := c.join (leftTurn k hk _ _ _)
  have e := d.join (firstDescent k hk he _ _ _)
  have f := e.join (secondAscent k hk he _ _ _)
  have g := f.join (secondDescent k hk he _ _ _)
  have h := g.join (rightRise k hk he _ _ _)
  have i := h.join (topReturn k hk _ _ _)
  have j := i.join (leftFall k hk he _ _ _)
  exact j.cast rfl (by omega) rfl

private theorem supported (k : ℕ) (hk : 2 ≤ k) : StartsIn (k+6) (k+6) (beginState k) := by
  constructor
  · change InBoard (k+6) (k+6) (2,0)
    simp only [InBoard]
    omega
  · rintro ⟨p,q⟩ hp
    simp [beginState,atPos,sheet,L,R,A,turnL,up,tip,turnR,rise,show 0 < k by omega,
      show k ≠ 0 by omega] at hp
    simp only [InBoard]
    split_ifs at hp <;> omega

/-- Everything visible to a potential based on the ant's full pose and
the two complete columns on either side of seam i. -/
def view (i : ℕ) (s : State) : Point × Dir × (ℤ → Bool × Bool) :=
  (s.pos,s.dir,fun q => (s.board (i,q),s.board ((i:ℤ)+1,q)))

private theorem reset (k : ℕ) : view 2 (endState k) = view 2 (beginState k) := by
  simp [view,beginState,endState,atPos,sheet,L,R]

/-- A physical square-board segment restoring all the locally visible data.
Here q is the number of moves. The definition of crossings uses t-1
moves, which accounts for the q+1 arguments. -/
theorem repeated_pair (k : ℕ) (hk : 2 ≤ k) (he : k%2=0) :
    ∃ s q, StartsIn (k+6) (k+6) s ∧ (∀ j ≤ q, InBoard (k+6) (k+6) (run s j).pos) ∧
      view 2 (run s q) = view 2 s ∧
      crossings s (q+1) 1 = 4 ∧ crossings s (q+1) 2 = 4*k+4 ∧ crossings s (q+1) 3 = 4 := by
  obtain ⟨q,hq,hstay,hl,hc,hr⟩ := trip k hk he
  refine ⟨beginState k,q,supported k hk,?_,by rw [hq,reset],hl,hc,hr⟩
  intro j hj
  rcases lt_or_eq_of_le hj with h|rfl
  · exact hstay j h
  · rw [hq]
    exact (supported k hk).1

/-- No fixed function of the two neighboring crossing counts, even with
an additive change of an arbitrary two-column potential, bounds the
central count on every in-board segment. The potential may depend on
the side length and seam. The proposed bound B must be independent of
the side length. This does not rule out global or averaged estimates. -/
theorem no_local_transfer
    (B : ℕ → ℕ → ℝ)
    (P : ℕ → ℕ → (Point × Dir × (ℤ → Bool × Bool)) → ℝ) :
    ¬ ∀ (N i : ℕ) (s : State) (q : ℕ), 0 < i → i+2 < N →
      StartsIn N N s → (∀ j ≤ q, InBoard N N (run s j).pos) →
      (crossings s (q+1) i : ℝ) ≤ B (crossings s (q+1) (i-1)) (crossings s (q+1) (i+1)) +
        (P N i (view i (run s q)) - P N i (view i s)) := by
  intro law
  obtain ⟨n,hn⟩ := exists_nat_gt (B 4 4)
  obtain ⟨s,q,hs,hq,eq,hl,hc,hr⟩ := repeated_pair (2*n+2) (by omega) (by omega)
  have h := law _ 2 s q (by omega) (by omega) hs hq
  rw [eq,sub_self,add_zero,hc,show 2-1=1 by decide,hl,hr] at h
  push_cast at h
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end Langton.PairWitness
