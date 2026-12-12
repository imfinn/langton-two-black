import Langton.Core

/-!
# A three-column obstruction to quadratically many independent requests

The strip has columns 0,1,2. Every excursion enters westward at column 2
on an even global row and must exit eastward at column 2. Its internal
paint is retained. Between excursions a driver may select any such entry
row, ignoring the ant's trajectory outside the strip. This last freedom
is essential. These are *not* asserted to be runs of the ant on a square.

A strip of height 18m+2 can complete at least m³ requests. This rules
out a uniform quadratic bound for this particular relaxation even at
depth three. It does not rule out a uniform quadratic bound for real
runs, nor a quadratic bound in the average over seams.
-/
namespace Langton.PairDriven

/-- The first two columns store a pair of bits per row. The column facing
the driver stores one bit per row. Bits are spins. At a horizontal-in
site, true means black. At a vertical-in site, true means white.
The axis is fixed by the parity of the site. -/
abbrev Pair := Bool × Bool
abbrev Wall := List Pair
abbrev Face := List Bool

theorem horizontal_turn (east spin : Bool) :
    turn spin (if east then .east else .west) =
      if (east == spin) then .north else .south := by
  cases east <;> cases spin <;> rfl

theorem vertical_turn (north spin : Bool) :
    turn (!spin) (if north then .north else .south) =
      if (north == spin) then .east else .west := by
  cases north <;> cases spin <;> rfl

private def readAt (w : Wall) (f : Face) (x y : ℕ) : Option Bool :=
  if x == 2 then f[y]? else
    w[y]?.map (fun b => if x == 0 then b.1 else b.2)

private def setAt (w : Wall) (f : Face) (x y : ℕ) (b : Bool) : Wall × Face :=
  if x == 2 then (w,f.set y b) else
  let row := w[y]?.getD (false,false)
  (w.set y (if x == 0 then (b,row.2) else (row.1,b)),f)

/-- One unit of fuel pays for two turns, flips and moves. Stepping
outside the window is forbidden except for a normal eastward exit. -/
def localRun : ℕ → Wall → Face → ℕ → ℕ → Bool → Option (Wall × Face)
  | 0, _, _, _, _, _ => none
  | k+1, w, f, x, y, east => do
    let a ← readAt w f x y
    let north := east == a
    if !north && y == 0 then none else
      let z := if north then y+1 else y-1
      let (w₁,f₁) := setAt w f x y (!a)
      let b ← readAt w₁ f₁ x z
      let out := north == b
      let (w₂,f₂) := setAt w₁ f₁ x z (!b)
      if out && x == 2 then some (w₂,f₂)
      else if !out && x == 0 then none
      else localRun k w₂ f₂ (if out then x+1 else x-1) z out

/-- A finite list of requests. The parameter is the parity of the
first row of this window, measured in the entire strip. -/
def requests (p : ℕ) : List ℕ → Wall → Face → Option (Wall × Face)
  | [], w, f => some (w,f)
  | y::ys, w, f => do
    if (p+y)%2 != 0 then none else
      let (w',f') ← localRun 11 w f 2 y false
      requests p ys w' f'

/-- A derivation of at least n requests, with an offset p for the first
row. A successful trace confined to a window can be used in a taller
strip, leaving the rest of the paint untouched. -/
inductive Driven : ℕ → Wall → Face → Wall → Face → ℕ → Prop where
  | refl (p w f) : Driven p w f w f 0
  | checked {p w f w' f'} (ys : List ℕ) (sizes : w.length = f.length)
      (cert : requests (p%2) ys w f = some (w',f')) :
      Driven p w f w' f' ys.length
  | trans {p w f a b w' f' i j} : Driven p w f a b i → Driven p a b w' f' j →
      Driven p w f w' f' (i+j)
  | frame {p w f w' f' i} (l r : Wall) (u v : Face)
      (before : l.length = u.length) (after : r.length = v.length) :
      Driven (p+l.length) w f w' f' i →
      Driven p (l++w++r) (u++f++v) (l++w'++r) (u++f'++v) i
  | weaken {p w f w' f' i j} : Driven p w f w' f' i → j ≤ i → Driven p w f w' f' j

private def plus (n : ℕ) : Face := List.replicate n true
private def minus (n : ℕ) : Face := List.replicate n false

private def emit : Bool → Wall
  | false => [(false,false),(false,false),(false,false),(false,false)]
  | true  => [(false,false),(true,true),(true,false),(false,false)]

private def absorb : Bool → Wall
  | false => [(true,true),(false,true),(false,false),(true,true)]
  | true  => [(true,true),(true,true),(true,true),(true,true)]

private def sourceRows : List ℕ := [2,2,0,4,4,2,2,4,2,2,2,2,4,2,2,6,4,4]
private def sinkRows : List ℕ := [5,5,7,3,3,5,5,3,5,5,5,5,3,5,5,1,3,3]

set_option maxHeartbeats 4000000 in
private theorem source (p : ℕ) (hp : p%2 = 0) :
    Driven p (emit false ++ emit true) (minus 8)
       (emit true ++ emit false) (plus 4 ++ minus 4) 18 := by
  apply Driven.checked sourceRows (by decide)
  rw [hp]
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem sink (p : ℕ) (hp : p%2 = 1) :
    Driven p (absorb false ++ absorb true) (plus 8)
       (absorb true ++ absorb false) (plus 4 ++ minus 4) 18 := by
  apply Driven.checked sinkRows (by decide)
  rw [hp]
  decide +kernel

private theorem bounce (p : ℕ) (a b : Pair) :
    Driven p [a,b] [false,true] [a,b] [true,false] 1 := by
  by_cases hp : p%2 = 0
  · apply Driven.checked [0] rfl
    rw [hp]
    rfl
  · apply Driven.checked [1] rfl
    rw [show p%2 = 1 by omega]
    rfl


/-- A sequence affecting the facing column only, available for both
offsets and every choice of the other two columns. -/
private def Move (f g : Face) (i : ℕ) : Prop :=
  f.length = g.length ∧ ∀ p (w : Wall), w.length = f.length → Driven p w f w g i

private theorem Move.refl (f : Face) : Move f f 0 :=
  ⟨rfl,fun p w _ => .refl p w f⟩

private theorem Move.single : Move [false,true] [true,false] 1 := by
  refine ⟨rfl, fun p w hw => ?_⟩
  match w with
  | [a,b] => exact bounce p a b
  | [] | [_] | _::_::_::_ => simp at hw

private theorem Move.trans {f g h : Face} {i j : ℕ} (a : Move f g i) (b : Move g h j) :
    Move f h (i+j) :=
  ⟨a.1.trans b.1,fun p w hw => .trans (a.2 p w hw) (b.2 p w (hw.trans a.1))⟩

private theorem splitWall (w : Wall) (n : ℕ) (hn : n ≤ w.length) :
    ∃ u v : Wall, w = u ++ v ∧ u.length = n := by
  refine ⟨w.take n,w.drop n,(List.take_append_drop n w).symm,?_⟩
  simp [List.length_take,hn]

private theorem Move.frame {f g : Face} {i : ℕ} (a : Move f g i) (u v : Face) :
    Move (u++f++v) (u++g++v) i := by
  refine ⟨by simp [a.1],fun p w hw => ?_⟩
  simp only [List.length_append] at hw
  obtain ⟨l,t,rfl,hl⟩ := splitWall w u.length (by omega)
  rw [List.length_append] at hw
  obtain ⟨m,r,rfl,hm⟩ := splitWall t f.length (by omega)
  rw [List.length_append] at hw
  rw [← List.append_assoc]
  exact Driven.frame l r u v hl (by omega) (a.2 _ m hm)

private theorem bubble (j : ℕ) :
    Move (minus 1 ++ plus j) (plus j ++ minus 1) j := by
  induction j with
  | zero => simpa [plus] using Move.refl (minus 1)
  | succ j ih =>
    have h := Move.single.frame [] (plus j)
    have h' := ih.frame (plus 1) []
    have hj : plus (j+1) = plus 1 ++ plus j := by simp [plus,List.replicate_succ]
    rw [hj, Nat.add_comm j 1]
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using
      Move.trans (f := [] ++ (minus 1 ++ plus 1) ++ plus j) h
        (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using h')

private theorem block (i j : ℕ) :
    Move (minus i ++ plus j) (plus j ++ minus i) (i*j) := by
  induction i with
  | zero => simpa [minus] using Move.refl (plus j)
  | succ i ih =>
    have hi : minus (i+1) = minus i ++ minus 1 := List.replicate_add i 1 false
    rw [hi, Nat.succ_mul]
    have h := (bubble j).frame (minus i) []
    have h' := ih.frame [] (minus 1)
    rw [Nat.add_comm (i*j)]
    simp only [List.nil_append,List.append_nil,List.append_assoc] at h h' ⊢
    exact h.trans h'

private theorem ferry (a b c d : ℕ) :
    Move (plus a ++ minus 4 ++ plus b ++ minus c ++ plus 4 ++ minus d)
      (plus (a+4+b) ++ minus (c+4+d)) (4*b+(4+c)*4) := by
  have h := (block 4 b).frame (plus a) (minus c ++ plus 4 ++ minus d)
  have h' := (block (4+c) 4).frame (plus a ++ plus b) (minus d)
  rw [show a+4+b = a+b+4 by omega,show c+4+d = 4+c+d by omega]
  simp only [plus,minus,List.replicate_add,List.append_assoc] at h h' ⊢
  exact h.trans h'

/-- Swap a pair of four-row blocks in two disjoint bands. Four fresh plus
bits travel from the upper band to the holes in the lower one. -/
private theorem exchange (l m r : Wall) (b c : ℕ) (hl : l.length%2 = 1)
    (hm : m.length = b+c) (hp : m.length%2 = 1) :
    Driven 0
      (l ++ (absorb false ++ absorb true) ++ m ++ (emit false ++ emit true) ++ r)
      (plus (l.length+8+b) ++ minus (c+8+r.length))
      (l ++ (absorb true ++ absorb false) ++ m ++ (emit true ++ emit false) ++ r)
      (plus (l.length+8+b) ++ minus (c+8+r.length))
      (36 + (4*b+(4+c)*4)) := by
  have s := Driven.frame (p := 0) l (m ++ (emit false ++ emit true) ++ r)
      (plus l.length) (plus b ++ minus c ++ minus 8 ++ minus r.length)
      (by simp [plus]) (by simp [emit,minus,plus,hm]; omega)
      (sink _ (by omega))
  have t := Driven.frame (p := 0) (l ++ (absorb true ++ absorb false) ++ m) r
      (plus l.length ++ plus 4 ++ minus 4 ++ plus b ++ minus c) (minus r.length)
      (by simp [absorb,minus,plus,hm]) (by simp [minus])
      (source _ (by simp [absorb]; omega))
  have h := (ferry (l.length+4) b c (4+r.length)).2 0
      (l ++ (absorb true ++ absorb false) ++ m ++ (emit true ++ emit false) ++ r)
      (by simp [emit,absorb,minus,plus,hm]; omega)
  rw [show l.length+4+4+b = l.length+8+b by omega,
    show c+4+(4+r.length) = c+8+r.length by omega] at h
  simp only [minus,plus,List.replicate_add,List.append_assoc] at s t h ⊢
  exact (s.trans t).trans h

private def blank (n : ℕ) : Wall := List.replicate n (false,false)

private def device (m : ℕ) (w : List Bool) : Wall :=
  blank 1 ++ w.flatMap absorb ++ blank (2*m+1) ++ w.flatMap emit

private def face (m : ℕ) (w : List Bool) : Face :=
  plus (1+4*w.length) ++ minus (2*m+1+4*w.length)

@[simp] private theorem length_absorb (w : List Bool) :
    (w.flatMap absorb).length = 4*w.length := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [absorb,ih] <;> omega

@[simp] private theorem length_emit (w : List Bool) :
    (w.flatMap emit).length = 4*w.length := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [emit,ih] <;> omega

private def Schedule (m : ℕ) (f g : List Bool) (i : ℕ) : Prop :=
  ∀ l r : List Bool, Driven 0 (device m (l++f++r)) (face m (l++f++r))
    (device m (l++g++r)) (face m (l++g++r)) (i*m)

private theorem Schedule.single (m : ℕ) : Schedule m [false,true] [true,false] 1 := by
  intro l r
  have ex := exchange (blank 1 ++ l.flatMap absorb)
    (r.flatMap absorb ++ blank (2*m+1) ++ l.flatMap emit) (r.flatMap emit)
    (4*r.length) (2*m+1+4*l.length)
    (by simp only [blank,List.length_replicate,List.length_append,length_absorb,length_emit]; omega) (by simp only [blank,List.length_replicate,List.length_append,length_absorb,length_emit]; omega) (by simp only [blank,List.length_replicate,List.length_append,length_absorb,length_emit]; omega)
  apply Driven.weaken (i := 36+(4*(4*r.length)+(4+(2*m+1+4*l.length))*4)) _ (by omega)
  simp only [device,face,List.length_append,List.length_cons,List.length_nil,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rw [show 1+4*(l.length+(0+1+1+r.length)) = (blank 1 ++ l.flatMap absorb).length+8+4*r.length
        by simp only [blank,List.length_replicate,List.length_append,length_absorb,length_emit]; omega,
      show 2*m+1+4*(l.length+(0+1+1+r.length)) =
        2*m+1+4*l.length+8+(r.flatMap emit).length by rw [length_emit]; omega]
  simpa only [List.append_assoc] using ex

private theorem Schedule.refl (m : ℕ) (f : Face) : Schedule m f f 0 := by
  intro l r
  rw [zero_mul]
  exact .refl ..

private theorem Schedule.trans {m i j : ℕ} {f g h : Face}
    (a : Schedule m f g i) (b : Schedule m g h j) : Schedule m f h (i+j) := by
  intro l r
  rw [Nat.add_mul]
  exact (a l r).trans (b l r)

private theorem Schedule.frame {m i : ℕ} {f g : Face}
    (a : Schedule m f g i) (u v : Face) : Schedule m (u++f++v) (u++g++v) i := by
  intro l r
  simpa only [List.append_assoc] using a (l++u) (v++r)

private theorem Schedule.bubble (m j : ℕ) :
    Schedule m (minus 1 ++ plus j) (plus j ++ minus 1) j := by
  induction j with
  | zero => simpa [plus] using Schedule.refl m (minus 1)
  | succ j ih =>
    have h := (Schedule.single m).frame [] (plus j)
    have h' := ih.frame (plus 1) []
    have hj : plus (j+1) = plus 1 ++ plus j := by simp [plus,List.replicate_succ]
    rw [hj, Nat.add_comm j 1]
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using
      Schedule.trans (f := [] ++ (minus 1 ++ plus 1) ++ plus j) h
        (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using h')

private theorem Schedule.block (m i j : ℕ) :
    Schedule m (minus i ++ plus j) (plus j ++ minus i) (i*j) := by
  induction i with
  | zero => simpa [minus] using Schedule.refl m (plus j)
  | succ i ih =>
    have hi : minus (i+1) = minus i ++ minus 1 := List.replicate_add i 1 false
    rw [hi, Nat.succ_mul]
    have h := (Schedule.bubble m j).frame (minus i) []
    have h' := ih.frame [] (minus 1)
    rw [Nat.add_comm (i*j)]
    simp only [List.nil_append,List.append_nil,List.append_assoc] at h h' ⊢
    exact h.trans h'

/-- Even when all entries have the same parity and all three columns
retain their paint, the driven model admits cubically many requests. -/
theorem cubic_requests (m : ℕ) :
    ∃ (w w' : Wall) (f : Face), w.length = 18*m+2 ∧ w'.length = 18*m+2 ∧
      f.length = 18*m+2 ∧ Driven 0 w f w' f (m^3) := by
  have h := Schedule.block m m m [] []
  simp only [List.append_nil,List.nil_append] at h
  have d (w : List Bool) (hw : w.length = m+m) : (device m w).length = 18*m+2 := by
    simp only [device,blank,List.length_replicate,List.length_append,length_emit,length_absorb,hw]
    omega
  refine ⟨_,_,face m (minus m ++ plus m),d (minus m ++ plus m) (by simp [minus,plus]),
    d (plus m ++ minus m) (by simp [minus,plus]),?_,?_⟩
  · exact (show (face m (minus m ++ plus m)).length = 18*m+2 by
      simp [face,minus,plus]; omega)
  · have eq : face m (plus m ++ minus m) = face m (minus m ++ plus m) := by
      simp [face,minus,plus]
    rw [eq,show m*m*m = m^3 by ring] at h
    exact h

/-- There is no uniform quadratic upper bound on the number of requests in
this relaxation. The third-column seam cannot be controlled in isolation
by this method. -/
theorem no_quadratic :
    ¬ ∃ C : ℕ, ∀ (w w' : Wall) (f : Face) (n : ℕ), w.length = f.length →
      Driven 0 w f w' f n → n ≤ C * f.length^2 := by
  rintro ⟨C,bound⟩
  let m := 400*C+1
  obtain ⟨w,w',f,hw,_,hf,h⟩ := cubic_requests m
  have ub := bound w w' f _ (hw.trans hf.symm) h
  have hp : 0 < m := by unfold m; omega
  have sm : f.length ≤ 20*m := by omega
  have bad : m^3 < m^3 := calc
    m^3 ≤ C * f.length^2 := ub
    _ ≤ C * (20*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm 2)
    _ = (400*C)*m^2 := by ring
    _ < m*m^2 := Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (pow_pos hp _)
    _ = m^3 := by ring
  exact (lt_irrefl _) bad

/- The derivation system above is only a convenience. The next lemmas
erase all framing, yielding one executable list for the entire strip. -/
private theorem pad_read {α : Type} (a b c : List α) (i : ℕ) (h : i < b.length) :
    (a++b++c)[a.length+i]? = b[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

private theorem pad_set {α : Type} (a b c : List α) (i : ℕ) (v : α) (h : i < b.length) :
    (a++b++c).set (a.length+i) v = a++b.set i v++c := by
  rw [List.append_assoc, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_left _ _ h,List.append_assoc]

private theorem pad_visit {w : Wall} {f : Face} {x y : ℕ} {s : Bool}
    (l r : Wall) (u v : Face) (hl : l.length = u.length)
    (hit : readAt w f x y = some s) :
    readAt (l++w++r) (u++f++v) x (l.length+y) = some s ∧
    setAt (l++w++r) (u++f++v) x (l.length+y) (!s) =
      ((l++(setAt w f x y (!s)).1++r), (u++(setAt w f x y (!s)).2++v)) := by
  by_cases h : x == 2
  · simp only [readAt,setAt,h,↓reduceIte] at hit ⊢
    have hy := (List.getElem?_eq_some_iff.mp hit).choose
    rw [hl,pad_read u f v y hy,pad_set u f v _ _ hy,hit]
    exact ⟨rfl,rfl⟩
  · simp only [readAt,setAt,h,↓reduceIte] at hit ⊢
    have hy : y < w.length := by
      by_contra! he
      rw [List.getElem?_eq_none_iff.mpr he] at hit
      cases hit
    rw [pad_read l w r y hy,pad_set l w r _ _ hy]
    exact ⟨hit,rfl⟩

private theorem pad_run (l r : Wall) (u v : Face) (hl : l.length = u.length)
    {k x y : ℕ} {w w' : Wall} {f f' : Face} {east : Bool}
    (h : localRun k w f x y east = some (w',f')) :
    localRun k (l++w++r) (u++f++v) x (l.length+y) east =
      some (l++w'++r,u++f'++v) := by
  induction k generalizing x y w f east with
  | zero => simp [localRun] at h
  | succ k ih =>
    rw [localRun] at h ⊢
    cases ha : readAt w f x y with
    | none => simp [ha] at h
    | some a =>
      obtain ⟨ra,sa⟩ := pad_visit l r u v hl ha
      simp only [ha,ra,bind,Option.bind,sa] at h ⊢
      let n := east == a
      let z := if n then y+1 else y-1
      let w₁ := (setAt w f x y (!a)).1
      let f₁ := (setAt w f x y (!a)).2
      have good : ¬ ((!n && y == 0) = true) := by
        intro bad
        rw [if_pos bad] at h
        contradiction
      have good' : ¬ ((!n && l.length+y == 0) = true) := by
        cases hn : n <;> simp [hn] at good ⊢
        omega
      have hz : (if n then l.length+y+1 else l.length+y-1) = l.length+z := by
        cases hn : n <;> simp [z,hn] at good ⊢ <;> omega
      rw [if_neg good] at h
      rw [if_neg good',hz]
      cases hb : readAt w₁ f₁ x z with
      | none => rw [hb] at h; contradiction
      | some b =>
        obtain ⟨rb,sb⟩ := pad_visit l r u v hl hb
        rw [hb] at h
        rw [rb]
        simp only [Option.bind] at h ⊢
        rw [sb]
        split at h
        · rename_i hreturn
          rw [if_pos hreturn]
          injection h with pair
          injection pair with hw hf
          rw [← hw, ← hf]
        · rename_i hnext
          rw [if_neg hnext]
          split at h
          · contradiction
          · rename_i goodExit
            rw [if_neg goodExit]
            exact ih h

private theorem pad_requests (l r : Wall) (u v : Face) (hl : l.length = u.length)
    {ys : List ℕ} {p : ℕ} {w w' : Wall} {f f' : Face}
    (h : requests ((p+l.length)%2) ys w f = some (w',f')) :
    requests (p%2) (ys.map (l.length+·)) (l++w++r) (u++f++v) =
       some (l++w'++r,u++f'++v) := by
  induction ys generalizing w f with
  | nil =>
    simp [requests] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons y ys ih =>
    simp only [requests,List.map_cons] at h ⊢
    split at h
    · contradiction
    · rename_i even
      rw [if_neg (by simp at even ⊢; omega)]
      cases hn : localRun 11 w f 2 y false with
      | none => rw [hn] at h; contradiction
      | some q =>
        obtain ⟨a,b⟩ := q
        rw [hn] at h
        rw [pad_run l r u v hl hn]
        exact ih (w := a) (f := b) h

private theorem append_requests {xs ys : List ℕ} {p : ℕ} {w w' a : Wall} {f f' b : Face}
    (hx : requests p xs w f = some (a,b)) (hy : requests p ys a b = some (w',f')) :
    requests p (xs++ys) w f = some (w',f') := by
  induction xs generalizing w f with
  | nil =>
    simp [requests] at hx
    obtain ⟨rfl,rfl⟩ := hx
    exact hy
  | cons x xs ih =>
    simp only [requests,List.cons_append] at hx ⊢
    split at hx
    · contradiction
    · rename_i even
      rw [if_neg even]
      cases hn : localRun 11 w f 2 x false with
      | none => rw [hn] at hx; contradiction
      | some q =>
        obtain ⟨a,b⟩ := q
        rw [hn] at hx
        exact ih (w := a) (f := b) hx

theorem Driven.execute {p w f w' f' n} (h : Driven p w f w' f' n) :
    ∃ ys : List ℕ, n ≤ ys.length ∧ requests (p%2) ys w f = some (w',f') := by
  induction h with
  | refl => exact ⟨[],Nat.zero_le _,rfl⟩
  | checked ys _ e => exact ⟨ys,le_rfl,e⟩
  | trans _ _ ih jh =>
    obtain ⟨xs,hx,h⟩ := ih
    obtain ⟨ys,hy,g⟩ := jh
    exact ⟨xs++ys,by rw [List.length_append]; omega,append_requests h g⟩
  | frame l r u v hl _ _ ih =>
    obtain ⟨ys,hy,g⟩ := ih
    exact ⟨ys.map (l.length+·),by rw [List.length_map]; exact hy,pad_requests l r u v hl g⟩
  | weaken _ h ih =>
    obtain ⟨ys,hy,g⟩ := ih
    exact ⟨ys,h.trans hy,g⟩

/-- The same family, stated directly in terms of the executable checker.
Each request runs to completion in at most eleven pairs of ant steps. -/
theorem cubic_trace (m : ℕ) :
    ∃ (w w' : Wall) (f : Face) (ys : List ℕ), w.length = 18*m+2 ∧ w'.length = 18*m+2 ∧
      f.length = 18*m+2 ∧ m^3 ≤ ys.length ∧ requests 0 ys w f = some (w',f) := by
  obtain ⟨w,w',f,hw,hw',hf,h⟩ := cubic_requests m
  obtain ⟨ys,hy,done⟩ := h.execute
  exact ⟨w,w',f,ys,hw,hw',hf,hy,done⟩

/-- Even the executable request checker with bounded fuel per excursion
admits no uniform quadratic bound. -/
theorem no_quadratic_trace :
    ¬ ∃ C : ℕ, ∀ (w w' : Wall) (f : Face) (ys : List ℕ), w.length = f.length →
      requests 0 ys w f = some (w',f) → ys.length ≤ C * f.length^2 := by
  rintro ⟨C,h⟩
  apply no_quadratic
  refine ⟨C,fun w w' f n len run => ?_⟩
  obtain ⟨ys,le,e⟩ := run.execute
  exact le.trans (h w w' f ys len e)

end Langton.PairDriven
