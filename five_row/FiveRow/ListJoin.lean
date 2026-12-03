import FiveRow.Grid
import FiveRow.Segments
import FiveRow.Chronology

namespace FiveRow

private def vacant : Col := (0,[])
private def colAt (l : List Col) (i : ℤ) : Col :=
  if i < 0 then vacant else l[i.toNat]?.getD vacant

private theorem colAt_off {l : List Col} {i : ℤ} (h : i < 0 ∨ l.length ≤ i) :
    colAt l i = vacant := by
  rcases h with h|h
  · simp [colAt,h]
  · have hn : ¬ i < 0 := by omega
    simp [colAt,hn,List.getElem?_eq_none (by omega : l.length ≤ i.toNat)]

private theorem colAt_mem {l : List Col} {i : ℤ} (h : 0 ≤ i) (h' : i < l.length) :
    colAt l i ∈ l := by
  simp only [colAt, if_neg (by omega : ¬ i < 0),
    List.getElem?_eq_getElem (by omega : i.toNat < l.length), Option.getD_some]
  exact List.getElem_mem _

private theorem colAt_app (l r : List Col) (i : ℤ) :
    colAt (l++r) i = if i < l.length then colAt l i else colAt r (i-l.length) := by
  by_cases hn : i < 0
  · simp [colAt, hn, show i < l.length by omega]
  by_cases hl : i < l.length
  · simp [colAt, hn, hl, List.getElem?_append_left (by omega : i.toNat < l.length)]
  · have nn : ¬ i - l.length < 0 := by omega
    have ar : (i - l.length).toNat = i.toNat - l.length := by omega
    simp [colAt, hn, hl, nn, List.getElem?_append_right (by omega : l.length ≤ i.toNat), ar]

private theorem Segment.positive {l : List Col} {a b : Col} (s : Segment l a b) :
    0 < l.length := by
  have h := s.head
  cases l <;> simp_all

private theorem Segment.atFirst {l : List Col} {a b : Col} (s : Segment l a b) :
    colAt l 0 = a := by simp [colAt, ← List.head?_eq_getElem?, s.head]

private theorem Segment.atLast {l : List Col} {a b : Col} (s : Segment l a b) :
    colAt l (l.length-1) = b := by
  have hp := s.positive
  have hh : ((l.length : ℤ)-1).toNat = l.length-1 := by omega
  simp [colAt, show ¬(l.length : ℤ)-1<0 by omega, hh, ← List.getLast?_eq_getElem?, s.tail]

private theorem Segment.atLink {l : List Col} {a b : Col} (s : Segment l a b) (i : ℤ)
    (h₁ : 0 ≤ i) (h₂ : i+1 < l.length) : Link (colAt l i) (colAt l (i+1)) := by
  have eq : (i+1).toNat = i.toNat + 1 := by omega
  have h := List.chain'_iff_get.mp s.chain i.toNat (by omega)
  simpa [colAt, show ¬i<0 by omega, show ¬i+1<0 by omega, eq,
    List.getElem?_eq_getElem (by omega : i.toNat < l.length),
    List.getElem?_eq_getElem (by omega : i.toNat+1 < l.length)] using h

private theorem cuts {W E : List Col} {a b c d : Col} (sw : Segment W a b) (se : Segment E c d)
    (left : leftEdge (records a) = []) (right : rightEdge (records d) = [])
    (center : 1 :: rightEdge (records b) = leftEdge (records c)) (i : ℤ) :
    (if i+1 = W.length then 1 :: rightEdge (records (colAt (W++E) i))
     else rightEdge (records (colAt (W++E) i))) = leftEdge (records (colAt (W++E) (i+1))) := by
  have w := sw.positive
  have e := se.positive
  rw [colAt_app, colAt_app]
  by_cases far : i < -1
  · simp [show i+1 ≠ (W.length:ℤ) by omega, show i < W.length by omega,
      show i+1 < W.length by omega, colAt_off (l:=W) (Or.inl (by omega : i<0)),
      colAt_off (l:=W) (Or.inl (by omega : i+1<0))]
    rfl
  by_cases border : i = -1
  · subst i
    simp [show (-1:ℤ)<W.length by omega, show (0:ℤ)<W.length by omega,
      show (0:ℤ) ≠ W.length by omega, colAt_off (l:=W) (Or.inl (by decide : (-1:ℤ)<0)), sw.atFirst, left,w]
    rfl
  by_cases interior : i+1 < W.length
  · simpa [show i+1 ≠ (W.length:ℤ) by omega, show i < W.length by omega, interior] using
      sw.atLink i (by omega) interior
  by_cases central : i+1 = W.length
  · simp [central, show i<W.length by omega, show i=(W.length:ℤ)-1 by omega, sw.atLast,
      se.atFirst, center]
  have east₁ : ¬ i < W.length := by omega
  have east₂ : ¬ i+1 < W.length := by omega
  simp only [if_neg central, if_neg east₁, if_neg east₂]
  let j := i - W.length
  have eq : i+1-W.length = j+1 := by dsimp [j]; omega
  rw [eq]
  change rightEdge (records (colAt E j)) = leftEdge (records (colAt E (j+1)))
  by_cases inside : j+1<E.length
  · exact se.atLink j (by dsimp [j]; omega) inside
  have outer : colAt E (j+1) = vacant := colAt_off (Or.inr (by omega))
  rw [outer]
  change rightEdge (records (colAt E j)) = []
  by_cases border' : j+1=E.length
  · rw [show j=(E.length:ℤ)-1 by omega, se.atLast, right]
  · rw [colAt_off (Or.inr (by omega : E.length ≤ j))]
    rfl

private theorem mask_eq (l : List Col) (i : ℤ) :
    colMask (l.map Prod.fst) i = (colAt l i).1 := by
  by_cases neg : i<0
  · simp [colMask,colAt,neg,vacant]
  · simp only [colMask,colAt,if_neg neg,List.getElem?_map]
    cases l[i.toNat]? <;> rfl

private theorem replay_len (mask : ℕ) (w : List ℕ) : (replay mask w).2.length = w.length := by
  induction w generalizing mask with
  | nil => rfl
  | cons d ds ih => simp [replay, ih]

private theorem rec_weight (c : Col) : (records c).length = weight c := by
  exact (replay_len _ _).trans (weight_eq_word_length c).symm

private theorem sum_at (l : List Col) :
    ∑ k ∈ Finset.range l.length, weight (colAt l k) = visits l := by
  induction l with
  | nil => simp [visits]
  | cons a l ih =>
    simp only [List.length_cons, Finset.sum_range_succ', Nat.cast_zero, visits]
    have hs (k : ℕ) : colAt (a::l) ((k+1:ℕ):ℤ) = colAt l k := by simp [colAt,show ¬(↑k:ℤ) < 0 by omega, show ¬(↑k:ℤ)+1 < 0 by omega]
    simpa [hs, colAt, Nat.add_comm] using congrArg (fun n => n + weight a) ih

private theorem budget_at (l : List Col) :
    budget (rectRegion l.length) (fun i => records (colAt l i)) = visits l := by
  unfold budget rectRegion
  rw [Finset.sum_image]
  · simpa only [rec_weight] using sum_at l
  · intro i hi j hj h; omega

private theorem vacant_order (b : Bool) (e : Option Bool) : LocalOrder vacant b e := by
  constructor
  · trivial
  · intro t ts h; contradiction
  · intro ts t h
    change [] = ts ++ [t] at h
    simp at h

private def lastDirection (i g : ℤ) : Option Bool :=
  if i < g then some true else if g < i then some false else none

private theorem orderAt {W P S : List Col} {z : Col}
    (ow : ∀ c ∈ W, LocalOrder c false (some true))
    (op : ∀ c ∈ P, LocalOrder c true (some true))
    (oz : LocalOrder z true none)
    (os : ∀ c ∈ S, LocalOrder c true (some false)) (i : ℤ) :
    LocalOrder (colAt (W ++ (P ++ z::S)) i) (decide (W.length ≤ i))
      (lastDirection i (W.length + P.length)) := by
  have app := colAt_app W (P++z::S) i
  let j := i - W.length
  have app' := colAt_app P (z::S) j
  by_cases neg : i<0
  · rw [colAt_off (Or.inl neg)]; apply vacant_order
  by_cases west : i<W.length
  · rw [app,if_pos west]
    simpa [show ¬ (W.length:ℤ) ≤ i by omega,lastDirection,
      show i < (W.length:ℤ)+P.length by omega] using ow _ (colAt_mem (by omega) west)
  have jp : 0 ≤ j := by dsimp [j]; omega
  rw [app,if_neg west]
  change LocalOrder (colAt (P++z::S) j) _ _
  rw [app']
  by_cases early : j<P.length
  · rw [if_pos early]
    have lt : i < (W.length:ℤ)+P.length := by dsimp [j] at early; omega
    simpa [show (W.length:ℤ) ≤ i by omega,lastDirection,lt] using op _ (colAt_mem jp early)
  rw [if_neg early]
  by_cases mid : j=P.length
  · have eq : i = (W.length:ℤ)+P.length := by dsimp [j] at mid; omega
    simpa [eq,mid, colAt, lastDirection] using oz
  let k := j - P.length - 1
  have full : i > (W.length:ℤ)+P.length := by dsimp [j] at early mid; omega
  have kp : 0≤k := by dsimp [k]; omega
  have shift : colAt (z::S) (j-P.length) = colAt S k := by
    change colAt ([z]++S) _ = _
    rw [colAt_app]; simp [k, show ¬j-(P.length:ℤ)<1 by omega]
  rw [shift]
  by_cases limit : k<S.length
  · simpa [show (W.length:ℤ) ≤ i by omega,lastDirection,show ¬i<(W.length:ℤ)+P.length by omega,full]
      using os _ (colAt_mem kp limit)
  · rw [colAt_off (Or.inr (by omega : S.length ≤ k))]; apply vacant_order

private theorem ends_of_last {i g : ℤ} {z : Tx}
    (h : z.output.map (fun d => decide (d < 5)) = lastDirection i g) : EndsToward i g z := by
  cases out : z.output with
  | none => simp_all [EndsToward,lastDirection]; split_ifs at h; simp_all
  | some d =>
    simp only [out,Option.map_some] at h
    unfold lastDirection at h
    split_ifs at h <;> simp_all [EndsToward] <;> omega

/-- Join a board listed west to east. The start cut follows W; the vertical exit
column follows the prefix P of the east half. All times count ordinary updates. -/
theorem listJoin {W P S : List Col} {z a b c d : Col} {fd : ℕ}
    (sw : Segment W a b) (se : Segment (P ++ z :: S) c d)
    (left : leftEdge (records a) = []) (right : rightEdge (records d) = [])
    (center : 1 :: rightEdge (records b) = leftEdge (records c))
    (start : ∃ u us, records c = u::us ∧ u.input=1)
    (last : ∀ p v, records z = p++[v] → v.input=fd)
    (ow : ∀ col ∈ W, LocalOrder col false (some true))
    (op : ∀ col ∈ P, LocalOrder col true (some true))
    (oz : LocalOrder z true none)
    (os : ∀ col ∈ S, LocalOrder col true (some false)) :
    let l := W ++ (P ++ z::S)
    ColumnRun (rectRegion l.length) ((W.length:ℤ)+P.length) fd
      (colMask (l.map Prod.fst)) W.length 1 (2 * visits l - 1) := by
  let l := W ++ (P ++ z::S)
  let R : Histories := fun i => records (colAt l i)
  let g : ℤ := W.length + P.length
  let x : ℤ := W.length
  have sx : colAt l x = c := by
    simpa [l,x,colAt_app] using se.atFirst
  have sg : colAt l g = z := by
    change colAt (W ++ (P ++ z::S)) ((W.length:ℤ)+P.length) = z
    rw [colAt_app, if_neg (by omega), add_sub_cancel_left, colAt_app, if_neg (lt_irrefl _), sub_self]
    rfl
  obtain ⟨u,us,hu,hd⟩ := start
  have head : R x = u::us := by simp [R,sx,hu]
  have loc (i : ℤ) : LocalOrder (colAt l i) (decide (x ≤ i)) (lastDirection i g) :=
    orderAt ow op oz os i
  have cur : Cursor R x g := by
    constructor
    · apply balanced_of_edges head (by omega)
      intro i
      simpa only [hd] using cuts sw se left right center i
    · intro i; exact (loc i).ordered
    · intro i t ts ht
      have hf := (loc i).first t ts ht
      by_cases h : i < x <;> simp_all; omega
    · intro i p t ht; exact ends_of_last ((loc i).last p t ht)
  have leg (i : ℤ) : Legal (colMask (l.map Prod.fst) i) (R i) := by
    rw [mask_eq]; apply replay_legal
  have sup (i : ℤ) (hi : i ∉ rectRegion l.length) : R i = [] := by
    rw [mem_rectRegion] at hi
    have off : i<0 ∨ l.length ≤ i := by omega
    simp only [R,colAt_off off]; rfl
  have terminal (p : List Tx) (v : Tx) (h : R g = p++[v]) : v.input=fd :=
    last p v (by simpa [R,sg] using h)
  have run := join cur head terminal leg sup
  rw [hd] at run
  simpa only [R,budget_at] using run

end FiveRow
