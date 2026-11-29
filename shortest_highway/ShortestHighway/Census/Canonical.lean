import ShortestHighway.OracleRows
import ShortestHighway.CenteredTrace

namespace Highway.Crossing.Prefix.Rows

abbrev Key := List Cell

def Realizes (key : Key) (B : Pos → Bool) : Prop :=
  ∃ r : Assignment, Uniform 0 r ∧ r 0 = 0 ∧ ink r key = B

private structure Group where
  id : Nat
  offset : Int
  pixels : List Pos

private def flipPixel (p : Pos) (xs : List Pos) :=
  if xs.contains p then xs.erase p else p::xs

private def insertCell (q : Cell) : List Group → List Group
  | [] => [⟨q.id,0,[(q.x,q.y)]⟩]
  | g::gs => if g.id = q.id then {g with pixels := flipPixel (q.x,q.y-g.offset) g.pixels}::gs
             else g::insertCell q gs

private def groupCells : List Cell → List Group
  | [] => []
  | q::qs => insertCell q (groupCells qs)

/-- Remove an even common y-offset and sort each finite bitmap. -/
private def posLe (a b : Pos) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

private def seqLe : List Pos → List Pos → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps,q::qs => if p=q then seqLe ps qs else posLe p q

private def lower (ps : List Pos) : Int :=
  match ps with
    | [] => 0
    | p::ps => ps.foldl (fun m q => min m q.2) p.2

private def normalize (g : Group) : Group :=
  let lo := lower g.pixels
  let dy := lo-lo%2
  ⟨g.id, g.offset+dy, ((g.pixels.map fun p => (p.1,p.2-dy)).mergeSort posLe)⟩

private def groups (xs : List Cell) : List Group :=
  (((groupCells xs).filter (fun g => !g.pixels.isEmpty)).map normalize).mergeSort
    (fun g h => seqLe g.pixels h.pixels)

private def tagged (id : Nat) (p : Pos) : Cell := ⟨p.1,id,p.2⟩

private def emit (n : Nat) : List Group → Key
  | [] => []
  | g::gs => g.pixels.map (tagged n) ++ emit (n+1) gs

/-- Independent even row origins are numbered from one. Origin zero remains
    available for the next inlet. Equal bitmaps retain their multiplicity. -/
def canon (xs : List Cell) : Key := emit 1 (groups xs)

@[simp] theorem canon_nil : canon [] = [] := by simp [canon,groups,groupCells,emit]

theorem empty_realizes : Realizes [] (fun _ => false) :=
  ⟨fun _ => 0,by intro i; rfl,rfl,rfl⟩

private def pix (ys : List Pos) (row : Int) (p : Pos) : Bool :=
  decide (ys.count (p.1,p.2-row) % 2 = 1)

private def paints (r : Assignment) : List Group → Pos → Bool
  | [],_ => false
  | g::gs,p => pix g.pixels (r g.id + g.offset) p ^^ paints r gs p

private theorem flip_pix (q : Pos) (xs : List Pos) (row : Int) (p : Pos) :
    pix (flipPixel q xs) row p =
      (decide (q=(p.1,p.2-row)) ^^ pix xs row p) := by
  unfold flipPixel pix
  by_cases he : q=(p.1,p.2-row)
  · subst q
    by_cases h : (p.1,p.2-row) ∈ xs
    · have hc := List.count_pos_iff.mpr h
      simp [h]
      apply Bool.eq_iff_iff.mpr
      simp; omega
    · simp [h,List.count_eq_zero.mpr h]
  · simp [he]
    split
    · rw [List.count_erase_of_ne (Ne.symm he)]
    · simp [he]

private theorem swap_xor (a b c : Bool) : (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem insert_paints (r : Assignment) (q : Cell) (gs : List Group) (p : Pos) :
    paints r (insertCell q gs) p = (decide (q.val r=p) ^^ paints r gs p) := by
  induction gs with
  | nil =>
    have he : ((q.x,q.y):Pos)=(p.1,p.2-r q.id) ↔ q.val r=p := by simp [Cell.val,Prod.ext_iff]; omega
    by_cases eq : q.val r=p
    · simp [insertCell,paints,pix,he.mpr eq,eq]
    · have ne := fun h => eq (he.mp h)
      have hn : ¬(q.x=p.1 ∧ q.y=p.2-r q.id) := fun h => ne (Prod.ext h.1 h.2)
      simp [insertCell,paints,pix,hn,eq]
  | cons g gs ih =>
    by_cases h : g.id=q.id
    · simp only [insertCell,h,ite_true,paints,flip_pix,Bool.xor_assoc]
      have pair : ((q.x,q.y-g.offset):Pos)=(p.1,p.2-(r q.id+g.offset)) ↔ q.val r = p := by
        simp [Cell.val,Prod.ext_iff]; omega
      simp [pair]
    · simp only [insertCell,h,ite_false,paints,ih]
      exact swap_xor ..

private theorem group_sound (r : Assignment) (xs : List Cell) (p : Pos) :
    paints r (groupCells xs) p = ink r xs p := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [groupCells,insert_paints,ih,ink]
    split <;> simp_all

private theorem count_shift (xs : List Pos) (dy : Int) (p : Pos) :
    ((xs.map fun q => (q.1,q.2-dy)).count (p.1,p.2-dy)) = xs.count p := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons,List.count_cons,ih]
    have he : ((q.1,q.2-dy):Pos)=(p.1,p.2-dy) ↔ q=p := by simp [Prod.ext_iff]
    by_cases h : q=p <;> simp_all

private theorem norm_pix (g : Group) (r : Assignment) (p : Pos) :
    pix (normalize g).pixels (r (normalize g).id + (normalize g).offset) p =
      pix g.pixels (r g.id+g.offset) p := by
  unfold normalize
  dsimp only
  unfold pix
  rw [(List.mergeSort_perm _ _).count_eq]
  generalize lower g.pixels = lo
  have he : p.2-(r g.id+(g.offset+(lo-lo%2))) = (p.2-(r g.id+g.offset))-(lo-lo%2) := by omega
  rw [he,count_shift _ _ (p.1,p.2-(r g.id+g.offset))]

private theorem perm_paints {gs hs : List Group} (perm : gs.Perm hs) (r : Assignment) (p : Pos) :
    paints r gs p = paints r hs p := by
  induction perm with
  | nil => rfl
  | cons g _ ih => simp [paints,ih]
  | swap => simp only [paints]; exact swap_xor ..
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem norm_paints (gs : List Group) (p : Pos) (r : Assignment) :
    paints r ((gs.filter (fun g => !g.pixels.isEmpty)).map normalize) p = paints r gs p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases e : g.pixels with
    | nil => simp [e,paints,pix,ih]
    | cons a as => simp [e,paints,norm_pix,ih]

private theorem emit_ids {n : Nat} {gs : List Group} {c : Cell} (h : c ∈ emit n gs) : n ≤ c.id := by
  induction gs generalizing n with
  | nil => simp [emit] at h
  | cons g gs ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact Nat.le_refl _
    · specialize ih h; omega

theorem canon_well (xs : List Cell) (q : Cell) (hq : q ∈ canon xs) : q.id ≠ 0 := by
  have h := emit_ids (n:=1) (gs:=groups xs) hq; omega

private theorem ink_agree {r r' : Assignment} {xs : List Cell}
    (hr : ∀ q ∈ xs, r q.id = r' q.id) (p : Pos) : ink r xs p = ink r' xs p := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [ink,Cell.val,hr q (by simp),ih (fun c h => hr c (by simp [h]))]
    rfl

private theorem ink_append (r : Assignment) (xs ys : List Cell) (p : Pos) :
    ink r (xs++ys) p = (ink r xs p ^^ ink r ys p) := by
  induction xs with
  | nil => simp [ink]
  | cons q qs ih =>
    simp only [List.cons_append,ink,ih]
    split <;> simp_all

private theorem tag_ink (r : Assignment) (n : Nat) (ps : List Pos) (p : Pos) :
    ink r (ps.map (tagged n)) p = pix ps (r n) p := by
  induction ps with
  | nil => simp [pix,ink]
  | cons q ps ih =>
    have he : (tagged n q).val r=p ↔ q=(p.1,p.2-r n) := by
      simp [Cell.val,tagged,Prod.ext_iff]; omega
    simp only [List.map_cons,ink,he,ih,pix,List.count_cons]
    by_cases eq : q=(p.1,p.2-r n) <;> simp_all
    apply Bool.eq_iff_iff.mpr
    simp; omega

private def env (r : Assignment) (n : Nat) : List Group → Assignment
  | [],_ => 0
  | g::gs,i => if i=n then r g.id + g.offset else env r (n+1) gs i

private theorem emit_sound (r : Assignment) (n : Nat) (gs : List Group) (p : Pos) :
    ink (env r n gs) (emit n gs) p = paints r gs p := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih =>
    rw [emit,ink_append,tag_ink]
    have hr (q : Cell) (hq : q ∈ emit (n+1) gs) :
        env r n (g::gs) q.id = env r (n+1) gs q.id := by
      have h := emit_ids hq
      simp [env,show q.id ≠ n by omega]
    rw [ink_agree hr, ih]
    simp [env,paints]

private theorem group_even (xs) : ∀ g ∈ groupCells xs, g.offset%2=0 := by
  have ins (q : Cell) (gs : List Group) (h : ∀ g ∈ gs, g.offset%2=0) :
      ∀ g ∈ insertCell q gs, g.offset%2=0 := by
    induction gs with
    | nil => simp [insertCell]
    | cons g gs ih =>
      simp only [insertCell]; split
      · intro t ht; rcases List.mem_cons.mp ht with rfl|mem
        · exact h g (by simp)
        · exact h _ (by simp [mem])
      · intro t ht; rcases List.mem_cons.mp ht with rfl|mem
        · exact h _ (by simp)
        · exact ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) _ mem
  induction xs with
  | nil => simp [groupCells]
  | cons q qs ih => exact ins q _ ih

private theorem norm_even (g : Group) (h : g.offset%2=0) : (normalize g).offset%2=0 := by
  unfold normalize; dsimp only; omega

private theorem env_zero (r : Assignment) {n i : Nat} (lt : i<n) (gs : List Group) :
    env r n gs i = 0 := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [env,show i ≠ n by omega, ih (by omega : i<n+1)]

private theorem env_even (r : Assignment) (hu : Uniform 0 r) (n : Nat) (gs : List Group)
    (h : ∀ g ∈ gs, g.offset%2=0) : Uniform 0 (env r n gs) := by
  intro i
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih =>
    by_cases e : i=n
    · simp only [env,e,ite_true]
      have := hu g.id; have := h g (by simp); omega
    · simp only [env,e,ite_false]
      exact ih _ (fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem canon_sound (xs : List Cell) (r : Assignment) (hu : Uniform 0 r) :
    Realizes (canon xs) (ink r xs) := by
  refine ⟨env r 1 (groups xs), env_even r hu 1 _ ?_, env_zero r (by decide : 0<1) _, ?_⟩
  · intro g hg
    unfold groups at hg
    have hm := (List.mergeSort_perm _ _).mem_iff.mp hg
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact norm_even q (group_even xs q (List.mem_filter.mp hq).1)
  · funext p
    rw [canon,emit_sound]
    unfold groups
    rw [perm_paints (List.mergeSort_perm _ _),norm_paints,group_sound]

theorem realizes_shift {xs B} (real : Realizes (canon xs) B) {y : Int} (hy : y%2=0) :
    Realizes (canon xs) (Crossing.rowShift y B) := by
  obtain ⟨r,hu,_,rfl⟩ := real
  let f := fun i => if i=0 then 0 else r i-y
  refine ⟨f,?_,by simp [f],?_⟩
  · intro i; by_cases e : i=0 <;> simp [f,e]; have := hu i; omega
  · funext p
    change ink f _ p = ink r _ (p.1,p.2+y)
    have same (ys : List Cell) (h : ∀ q ∈ ys, q.id ≠ 0) :
        ink f ys p = ink r ys (p.1,p.2+y) := by
      induction ys with
      | nil => rfl
      | cons q qs ih =>
        have he := h q (by simp)
        have test : q.val f=p ↔ q.val r=(p.1,p.2+y) := by simp [Cell.val,f,he,Prod.ext_iff]; omega
        simp only [ink,test,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
    exact same _ (canon_well xs)

end Highway.Crossing.Prefix.Rows
