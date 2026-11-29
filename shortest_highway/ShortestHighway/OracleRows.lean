import ShortestHighway.OraclePrefix

namespace Highway.Crossing.Prefix
namespace Rows

abbrev Assignment := Nat → Int

structure Cell where
  x : Int
  id : Nat
  y : Int
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Hashable

def Cell.val (q : Cell) (r : Assignment) : Pos := (q.x, r q.id + q.y)

/-- The equality tested by a contact is r[i] - r[j] = delta. -/
structure Rel where
  i : Nat
  j : Nat
  delta : Int
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Hashable

def Rel.holds (e : Rel) (r : Assignment) : Prop := r e.i - r e.j = e.delta

def Valid (forbidden : List Rel) (r : Assignment) : Prop :=
  ∀ e ∈ forbidden, ¬ e.holds r

def Uniform (parity : Int) (r : Assignment) : Prop := ∀ i, r i % 2 = parity

def liftRel (f : Nat → Nat × Int) (e : Rel) : Rel :=
  ⟨(f e.i).1, (f e.j).1, e.delta - (f e.i).2 + (f e.j).2⟩

def liftCell (f : Nat → Nat × Int) (q : Cell) : Cell :=
  ⟨q.x, (f q.id).1, (f q.id).2 + q.y⟩

def Compatible (f : Nat → Nat × Int) (r r' : Assignment) : Prop :=
  ∀ i, r' (f i).1 + (f i).2 = r i

theorem cell_compat {r r' f} (h : Compatible f r r') (q : Cell) :
    (liftCell f q).val r' = q.val r := by
  refine Prod.ext rfl ?_
  change r' (f q.id).1 + ((f q.id).2 + q.y) = r q.id + q.y
  have := h q.id; omega

theorem valid_compat {r r' f den} (h : Compatible f r r') (v : Valid den r) :
    Valid (den.map (liftRel f)) r' := by
  intro e he
  obtain ⟨orig, mem, rfl⟩ := List.mem_map.mp he
  intro bad
  apply v orig mem
  have h1 := h orig.i
  have h2 := h orig.j
  change r' (f orig.i).1 - r' (f orig.j).1 = orig.delta - (f orig.i).2 + (f orig.j).2 at bad
  unfold Rel.holds
  omega

/-- Toggle parity of the stored sites. The representation also works when
identification of two symbolic row origins produces duplicate sites. -/
def ink (r : Assignment) : List Cell → Pos → Bool
  | [], _ => false
  | a :: as, p => if a.val r = p then !(ink r as p) else ink r as p

theorem ink_compat {r r' f} (h : Compatible f r r') (xs : List Cell) :
    ink r' (xs.map (liftCell f)) = ink r xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => funext p; simp [ink, cell_compat h, ih]

inductive Answer where
  | color (b : Bool)
  | ask (e : Rel)
  deriving Repr

def test (den : List Rel) (p q : Cell) : Answer :=
  if p.x != q.x then .color false
  else if p.id = q.id then .color (decide (p.y = q.y))
  else
    let e : Rel := ⟨p.id, q.id, q.y-p.y⟩
    if e.delta % 2 != 0 || den.contains e || den.contains ⟨e.j,e.i,-e.delta⟩
      then .color false else .ask e

private theorem test_spec {den p q r parity b} (hd : Valid den r) (hu : Uniform parity r)
    (hc : test den p q = .color b) : decide (q.val r = p.val r) = b := by
  unfold test at hc
  split at hc
  · simp_all [Cell.val, Prod.ext_iff]; omega
  split at hc
  · by_cases h : p.y = q.y <;> simp_all [Cell.val, Prod.ext_iff, Ne.symm]
  dsimp only at hc
  split at hc
  · rename_i bad
    have hb : b = false := by simpa using hc.symm
    rw [hb]
    simp only [decide_eq_false_iff_not]
    intro same
    have hY := congrArg Prod.snd same
    change r q.id + q.y = r p.id + p.y at hY
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at bad
    rcases bad with (hm | mem) | mem
    · have h1 := hu p.id; have h2 := hu q.id; omega
    · apply hd _ mem; dsimp [Rel.holds]; omega
    · apply hd _ mem; dsimp [Rel.holds]; omega
  · contradiction

def read (den : List Rel) (p : Cell) : List Cell → Answer
  | [] => .color false
  | q::qs =>
    match test den p q with
    | .ask e => .ask e
    | .color b =>
      match read den p qs with
      | .ask e => .ask e
      | .color v => .color (xor b v)

theorem read_spec {den p xs r parity b} (hd : Valid den r) (hu : Uniform parity r)
    (h : read den p xs = .color b) : ink r xs (p.val r) = b := by
  induction xs generalizing b with
  | nil => simpa [read, ink] using h
  | cons q qs ih =>
    cases hc : test den p q with
    | ask e => simp [read, hc] at h
    | color hit =>
      cases hv : read den p qs with
      | ask e => simp [read, hc, hv] at h
      | color v =>
        have eq := test_spec hd hu hc
        have hi := ih hv
        simp [read, hc, hv] at h
        cases hit <;> simp_all [ink]

def moved (d : Dir) (q : Cell) : Cell :=
  match d with
  | .north => {q with y := q.y + 1}
  | .south => {q with y := q.y - 1}
  | .east => {q with x := q.x + 1}
  | .west => {q with x := q.x - 1}

theorem moved_val (d : Dir) (q : Cell) (r : Assignment) :
    (moved d q).val r = d.move (q.val r) := by
  cases d <;> apply Prod.ext <;> simp [Cell.val, moved, Dir.move] <;> omega

def shift (i : Nat) : Nat × Int := (i+1,0)

def merge (e : Rel) (i : Nat) : Nat × Int :=
  if i = e.i then (e.j,e.delta) else (i,0)

theorem merge_compat {e r} (h : Rel.holds e r) : Compatible (merge e) r r := by
  intro i; by_cases hi : i = e.i <;> simp [merge, hi]
  unfold Rel.holds at h
  omega

def impossible (den : List Rel) := den.any fun e => e.i == e.j && e.delta == 0

theorem possible {den r} (v : Valid den r) : impossible den = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨e,he,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact v e he (by simp [Rel.holds, h.1, h.2])

def toggle (q : Cell) (xs : List Cell) := if xs.contains q then xs.erase q else q::xs

private theorem ink_erase {q : Cell} {xs : List Cell} (h : q ∈ xs) (r : Assignment) (p : Pos) :
    ink r (xs.erase q) p = if q.val r = p then !(ink r xs p) else ink r xs p := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases hq : a = q
    · subst a
      by_cases e : q.val r = p <;> simp [List.erase_cons_head, ink, e]
    · have mem : q ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hq)
      rw [List.erase_cons_tail (a := q) (b := a) (by simpa using hq)]
      by_cases e : q.val r = p <;> by_cases f : a.val r = p <;> simp [ink, e, f, ih mem]

theorem ink_toggle (q : Cell) (xs : List Cell) (r : Assignment) :
    ink r (toggle q xs) = fun p => if p = q.val r then !(ink r xs p) else ink r xs p := by
  funext p
  by_cases h : q ∈ xs <;> by_cases e : q.val r = p <;>
    simp_all [toggle, ink, ink_erase, Ne.symm]

/-- A false result includes exhaustion of fuel. Only true subtrees certify. -/
def check (K : Nat) (depth : Int) : Nat → Nat → Option (Cell × Dir) → List Cell → List Rel → Bool
  | 0, _, _, _, _ => false
  | fuel+1, k, none, xs, den =>
    if k = K then true else
      check K depth fuel (k+1) (some (⟨0,0,0⟩,.east)) (xs.map (liftCell shift)) (den.map (liftRel shift))
  | fuel+1, k, some (p,d), xs, den =>
    if depth ≤ p.x then false else
    match read den p xs with
    | .color b =>
      let d' := d.turn b
      let q := moved d' p
      check K depth fuel k (if q.x < 0 then none else some (q,d')) (toggle p xs) den
    | .ask e =>
      let f := merge e
      let den' := den.map (liftRel f)
      (impossible den' || check K depth fuel k (some (liftCell f p,d)) (xs.map (liftCell f)) den') &&
        check K depth fuel k (some (p,d)) xs (e::den)

def actual (r : Assignment) : Option (Cell × Dir) → Option (Pos × Dir) :=
  Option.map fun (p,d) => (p.val r,d)

theorem check_sound {K depth fuel k pose xs den r parity}
    (h : check K depth fuel k pose xs den = true) (hd : Valid den r) (hu : Uniform parity r) :
    Safe K depth parity k (actual r pose) (ink r xs) := by
  induction fuel generalizing k pose xs den r with
  | zero => simp [check] at h
  | succ fuel ih =>
    cases pose with
    | none =>
      by_cases hk : k = K
      · subst k; exact .done
      · simp [check, hk] at h
        apply Safe.outside
        intro y hy
        let r' : Assignment := fun i => match i with | 0 => y | j+1 => r j
        have compat : Compatible shift r r' := by intro i; dsimp [shift,r']; omega
        have uniform : Uniform parity r' := by intro i; cases i with | zero => exact hy | succ i => exact hu _
        have next := ih h (valid_compat compat hd) uniform
        rw [ink_compat compat] at next
        simpa [actual, Cell.val, r'] using next
    | some pair =>
      obtain ⟨p,d⟩ := pair
      by_cases high : depth ≤ p.x
      · simp [check, high] at h
      cases hr : read den p xs with
      | color b =>
        simp only [check, high, ite_false, hr] at h
        have next := ih h hd hu
        have col := read_spec hd hu hr
        apply Safe.inside (p := p.val r) (d := d) (by change p.x < depth; omega)
        rw [ink_toggle] at next
        simp only [step, col]
        have hm := moved_val (d.turn b) p r
        by_cases he : (moved (d.turn b) p).x < 0
        · have z : ¬ 0 ≤ ((d.turn b).move (p.val r)).1 := by rw [← hm]; change ¬ 0 ≤ (moved _ p).x; omega
          simpa [actual, he, status, z] using next
        · have z : 0 ≤ ((d.turn b).move (p.val r)).1 := by rw [← hm]; change 0 ≤ (moved _ p).x; omega
          simpa [actual, he, status, z, hm] using next
      | ask e =>
        simp only [check, high, ite_false, hr, Bool.and_eq_true] at h
        by_cases yes : e.holds r
        · have compat := merge_compat yes
          have vd := valid_compat compat hd
          have nh := h.1
          rw [possible vd, Bool.false_or] at nh
          have next := ih nh vd hu
          simpa only [actual, Option.map_some, cell_compat compat, ink_compat compat] using next
        · apply ih h.2 _ hu
          intro e' he
          rcases List.mem_cons.mp he with rfl | mem
          · exact yes
          · exact hd _ mem

theorem bounded_of_check {K depth fuel} (h : check K depth fuel 0 none [] [] = true) :
    BoundedDepth K depth := by
  apply bounded_of_safe
  intro parity
  -- An out-of-range parity permits no entries at all.
  by_cases hp : parity % 2 = parity
  · exact check_sound (r := fun _ => parity) h (by simp [Valid]) (fun _ => hp)
  · apply Safe.outside
    intro y hy
    exact False.elim (hp (by rw [← hy]; omega))

end Rows
end Highway.Crossing.Prefix
