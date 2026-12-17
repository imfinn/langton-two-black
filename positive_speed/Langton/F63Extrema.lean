import Langton.Core

/-! # B91 §§3–4. Extrema of a tilted integral coordinate

On a collection of calls closed under chronological neighbors, each
extremal visit must be paired with a call outside the collection. This
uses only the local rule and the mate's site, arrival axis and sign.
The argument allows infinitely many calls in each strip.
-/

namespace Langton.F63

def height (a b : ℤ) (p : Point) : ℤ := a*p.1 + b*p.2

def horizontal : Dir → Bool
  | .east | .west => true
  | .north | .south => false

/-- Local data of a matched component. Directions are incoming headings.
No assumption on the number, order, or periodicity of roles is needed. -/
structure Calls (α : Type*) where
  pos : α → Point
  dir : α → Dir
  color : α → Bool
  prev : α → α
  next : α → α
  mate : α → α
  incoming : ∀ i, pos i = pos (prev i) + vec (dir i)
  outgoing : ∀ i, pos (next i) = pos i + vec (turn (color i) (dir i))
  mate_pos : ∀ i, pos (mate i) = pos i
  mate_axis : ∀ i, horizontal (dir (mate i)) = horizontal (dir i)
  mate_color : ∀ i, color (mate i) = !(color i)

theorem height_add (a b : ℤ) (p q : Point) :
    height a b (p+q) = height a b p + height a b q := by
  simp only [height,Prod.fst_add,Prod.snd_add,mul_add]
  abel

theorem height_neg_coeff (a b : ℤ) (p : Point) :
    height (-a) (-b) p = -height a b p := by
  simp only [height,neg_mul]
  abel

namespace Calls
variable {α : Type*} (c : Calls α) {a b : ℤ}

/-- A union of whole roles is closed in this sense. -/
def Closed (S : Set α) := ∀ i ∈ S, c.prev i ∈ S ∧ c.next i ∈ S

/-- A maximizing visit must arrive uphill and leave downhill. On the same
arrival axis there is only one sign of turn satisfying those requirements. -/
private theorem forced_turn (ha : a ≠ 0) (hb : b ≠ 0)
    (d e : Dir) (sign : Bool) (same : horizontal e = horizontal d)
    (din : 0 ≤ height a b (vec d)) (dout : height a b (vec (turn sign d)) ≤ 0)
    (ein : 0 ≤ height a b (vec e)) (eout : height a b (vec (turn (!sign) e)) ≤ 0) :
    False := by
  cases d <;> cases e <;> cases sign <;>
    simp [horizontal,height,turn,left,right,vec] at same din dout ein eout <;> omega

private theorem local_sign {S : Set α} (closed : c.Closed S) {i : α} (hi : i ∈ S)
    (top : ∀ j ∈ S, height a b (c.pos j) ≤ height a b (c.pos i)) :
    0 ≤ height a b (vec (c.dir i)) ∧
      height a b (vec (turn (c.color i) (c.dir i))) ≤ 0 := by
  obtain ⟨p,n⟩ := closed i hi
  have before := top _ p
  have after := top _ n
  rw [c.incoming i,height_add] at before
  rw [c.outgoing i,height_add] at after
  omega

/-- The extreme site has no mate in this chronologically closed set. -/
theorem max_outside (ha : a ≠ 0) (hb : b ≠ 0) {S : Set α} (closed : c.Closed S)
    {i : α} (hi : i ∈ S)
    (top : ∀ j ∈ S, height a b (c.pos j) ≤ height a b (c.pos i)) :
    c.mate i ∉ S := by
  intro inside
  obtain ⟨din,dout⟩ := c.local_sign closed hi top
  obtain ⟨ein,eout⟩ := c.local_sign (a:=a) (b:=b) closed inside
    (by rw [c.mate_pos]; exact top)
  rw [c.mate_color] at eout
  exact forced_turn ha hb _ _ _ (c.mate_axis i) din dout ein eout

theorem min_outside (ha : a ≠ 0) (hb : b ≠ 0) {S : Set α} (closed : c.Closed S)
    {i : α} (hi : i ∈ S)
    (bottom : ∀ j ∈ S, height a b (c.pos i) ≤ height a b (c.pos j)) :
    c.mate i ∉ S := by
  apply c.max_outside (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb) closed hi
  simpa only [height_neg_coeff,neg_le_neg_iff] using bottom

/-- Any upper bound already known for the set can be improved to the
upper bound on its outgoing mate endpoints alone. -/
theorem bound_above (ha : a ≠ 0) (hb : b ≠ 0) {S : Set α} (closed : c.Closed S)
    (bounded : ∃ H : ℤ, ∀ i ∈ S, height a b (c.pos i) ≤ H) {B : ℤ}
    (boundary : ∀ i ∈ S, c.mate i ∉ S → height a b (c.pos i) ≤ B) :
    ∀ i ∈ S, height a b (c.pos i) ≤ B := by
  intro i hi
  obtain ⟨H,hH⟩ := bounded
  let P (z : ℤ) := ∃ j ∈ S, height a b (c.pos j) = z
  have lim : ∀ z, P z → z ≤ H := by rintro _ ⟨j,hj,rfl⟩; exact hH j hj
  obtain ⟨_,⟨m,hm,rfl⟩,greatest⟩ :=
    Int.exists_greatest_of_bdd (P:=P) ⟨H,lim⟩ ⟨_,i,hi,rfl⟩
  have top (j) (hj : j ∈ S) := greatest _ ⟨j,hj,rfl⟩
  exact (top i hi).trans (boundary m hm (c.max_outside ha hb closed hm top))

theorem bound_below (ha : a ≠ 0) (hb : b ≠ 0) {S : Set α} (closed : c.Closed S)
    (bounded : ∃ H : ℤ, ∀ i ∈ S, H ≤ height a b (c.pos i)) {B : ℤ}
    (boundary : ∀ i ∈ S, c.mate i ∉ S → B ≤ height a b (c.pos i)) :
    ∀ i ∈ S, B ≤ height a b (c.pos i) := by
  obtain ⟨H,hH⟩ := bounded
  have h := c.bound_above (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb) closed
    ⟨-H,by simpa only [height_neg_coeff,neg_le_neg_iff] using hH⟩ (B := -B)
    (by simpa only [height_neg_coeff,neg_le_neg_iff] using boundary)
  simpa only [height_neg_coeff,neg_le_neg_iff] using h

theorem no_global_bound [Nonempty α] (ha : a ≠ 0) (hb : b ≠ 0)
    (bounded : ∃ B : ℤ, ∀ i, height a b (c.pos i) ≤ B) : False := by
  obtain ⟨i⟩ := ‹Nonempty α›
  obtain ⟨B,hB⟩ := bounded
  have closed : c.Closed Set.univ := by simp [Closed]
  have impossible := c.bound_above ha hb closed ⟨B,fun j _ => hB j⟩
    (B:=height a b (c.pos i)-1) (by simp) i (Set.mem_univ i)
  omega

theorem no_global_lower_bound [Nonempty α] (ha : a ≠ 0) (hb : b ≠ 0)
    (bounded : ∃ B : ℤ, ∀ i, B ≤ height a b (c.pos i)) : False := by
  obtain ⟨B,hB⟩ := bounded
  exact c.no_global_bound (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
    ⟨-B,by simpa only [height_neg_coeff,neg_le_neg_iff] using hB⟩

end Calls
end Langton.F63
