import Langton.PairMoment

/-!
# An obstruction to exact restoration with multiplicative amplification

On an extremal row of a finite strip, the ant uses the vertical direction
only on the interior side of the row. Repeated visits to a cell there
alternate between its two horizontal neighbors. A signed paint bit records
the resulting discrepancy. An endpoint correction lets us count actual
edge traversals, including entries and exits of the strip.

The time interval may include arbitrary excursions outside the strip.
-/
namespace Langton.Amplifier
open Finset BoardUpper

private def arrive (s : State) (x y : ℤ) (d : Dir) : ℤ :=
  if s.pos = (x,y) ∧ s.dir = d then 1 else 0

/-- One undirected traversal of the edge from (x−1,y) to (x,y). -/
def edge (s : State) (x y : ℤ) : ℤ :=
  arrive (step s) x y .east + arrive (step s) (x-1) y .west

theorem edge_eq (s : State) (x y : ℤ) :
    edge s x y =
      if (s.pos = (x-1,y) ∧ (step s).pos = (x,y)) ∨
         (s.pos = (x,y) ∧ (step s).pos = (x-1,y)) then 1 else 0 := by
  have h : (step s).pos = s.pos + vec (step s).dir := rfl
  simp only [edge,arrive,h]
  cases (step s).dir <;> simp [vec,Prod.ext_iff] <;> split_ifs <;> omega

/-- Counts horizontal moves in either direction up to and including step t. -/
def crossings (s : State) (t : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ range t, edge (run s i) x y

/-- True selects a top row, false a bottom row. -/
def Inward (top : Bool) (s : State) : Prop :=
  s.dir ≠ (if top then .south else .north) ∧
    (step s).dir ≠ (if top then .north else .south)

private def phase (s : State) (x y : ℤ) : Bool :=
  decide (checker 0 false s = (x+4-y)%2)

private def paint (top : Bool) (s : State) (x y : ℤ) : ℤ :=
  PairGate.ink (phase s x y) (s.board (x,y)) (if top then -1 else 1)

private def head (s : State) (x y : ℤ) : ℤ :=
  arrive s x y .east - arrive s x y .west

private theorem current (s : State) (x y : ℤ) (hp : s.pos = (x,y)) :
    phase s x y = horizontal s.dir := by
  unfold phase checker
  cases h : horizontal s.dir <;> simp [BoardUpper.project,height,h,hp] <;> omega

private theorem leaveW (s : State) (x y : ℤ) :
    arrive (step s) (x-1) y .west =
    if s.pos = (x,y) ∧ (step s).dir = .west then 1 else 0 := by
  have h : (step s).pos = s.pos + vec (step s).dir := rfl
  by_cases hd : (step s).dir = .west
  · simp [arrive,h,hd,vec,Prod.ext_iff]
    split_ifs <;> omega
  · simp [arrive,hd]

private theorem leaveE (s : State) (x y : ℤ) :
    arrive (step s) (x+1) y .east =
    if s.pos = (x,y) ∧ (step s).dir = .east then 1 else 0 := by
  have h : (step s).pos = s.pos + vec (step s).dir := rfl
  by_cases hd : (step s).dir = .east
  · simp [arrive,h,hd,vec,Prod.ext_iff]
  · simp [arrive,hd]

private theorem change (top : Bool) (s : State) (x y : ℤ)
    (h : s.pos = (x,y) → Inward top s) :
    paint top (step s) x y - paint top s x y =
      head s x y + arrive (step s) (x-1) y .west - arrive (step s) (x+1) y .east := by
  have ph : phase (step s) x y = phase s x y := by simp only [phase,checker_step]
  rw [paint,paint,ph,leaveW,leaveE]
  by_cases hp : s.pos = (x,y)
  · specialize h hp
    rw [current s x y hp]
    unfold Inward at h
    cases top <;> cases d : s.dir <;> cases b : s.board (x,y) <;>
      simp [step,hp,d,b,head,arrive,turn,left,right,PairGate.ink,horizontal] at h ⊢
  · simp [step,hp,Ne.symm hp,head,arrive]

private theorem local_balance (top : Bool) (s : State) (x y : ℤ)
    (h : s.pos = (x,y) → Inward top s) :
    edge s x y - edge s (x+1) y =
      (paint top (step s) x y + head (step s) x y) -
      (paint top s x y + head s x y) := by
  have hh := change top s x y h
  simp only [edge,add_sub_cancel_right,head] at hh ⊢
  omega

variable {s : State} {t : ℕ} {top : Bool} {x y a : ℤ} {w : ℕ}

private theorem balance (h : ∀ i < t, (run s i).pos = (x,y) → Inward top (run s i)) :
    crossings s t x y - crossings s t (x+1) y =
      (paint top (run s t) x y + head (run s t) x y) -
      (paint top s x y + head s x y) := by
  unfold crossings
  rw [← sum_sub_distrib]
  let f (i : ℕ) := paint top (run s i) x y + head (run s i) x y
  apply Eq.trans _ (sum_range_sub f t)
  exact sum_congr rfl fun i hi => local_balance _ _ _ _ (h i (mem_range.mp hi))

/-- Extremal row throughout the interval, with both endpoints off the row
segment. Moves outside the specified columns are unrestricted. -/
def Margin (top : Bool) (s : State) (t : ℕ) (a : ℤ) (w : ℕ) (y : ℤ) : Prop :=
  ∀ x : ℤ, a ≤ x → x < a+w →
    s.pos ≠ (x,y) ∧ (run s t).pos ≠ (x,y) ∧
    ∀ i < t, (run s i).pos = (x,y) → Inward top (run s i)

def Restored (s : State) (t : ℕ) (a : ℤ) (w : ℕ) (y : ℤ) : Prop :=
  ∀ x : ℤ, a ≤ x → x < a+w → (run s t).board (x,y) = s.board (x,y)

private theorem balance_at (h : Margin top s t a w y) (ha : a ≤ x) (hb : x < a+w) :
    crossings s t x y - crossings s t (x+1) y =
      paint top (run s t) x y - paint top s x y := by
  obtain ⟨p,q,r⟩ := h x ha hb
  rw [balance r]
  simp [head,arrive,p,q]

private theorem discrepancy (top : Bool) (s : State) (t : ℕ) (x y : ℤ) :
    |paint top (run s t) x y - paint top s x y| ≤ 1 := by
  have ph : phase (run s t) x y = phase s x y := by simp only [phase,checker_run]
  rw [paint,paint,ph]
  unfold PairGate.ink
  split_ifs <;> norm_num

theorem bounded_transfer (h : Margin top s t a w y) :
    |crossings s t a y - crossings s t (a+w) y| ≤ (w:ℤ) := by
  induction w with
  | zero => simp
  | succ k ih =>
    have hk := ih (fun x ha hb => h x ha (by omega))
    have he := balance_at h (show a ≤ a+k by omega) (by omega)
    have hd := discrepancy top s t (a+k) y
    rw [← he] at hd
    rw [show a + ((k+1:ℕ):ℤ) = a+k+1 by omega]
    rw [abs_le] at hk hd ⊢
    omega

theorem exact_transfer (h : Margin top s t a w y) (hr : Restored s t a w y) :
    crossings s t a y = crossings s t (a+w) y := by
  induction w with
  | zero => simp
  | succ k ih =>
    have hk := ih (fun x ha hb => h x ha (by omega)) (fun x ha hb => hr x ha (by omega))
    have he := balance_at h (show a ≤ a+k by omega) (by omega)
    have eq := hr (a+k) (by omega) (by omega)
    simp only [paint,phase,checker_run,eq,sub_self] at he
    rw [show a + ((k+1:ℕ):ℤ) = a+k+1 by omega]
    omega

/-- Two copies of the same boundary pattern on the two sides may be
repeated p and q times respectively. A positive multiplicity m at the
extremal row forces those repetition counts to agree. -/
theorem equal_repetitions (h : Margin top s t a w y) (hr : Restored s t a w y)
    {p q m : ℕ} (hm : 0 < m)
    (left : crossings s t a y = ↑(p*m)) (right : crossings s t (a+w) y = ↑(q*m)) :
    p = q := by
  have he := exact_transfer h hr
  rw [left,right] at he
  exact Nat.eq_of_mul_eq_mul_right hm (by exact_mod_cast he)


/-- A genuine reset of the columns [a,a+w). Both endpoints lie outside
the strip and at least one read lies inside. -/
structure Reset (s : State) (t : ℕ) (a : ℤ) (w : ℕ) : Prop where
  start : s.pos.1 < a ∨ a+w ≤ s.pos.1
  finish : (run s t).pos.1 < a ∨ a+w ≤ (run s t).pos.1
  touch : ∃ i < t, a ≤ (run s i).pos.1 ∧ (run s i).pos.1 < a+w
  restored : ∀ y, Restored s t a w y

private theorem lowest (h : Reset s t a w) :
    ∃ i < t, a ≤ (run s i).pos.1 ∧ (run s i).pos.1 < a+w ∧
    ∀ j ≤ t, a ≤ (run s j).pos.1 → (run s j).pos.1 < a+w →
      (run s i).pos.2 ≤ (run s j).pos.2 := by
  let S := (range t).filter (fun i => a ≤ (run s i).pos.1 ∧ (run s i).pos.1 < a+w)
  obtain ⟨l,hl,hx⟩ := h.touch
  have ne : S.Nonempty := ⟨l,mem_filter.mpr ⟨mem_range.mpr hl,hx⟩⟩
  obtain ⟨i,hi,small⟩ := exists_min_image S (fun j => (run s j).pos.2) ne
  obtain ⟨ht,ha,hb⟩ := mem_filter.mp hi
  refine ⟨i,mem_range.mp ht,ha,hb,?_⟩
  intro j hj hx hz
  rcases hj.eq_or_lt with rfl|lt
  · have := h.finish
    omega
  · exact small j (mem_filter.mpr ⟨mem_range.mpr lt,hx,hz⟩)

private def Floor (s : State) (t : ℕ) (a : ℤ) (w : ℕ) (y : ℤ) :=
  ∀ j ≤ t, a ≤ (run s j).pos.1 → (run s j).pos.1 < a+w → y ≤ (run s j).pos.2

private theorem at_floor (h : Reset s t a w) (low : Floor s t a w y) :
    Margin false s t a w y := by
  intro x hx hz
  have hs := h.start
  have ht := h.finish
  refine ⟨fun p => by rw [p] at hs; simp at hs; omega,
    fun p => by rw [p] at ht; simp at ht; omega,?_⟩
  intro i hi p
  change (run s i).dir ≠ .north ∧ (step (run s i)).dir ≠ .south
  constructor
  · intro e
    cases i with
    | zero =>
      change s.pos = _ at p
      rw [p] at hs
      simp at hs
      omega
    | succ j =>
      have v : (run s (j+1)).pos = (run s j).pos + vec (run s (j+1)).dir := rfl
      rw [p,e] at v
      simp [vec,Prod.ext_iff] at v
      have := low j (by omega) (by omega) (by omega)
      omega
  · intro e
    have v : (run s (i+1)).pos = (run s i).pos + vec (step (run s i)).dir := rfl
    rw [p,e] at v
    have := low (i+1) hi
    rw [v] at this
    simp [vec] at this
    omega

private theorem positive_edge {i : ℕ} (hi : i < t) (e : edge (run s i) x y = 1) :
    0 < crossings s t x y := by
  have hn (j : ℕ) (_ : j ∈ range t) : 0 ≤ edge (run s j) x y := by
    rw [edge_eq]; split <;> norm_num
  exact lt_of_lt_of_le (by dsimp only; rw [e]; norm_num)
    (single_le_sum (f := fun j => edge (run s j) x y) hn (mem_range.mpr hi))

private theorem touched_edge {i : ℕ} (hi : i < t) (p : (run s i).pos = (x,y))
    (off : s.pos ≠ (x,y)) :
    0 < crossings s t x y ∨ 0 < crossings s t (x+1) y := by
  have e : (run s (i+1)).pos = (run s i).pos + vec (step (run s i)).dir := rfl
  have out : (step (run s i)).pos = (x,y) + vec (step (run s i)).dir := by rw [← p]; exact e
  have vert (hv : horizontal (run s i).dir = false) :
      0 < crossings s t x y ∨ 0 < crossings s t (x+1) y := by
    have hh := step_axis (run s i)
    rw [hv] at hh
    cases d : (step (run s i)).dir with
    | north | south => simp [horizontal,d] at hh
    | west =>
      left
      apply positive_edge hi
      rw [edge_eq,out,d]
      simp [p,vec,Prod.ext_iff,sub_eq_add_neg]
    | east =>
      right
      apply positive_edge hi
      rw [edge_eq,out,d]
      simp [p,vec,Prod.ext_iff]
  cases ha : horizontal (run s i).dir with
  | false => exact vert ha
  | true =>
    cases i with
    | zero => exact (off p).elim
    | succ j =>
      cases d : (run s (j+1)).dir with
      | north | south => simp [d,horizontal] at ha
      | east =>
        left
        apply positive_edge (show j < t by omega)
        unfold edge arrive
        change (if (run s (j+1)).pos = _ ∧ (run s (j+1)).dir = .east then _ else _) +
          (if (run s (j+1)).pos = _ ∧ (run s (j+1)).dir = .west then _ else _) = _
        simp [d,p]
      | west =>
        right
        apply positive_edge (show j < t by omega)
        unfold edge arrive
        change (if (run s (j+1)).pos = _ ∧ (run s (j+1)).dir = .east then _ else _) +
          (if (run s (j+1)).pos = _ ∧ (run s (j+1)).dir = .west then _ else _) = _
        simp [d,p]

private theorem below (low : Floor s t a w y) {z : ℤ} (hz : z < y)
    (ha : a ≤ x) (hb : x < a+w) :
    crossings s t x z = 0 ∧ crossings s t (x+1) z = 0 := by
  have never (i : ℕ) (hi : i ≤ t) : (run s i).pos ≠ (x,z) := by
    intro p
    have hi' := low i hi
    rw [p] at hi'
    exact (not_le_of_gt hz) (hi' ha hb)
  constructor <;> apply sum_eq_zero <;> intro i hi <;>
    have prev := never i (mem_range.mp hi).le <;>
    have next : (step (run s i)).pos ≠ (x,z) := never (i+1) (mem_range.mp hi) <;>
    simp [edge_eq,prev,next]

/-- The lowest row used inside the strip occurs on both boundary tapes,
with the same positive multiplicity. No assumption on the tapes is needed. -/
theorem common_minimum (h : Reset s t a w) :
    ∃ y : ℤ, 0 < crossings s t a y ∧ crossings s t a y = crossings s t (a+w) y ∧
      ∀ z < y, crossings s t a z = 0 ∧ crossings s t (a+w) z = 0 := by
  obtain ⟨i,hi,ha,hb,low⟩ := lowest h
  let z := (run s i).pos.2
  have margin := at_floor (y := z) h low
  have transfer (u : ℤ) (hua : a ≤ u) (hub : u ≤ a+w) :
      crossings s t a z = crossings s t u z := by
    have he := exact_transfer (a := a) (w := (u-a).toNat) (top := false)
      (s := s) (t := t) (y := z)
      (fun k hk hl => margin k hk (by omega)) (fun k hk hl => h.restored z k hk (by omega))
    rwa [show a + ((u-a).toNat:ℤ) = u by omega] at he
  refine ⟨z,?_,exact_transfer margin (h.restored z),?_⟩
  · have off := (margin _ ha hb).1
    rcases touched_edge hi rfl off with left|right
    · rwa [transfer _ ha hb.le]
    · rwa [transfer ((run s i).pos.1 + 1) (by omega) (by omega)]
  · intro v hv
    have l := (below (y := z) low hv (x := a) (by omega) (by omega)).1
    have r := (below (y := z) low hv (x := a+w-1) (by omega) (by omega)).2
    exact ⟨l,by simpa using r⟩

/-- A nonempty exact reset cannot multiply or vertically translate a
repeated boundary pattern. Even agreement of the row histograms suffices.
Here m y counts occurrences of row y in one copy of the pattern. -/
theorem no_amplifier (h : Reset s t a w) (m : ℤ → ℕ) (p q : ℕ) (shift : ℤ)
    (left : ∀ y, crossings s t a y = ↑(p*m y))
    (right : ∀ y, crossings s t (a+w) y = ↑(q*m (y-shift))) :
    shift = 0 ∧ p = q := by
  obtain ⟨z,hpos,eq,low⟩ := common_minimum h
  have lpos : 0 < p*m z := by
    rw [left] at hpos
    exact_mod_cast hpos
  have rpos : 0 < q*m (z-shift) := by
    rw [eq,right] at hpos
    exact_mod_cast hpos
  have hp : 0 < p := Nat.pos_of_mul_pos_right lpos
  have hq : 0 < q := Nat.pos_of_mul_pos_right rpos
  have hz : 0 < m z := Nat.pos_of_mul_pos_left lpos
  have hy : 0 < m (z-shift) := Nat.pos_of_mul_pos_left rpos
  have zero : shift = 0 := by
    rcases lt_trichotomy shift 0 with neg|rfl|pos
    · have r := (low (z+shift) (by omega)).2
      rw [right,add_sub_cancel_right] at r
      have : q*m z = 0 := by exact_mod_cast r
      exact (Nat.ne_of_gt (Nat.mul_pos hq hz) this).elim
    · rfl
    · have l := (low (z-shift) (by omega)).1
      rw [left] at l
      have : p*m (z-shift) = 0 := by exact_mod_cast l
      exact (Nat.ne_of_gt (Nat.mul_pos hp hy) this).elim
  rw [left,right,zero,sub_zero] at eq
  exact ⟨zero,Nat.eq_of_mul_eq_mul_right hz (by exact_mod_cast eq)⟩

end Langton.Amplifier
