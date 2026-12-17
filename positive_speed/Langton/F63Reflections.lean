import Langton.F63TrafficTrace

/-!
# C72 §2. Reflection count in a run of complete vertical pairs

Start with horizontal arrival and 2m calls in a fixed pair of rows.
Projecting onto the call columns gives a nearest-neighbour walk. At
a return, both colours have flipped and the first site is unchanged.
A reflecting column would therefore have to be re-entered from the
wrong side. Every reflection is a strict extremum of the entire walk.
-/

namespace Langton.F63.Traffic
open Finset

def px (c : State) (i : ℕ) := (run c (2*i)).pos.1
def py (c : State) (i : ℕ) := (run c (2*i)).pos.2
def vx (c : State) (i : ℕ) := (vec (run c (2*i)).dir).1
def Reflect (c : State) (i : ℕ) := read c (2*i) = read c (2*i+1)

structure Visit (c : State) (m : ℕ) (y : ℤ) : Prop where
  arrival : c.dir = .east ∨ c.dir = .west
  rows : ∀ t < 2*m, y ≤ (run c t).pos.2 ∧ (run c t).pos.2 ≤ y+1

variable {c : State} {m i j : ℕ} {y : ℤ}

private theorem pose (c : State) (t : ℕ) :
    (run c (t+1)).pos = (run c t).pos + vec (turn (read c t) (run c t).dir) := rfl

private theorem Visit.horizontal (h : Visit c m y) (i : ℕ) :
    (run c (2*i)).dir = .east ∨ (run c (2*i)).dir = .west := by
  induction i with
  | zero => exact h.arrival
  | succ i ih =>
    rw [Nat.mul_succ, next_dir, next_dir]
    rcases ih with e|e <;> rw [e] <;> cases read c (2*i) <;> cases read c (2*i+1) <;> decide

private theorem Visit.walk (h : Visit c m y) (i : ℕ) :
    (vx c i = 1 ∨ vx c i = -1) ∧
    px c (i+1) = px c i + vx c (i+1) ∧
    vx c (i+1) = (if read c (2*i) = read c (2*i+1) then -vx c i else vx c i) ∧
    (run c (2*i+1)).pos.1 = px c i ∧
    py c (i+1) = (run c (2*i+1)).pos.2 ∧
    (run c (2*i+1)).pos.2 = py c i + (if read c (2*i) then vx c i else -vx c i) := by
  unfold vx px py
  rw [Nat.mul_succ,pose _ (2*i+1),pose _ (2*i),next_dir _ (2*i+1),next_dir _ (2*i)]
  rcases h.horizontal i with e|e <;> rw [e] <;>
    cases read c (2*i) <;> cases read c (2*i+1) <;>
      simp [turn,left,right,vec]

theorem Visit.parity (h : Visit c m y) (i : ℕ) :
    (px c i + py c i) % 2 = (px c 0 + py c 0) % 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := h.walk i
    have h₅ := (h.walk (i+1)).1
    split at h₄ <;> omega

private theorem Visit.same_row (h : Visit c m y) (hi : i < m) (hj : j < m)
    (e : px c i = px c j) : py c i = py c j := by
  have s := (h.parity i).trans (h.parity j).symm
  have a : y ≤ py c i ∧ py c i ≤ y+1 := h.rows _ (by omega)
  have b : y ≤ py c j ∧ py c j ≤ y+1 := h.rows _ (by omega)
  omega

private theorem Visit.other (h : Visit c m y) (hi : i < m) :
    (run c (2*i+1)).pos.2 = 2*y+1-py c i := by
  have a : y ≤ py c i ∧ py c i ≤ y+1 := h.rows _ (by omega)
  have b := h.rows (2*i+1) (by omega)
  obtain ⟨s,_,_,_,_,f⟩ := h.walk i
  split at f <;> omega


private theorem flip_at {u v : ℕ} (lt : u < v)
    (eq : (run c u).pos = (run c v).pos)
    (none : ∀ t, u < t → t < v → (run c t).pos ≠ (run c u).pos) :
    read c v = !(read c u) := by
  suffices ∀ t, u < t → t ≤ v → (run c t).board (run c u).pos = !(read c u) by
    simpa [read,← eq] using this v lt le_rfl
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro h k
    by_cases e : t = u
    · subst t
      simp [run, step, read]
    · simpa [run,step,Ne.symm (none t (by omega) (by omega))] using ih (by omega) (by omega)

private theorem Visit.changed (h : Visit c m y) (hj : j < m) (lt : i < j)
    (e : px c i = px c j) (away : ∀ t, i < t → t < j → px c t ≠ px c i) :
    vx c j = -vx c i ∧ (Reflect c i ↔ Reflect c j) := by
  have hi : i < m := by omega
  have first := h.same_row hi hj e
  have s := h.other hi
  have t := h.other hj
  obtain ⟨a,_,_,x,_,f⟩ := h.walk i
  obtain ⟨b,_,_,z,_,g⟩ := h.walk j
  have ne : py c i ≠ (run c (2*i+1)).pos.2 := by split at f <;> omega
  have interior (u : ℕ) (l : 2*i+1 < u) (r : u < 2*j) :
      (run c u).pos.1 ≠ px c i := by
    have diff := away (u/2) (by omega) (by omega)
    rcases show u = 2*(u/2) ∨ u = 2*(u/2)+1 by omega with eq|eq
    · rw [eq]
      exact diff
    · rw [eq,(h.walk (u/2)).2.2.2.1]
      exact diff
  have c₁ : read c (2*j) = !(read c (2*i)) := by
    apply flip_at (by omega) (Prod.ext e first)
    intro u l r eq
    by_cases k : u = 2*i+1
    · subst u; exact ne (congrArg Prod.snd eq.symm)
    · exact interior u (by omega) r (congrArg Prod.fst eq)
  have c₂ : read c (2*j+1) = !(read c (2*i+1)) := by
    apply flip_at (by omega) (Prod.ext (by rw [x,z,e]) (by omega))
    intro u l r eq
    by_cases k : u = 2*j
    · subst u
      exact ne (first.trans (congrArg Prod.snd eq))
    · exact interior u l (by omega) ((congrArg Prod.fst eq).trans x)
  refine ⟨?_,by simp [Reflect,c₁,c₂]⟩
  rw [c₁] at g
  cases k : read c (2*i) <;> simp only [k,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false] at f g <;> omega


/-- As long as there is no return, the walk remains on the side to
which it departed. -/
private theorem Visit.side (h : Visit c m y) (lt : i < j)
    (away : ∀ t, i < t → t ≤ j → px c t ≠ px c i) :
    (vx c (i+1) = 1 ∧ px c i < px c j) ∨
    (vx c (i+1) = -1 ∧ px c j < px c i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := (h.walk j).2.1
    have := (h.walk (j+1)).1
    by_cases e : i = j
    · subst j; omega
    · have := ih (by omega) (fun t l r => away t l (by omega))
      have := away (j+1) lt le_rfl
      omega

private theorem Visit.no_return (h : Visit c m y) (hj : j < m) (lt : i < j)
    (e : px c i = px c j) (away : ∀ t, i < t → t < j → px c t ≠ px c i) :
    ¬ Reflect c i ∧ ¬ Reflect c j := by
  obtain ⟨change,agree⟩ := h.changed hj lt e away
  suffices ¬ Reflect c i from ⟨this,mt agree.mpr this⟩
  intro hr
  have turn := (h.walk i).2.2.1
  unfold Reflect at hr
  rw [if_pos hr] at turn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have move := (h.walk j).2.1
  have speed := (h.walk (j+1)).1
  rw [Nat.succ_eq_add_one,move] at e
  rw [Nat.succ_eq_add_one] at change
  have gap : i < j := by
    by_contra! le
    obtain rfl : i = j := by omega
    omega
  have := h.side gap (fun t l r => away t l (by omega))
  omega

/-- A reflecting column occurs only once among all complete pairs. -/
theorem Visit.unique (h : Visit c m y) (hi : i < m) (hr : Reflect c i)
    (hj : j < m) (ne : i ≠ j) : px c j ≠ px c i := by
  intro e
  rcases lt_or_gt_of_ne ne with lt|gt
  · let U := (Ico (i+1) m).filter (fun t => px c t = px c i)
    have ex : U.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨lt,hj⟩,e⟩⟩
    obtain ⟨a,b⟩ := mem_filter.mp (min'_mem U ex)
    obtain ⟨l,r⟩ := mem_Ico.mp a
    refine (h.no_return r l b.symm ?_).1 hr
    intro t u v eq
    have := min'_le U t (mem_filter.mpr ⟨mem_Ico.mpr ⟨u,by omega⟩,eq⟩)
    omega
  · let U := (range i).filter (fun t => px c t = px c i)
    have ex : U.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr gt,e⟩⟩
    obtain ⟨a,b⟩ := mem_filter.mp (max'_mem U ex)
    refine (h.no_return hi (mem_range.mp a) b ?_).2 hr
    intro t u v eq
    have := le_max' U t (mem_filter.mpr ⟨mem_range.mpr v,eq.trans b⟩)
    omega

/-- Both earlier and later columns are strictly on the approach side
of each reflection. -/
theorem Visit.extreme (h : Visit c m y) (hi : i < m) (hr : Reflect c i)
    (hj : j < m) (ne : i ≠ j) :
    (vx c i = 1 ∧ px c j < px c i) ∨ (vx c i = -1 ∧ px c i < px c j) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := h.side lt (fun t l r => h.unique hi hr (by omega) (by omega))
    have turn := (h.walk i).2.2.1
    unfold Reflect at hr
    rw [if_pos hr] at turn
    omega
  · clear ne
    cases i with
    | zero => omega
    | succ i =>
      have := (h.walk i).2.1
      have := (h.walk (i+1)).1
      by_cases e : i = j
      · subst i; omega
      · have away : ∀ u, j ≤ u → u < i+1 → px c u ≠ px c (i+1) :=
          fun u _ v => h.unique hi hr (by omega) (by omega)
        have aux (u : ℕ) (l : j ≤ u) (r : u ≤ i) :
            (vx c (i+1) = 1 ∧ px c u < px c (i+1)) ∨
            (vx c (i+1) = -1 ∧ px c (i+1) < px c u) := by
          induction r using Nat.decreasingInduction with
          | self => omega
          | of_succ u hu ih =>
            have := ih (by omega)
            have := (h.walk u).2.1
            have := (h.walk (u+1)).1
            have := away u l (by omega)
            omega
        exact aux j le_rfl (by omega)


/-- There are at most two reflecting pairs in the visit. -/
theorem Visit.reflections (h : Visit c m y) :
    ((range m).filter (fun i => read c (2*i) = read c (2*i+1))).card ≤ 2 := by
  have two : ({1,-1} : Finset ℤ).card = 2 := by decide
  rw [← two]
  apply card_le_card_of_injOn (vx c)
  · intro i _
    simpa only [mem_insert,mem_singleton] using (h.walk i).1
  · intro i hi j hj e
    obtain ⟨ri,fi⟩ := mem_filter.mp hi
    obtain ⟨rj,fj⟩ := mem_filter.mp hj
    by_contra ne
    have := h.extreme (mem_range.mp ri) fi (mem_range.mp rj) ne
    have := h.extreme (mem_range.mp rj) fj (mem_range.mp ri) (Ne.symm ne)
    omega

/-- All other pairs transmit and supply the two calls of a tile column. -/
theorem Visit.transmit (h : Visit c m y) (hi : i < m) (no : ¬ Reflect c i) :
    Column c (2*i) (px c i) y ∧ vx c (i+1) = vx c i ∧
    px c (i+1) = px c i + vx c i := by
  obtain ⟨_,stepX,turnEq,col,_⟩ := h.walk i
  unfold Reflect at no
  rw [if_neg no] at turnEq
  rw [turnEq] at stepX
  refine ⟨⟨?_,?_⟩,turnEq,stepX⟩
  · have row := h.other hi
    have bounds : y ≤ py c i ∧ py c i ≤ y+1 := h.rows _ (by omega)
    rcases show py c i = y ∨ py c i = y+1 by omega with l|l
    · exact .inl ⟨Prod.ext rfl l, Prod.ext col (by dsimp only; omega)⟩
    · exact .inr ⟨Prod.ext rfl l, Prod.ext col (by dsimp only; omega)⟩
  · cases e : read c (2*i) <;> cases f : read c (2*i+1) <;> simp_all only
      [or_true,true_or,not_true_eq_false,not_false_eq_true]


/-- The transmission runs are indexed by the number of earlier reflections. -/
def phase (c : State) (n : ℕ) :=
  ((range n).filter (fun i => read c (2*i) = read c (2*i+1))).card

theorem Visit.phase_bound (h : Visit c m y) (hi : i ≤ m) : phase c i ≤ 2 :=
  (card_le_card (filter_subset_filter _ (range_mono hi))).trans h.reflections

/-- Two transmissions with the same phase belong to one uninterrupted
monotone traversal of the intervening columns. -/
theorem Visit.straight (h : Visit c m y) (hj : j < m) (last : ¬ Reflect c j)
    (same : phase c i = phase c j) :
    ∀ r, i ≤ r → r ≤ j →
      Column c (2*r) (px c r) y ∧ vx c r = vx c i ∧
      px c r = px c i + ((r:ℤ) - i) * vx c i := by
  intro r l u
  have no (t : ℕ) (ht : i ≤ t) (hu : t ≤ j) : ¬ Reflect c t := by
    intro yes
    by_cases e : t = j
    · exact last (e ▸ yes)
    let F := fun i => read c (2*i) = read c (2*i+1)
    have eq : (range i).filter F = (range j).filter F :=
      eq_of_subset_of_card_le (filter_subset_filter F (range_mono (by omega))) same.ge
    have mem : t ∈ (range i).filter F := by
      rw [eq]
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),yes⟩
    have := mem_range.mp (mem_filter.mp mem).1
    omega
  refine ⟨(h.transmit (by omega : r < m) (no r l u)).1,?_⟩
  induction r, l using Nat.le_induction with
  | base => simp
  | succ r l ih =>
    obtain ⟨v,x⟩ := ih (by omega)
    obtain ⟨_,w,z⟩ := h.transmit (by omega : r < m) (no r l (by omega))
    refine ⟨w.trans v,?_⟩
    rw [z,v,x]
    push_cast
    ring

/-- Trim at most one initial and one final call. A maximality assumption
on the supplied interval is unnecessary. -/
theorem clip (c : State) (N : ℕ) (y : ℤ)
    (rows : ∀ t < N, y ≤ (run c t).pos.2 ∧ (run c t).pos.2 ≤ y+1) :
    ∃ a m b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ N = a + 2*m + b ∧
      (m = 0 ∨ Visit (run c a) m y) := by
  by_cases empty : N = 0
  · exact ⟨0,0,0,by decide,by decide,empty,.inl rfl⟩
  obtain ⟨a,small,dir⟩ : ∃ a ≤ 1,
      (run c a).dir = .east ∨ (run c a).dir = .west := by
    cases e : c.dir with
    | east => exact ⟨0,by omega,.inl e⟩
    | west => exact ⟨0,by omega,.inr e⟩
    | north | south =>
      refine ⟨1,le_rfl,?_⟩
      rw [next_dir c 0,run,e]
      cases read c 0 <;> decide
  refine ⟨a,(N-a)/2,(N-a)%2,small,by omega,by omega,.inr ⟨dir,?_⟩⟩
  intro t ht
  rw [←run_add]
  exact rows _ (by omega)

/-- Of N consecutive calls in two rows at most six are left outside
the transmitting pairs, which have at most three phases. -/
theorem visit_cost (c : State) (N : ℕ) (y : ℤ)
    (rows : ∀ t < N, y ≤ (run c t).pos.2 ∧ (run c t).pos.2 ≤ y+1) :
    ∃ a m : ℕ, a ≤ 1 ∧ a+2*m ≤ N ∧
      N ≤ 2*(m - phase (run c a) m) + 6 ∧ phase (run c a) m ≤ 2 ∧
      (m = 0 ∨ Visit (run c a) m y) := by
  obtain ⟨a,m,b,sa,sb,eq,visit⟩ := clip c N y rows
  have bound : phase (run c a) m ≤ 2 := by
    rcases visit with rfl|yes
    · simp [phase]
    · exact yes.reflections
  exact ⟨a,m,sa,by omega,by omega,bound,visit⟩



/-! ## Re-entry after arbitrary intervening motion -/

private def vertical : Dir → ℤ
  | .east | .west => 0
  | .north | .south => 1

private theorem checker (c : State) (t : ℕ) :
    ((run c t).pos.1 + (run c t).pos.2 + vertical (run c t).dir) % 2 =
      (c.pos.1 + c.pos.2 + vertical c.dir) % 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←ih, pose, next_dir]
    cases (run c t).dir <;> cases read c t <;>
      simp only [turn,left,right,vec,vertical,Bool.false_eq_true,ite_false,ite_true,
        Prod.fst_add,Prod.snd_add] <;> omega

private theorem climb {u : ℕ}
    (stepY : (run c (u+1)).pos.2 ≠ (run c u).pos.2) :
    vertical (run c u).dir = 0 ∧
    (run c (u+1)).pos.2 = (run c u).pos.2 +
      (if read c u then (vec (run c u).dir).1 else -(vec (run c u).dir).1) := by
  rw [pose] at stepY ⊢
  cases e : (run c u).dir <;> cases f : read c u <;>
    simp_all [e,f,turn,left,right,vec,vertical]

/-- C72 §3. Between complete pairs of the same two sites the orbit may
wander arbitrarily, provided it avoids those sites. On return it enters
horizontally from the opposite direction, which forces alternate traversal
directions when the pairs belong to transmitting runs. -/
theorem opposite_pairs {x : ℤ} (a : Column c i x y) (b : Column c j x y)
    (later : i+2 ≤ j)
    (gap : ∀ u, i+2 ≤ u → u < j →
      (run c u).pos ≠ (x,y) ∧ (run c u).pos ≠ (x,y+1)) :
    (vec (run c j).dir).1 = -(vec (run c i).dir).1 := by
  have neq (u : ℕ) (h : Column c u x y) :
      (run c (u+1)).pos.2 ≠ (run c u).pos.2 := by
    rcases h.sites with ⟨e,f⟩ | ⟨e,f⟩ <;> simp [e,f]
  obtain ⟨vi,mi⟩ := climb (neq i a)
  obtain ⟨vj,mj⟩ := climb (neq j b)
  have eq := (checker c i).trans (checker c j).symm
  rw [vi,vj] at eq
  have sites : (run c i).pos = (run c j).pos ∧
      (run c (i+1)).pos = (run c (j+1)).pos := by
    rcases a.sites with ⟨e,f⟩|⟨e,f⟩ <;> rcases b.sites with ⟨g,h⟩|⟨g,h⟩ <;>
      simp only [e,f,g,h,and_self] at eq ⊢ <;> first | trivial | omega
  have changed : read c j = !(read c i) := by
    apply flip_at (by omega) sites.1
    intro u l r e
    by_cases k : u = i+1
    · subst u; exact neq i a (congrArg Prod.snd e)
    · obtain ⟨d₀,d₁⟩ := gap u (by omega) r
      rcases a.sites with ⟨f,_⟩|⟨f,_⟩
      · exact d₀ (e.trans f)
      · exact d₁ (e.trans f)
  rw [changed,← sites.1,← sites.2] at mj
  cases e : read c i <;> simp only [e,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false] at mi mj <;> omega



/-- Unshifted first call of column j in the proposed traversal. -/
def slotDate (n start : ℕ) (east : Bool) (j : ℕ) :=
  start + 2*(if east then j else n-1-j)

/-- A family of actual monotone traversals. Directions at the left
column are the physical arrival directions. Alternation is a consequence. -/
structure Traversals (G n : ℕ) (c : State) (T : ℕ) (y : ℤ) where
  g : ℕ → ℕ
  start : ℕ → ℕ → ℕ
  east : ℕ → ℕ → Bool
  left : ℕ → ℤ
  width : 0 < n
  space : ∀ a t, a < G → t+1 < g a → start a t + 2*n ≤ start a (t+1)
  limit : ∀ a t, a < G → t < g a → start a t + 2*n ≤ T
  pair : ∀ a t j, a < G → t < g a → j < n →
    Column c (slotDate n (start a t) (east a t) j) (left a + j) y
  heading : ∀ a t, a < G → t < g a →
    (vec (run c (slotDate n (start a t) (east a t) 0)).dir).1 =
      (if east a t then 1 else -1)
  gap : ∀ a t u, a < G → t+1 < g a → start a t + 2*n ≤ u → u < start a (t+1) →
    ¬ (left a ≤ (run c u).pos.1 ∧ (run c u).pos.1 < left a + n ∧
      ((run c u).pos.2 = y ∨ (run c u).pos.2 = y+1))
  separate : ∀ a t b s u, a < G → t < g a → b < G → s < g b →
    start a t ≤ u → u < start a t + 2*n →
    start b s ≤ u → u < start b s + 2*n → a = b ∧ t = s


variable {G n T a t : ℕ}

private theorem slot_room {s : ℕ} {e : Bool} (pos : 0 < n) :
    s ≤ slotDate n s e 0 ∧ slotDate n s e 0 + 2 ≤ s + 2*n := by
  unfold slotDate
  split <;> omega

private theorem Traversals.only_left (d : Traversals G n c T y)
    (ha : a < G) (ht : t < d.g a) {u : ℕ}
    (l : d.start a t ≤ u) (r : u < d.start a t + 2*n)
    (col : (run c u).pos.1 = d.left a) :
    slotDate n (d.start a t) (d.east a t) 0 ≤ u ∧
      u ≤ slotDate n (d.start a t) (d.east a t) 0 + 1 := by
  let p := (u-d.start a t)/2
  let j := if d.east a t then p else n-1-p
  let z := slotDate n (d.start a t) (d.east a t) j
  have hj : j < n := by unfold j p; split <;> omega
  have hit : u = z ∨ u = z+1 := by
    unfold z slotDate j p
    cases d.east a t <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega
  have x : (run c u).pos.1 = d.left a + j := by
    rcases (d.pair a t j ha ht hj).sites with ⟨e,f⟩|⟨e,f⟩ <;>
      rcases hit with he|he <;> rw [he] <;> first | exact congrArg Prod.fst e | exact congrArg Prod.fst f
  have zero : j = 0 := by omega
  unfold z at hit
  rw [zero] at hit
  omega

theorem Traversals.alternate (d : Traversals G n c T y) (ha : a < G)
    (ht : t+1 < d.g a) : d.east a (t+1) = !(d.east a t) := by
  have h₁ : t < d.g a := by omega
  have prev := d.pair a t 0 ha h₁ d.width
  have next := d.pair a (t+1) 0 ha ht d.width
  simp only [Nat.cast_zero,add_zero] at prev next
  have sp := d.space a t ha ht
  have r₁ := slot_room (s:=d.start a t) (e:=d.east a t) d.width
  have r₂ := slot_room (s:=d.start a (t+1)) (e:=d.east a (t+1)) d.width
  have op := opposite_pairs prev next (by omega)
  rw [d.heading _ _ ha ht,d.heading _ _ ha h₁] at op
  have free : ∀ u, slotDate n (d.start a t) (d.east a t) 0 + 2 ≤ u →
      u < slotDate n (d.start a (t+1)) (d.east a (t+1)) 0 →
      (run c u).pos ≠ (d.left a,y) ∧ (run c u).pos ≠ (d.left a,y+1) := by
    intro u l r
    by_cases e : u < d.start a t + 2*n
    · have ne : (run c u).pos.1 ≠ d.left a := by
        intro col
        have := d.only_left ha h₁ (by omega) e col
        omega
      exact ⟨fun k => ne (congrArg Prod.fst k),fun k => ne (congrArg Prod.fst k)⟩
    by_cases g : d.start a (t+1) ≤ u
    · have ne : (run c u).pos.1 ≠ d.left a := by
        intro col
        have := d.only_left ha ht g (by omega) col
        omega
      exact ⟨fun k => ne (congrArg Prod.fst k),fun k => ne (congrArg Prod.fst k)⟩
    have gap := d.gap a t u ha ht (by omega) (by omega)
    have := d.width
    constructor <;> intro k <;> rw [k] at gap <;> simp at gap <;> omega
  have := op free
  cases e : d.east a t <;> cases f : d.east a (t+1) <;> simp [e,f] at this ⊢

def Traversals.lists (d : Traversals G n c T y) : Lists G n :=
  ⟨d.g,d.start,d.east,d.left,d.space,fun _ _ => d.alternate⟩

theorem Traversals.clean (d : Traversals G n c T y) : Clean d.lists c T y := by
  refine ⟨d.limit,?_,d.gap,d.separate⟩
  intro a t j ha ht hj
  simpa only [lists,Lists.slot,Nat.add_sub_cancel,slotDate] using d.pair a t j ha ht hj

end Langton.F63.Traffic
