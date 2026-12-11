import Lean

namespace Langton.Velocity

structure Cell where
  x : Int
  y : Int
deriving DecidableEq, Repr

def Cell.add (p d : Cell) : Cell := ⟨p.x + d.x, p.y + d.y⟩
def Cell.sub (p q : Cell) : Cell := ⟨p.x - q.x, p.y - q.y⟩
def Cell.scale (n : Nat) (d : Cell) : Cell := ⟨(n : Int) * d.x, (n : Int) * d.y⟩

@[simp] theorem Cell.add_x (p d : Cell) : (p.add d).x = p.x + d.x := rfl
@[simp] theorem Cell.add_y (p d : Cell) : (p.add d).y = p.y + d.y := rfl

theorem Cell.add_cancel (a b d : Cell) : a.add d = b.add d ↔ a = b := by
  constructor
  · cases a; cases b; cases d
    intro h
    have hx := congrArg Cell.x h
    have hy := congrArg Cell.y h
    simp only [Cell.add_x, Cell.add_y] at hx hy
    congr <;> omega
  · intro h
    rw [h]

@[simp] theorem Cell.add_assoc (a b c : Cell) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp [Cell.add, Int.add_assoc]

theorem Cell.add_comm (a b : Cell) : a.add b = b.add a := by
  cases a; cases b
  simp [Cell.add, Int.add_comm]

theorem Cell.moveShift (p d v : Cell) : (p.add d).add v = (p.add v).add d := by
  rw [Cell.add_assoc, Cell.add_assoc, Cell.add_comm d v]

@[simp] theorem Cell.add_scale_zero (p d : Cell) : p.add (Cell.scale 0 d) = p := by
  cases p; cases d
  simp [Cell.add, Cell.scale]

theorem Cell.add_scale_succ (p d : Cell) (n : Nat) :
    p.add (Cell.scale (n+1) d) = (p.add d).add (Cell.scale n d) := by
  cases p; cases d
  simp [Cell.add, Cell.scale, Int.add_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]

inductive Heading where
  | north | east | south | west
deriving DecidableEq, Repr

def Heading.turn : Heading → Bool → Heading
  | .north, false => .east
  | .east, false => .south
  | .south, false => .west
  | .west, false => .north
  | .north, true => .west
  | .west, true => .south
  | .south, true => .east
  | .east, true => .north

def Heading.delta : Heading → Cell
  | .north => ⟨0,1⟩
  | .east => ⟨1,0⟩
  | .south => ⟨0,-1⟩
  | .west => ⟨-1,0⟩

structure State where
  pos : Cell
  head : Heading
  black : Cell → Bool

def read (s : State) : Bool := s.black s.pos

def step (s : State) : State :=
  let h := s.head.turn (read s)
  ⟨s.pos.add h.delta, h, fun q => if q = s.pos then !(s.black q) else s.black q⟩

def run (s : State) : Nat → State
  | 0 => s
  | n+1 => step (run s n)

@[simp] theorem run_zero (s : State) : run s 0 = s := rfl
@[simp] theorem run_succ (s : State) (n : Nat) : run s (n+1) = step (run s n) := rfl

theorem run_add (s : State) (m n : Nat) : run s (m+n) = run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,run_succ,run_succ,ih]

def FiniteSeed (s : State) : Prop :=
  ∃ B : Nat, ∀ q, s.black q = true → q.x.natAbs ≤ B ∧ q.y.natAbs ≤ B

def Translating (s : State) : Prop :=
  ∃ T P : Nat, ∃ d : Cell, 0 < P ∧ d ≠ ⟨0,0⟩ ∧ ∀ n : Nat,
    (run s (T+n+P)).pos = (run s (T+n)).pos.add d ∧
    (run s (T+n+P)).head = (run s (T+n)).head ∧
    read (run s (T+n+P)) = read (run s (T+n))

def SublinearEscape (s : State) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    k * ((run s n).pos.x - s.pos.x).natAbs ≤ n ∧
    k * ((run s n).pos.y - s.pos.y).natAbs ≤ n

structure PoseMatches (d : Cell) (s t : State) : Prop where
  pos : t.pos = s.pos.add d
  head : t.head = s.head

structure Matches (d : Cell) (A : Cell → Prop) (s t : State) : Prop
    extends PoseMatches d s t where
  board : ∀ q, A q → t.black (q.add d) = s.black q

theorem Matches.read_eq {d A s t} (h : Matches d A s t) (ha : A s.pos) :
    read t = read s := by
  simpa [read, h.pos] using h.board s.pos ha

theorem PoseMatches.step {d s t} (h : PoseMatches d s t) (hb : read t = read s) :
    PoseMatches d (Langton.Velocity.step s) (Langton.Velocity.step t) := by
  constructor
  · simp only [Langton.Velocity.step, h.pos, h.head, hb, Cell.moveShift]
  · simp only [Langton.Velocity.step, h.head, hb]

theorem Matches.step {d A s t} (h : Matches d A s t) (ha : A s.pos) :
    Matches d A (Langton.Velocity.step s) (Langton.Velocity.step t) := by
  refine ⟨h.toPoseMatches.step (h.read_eq ha), ?_⟩
  intro q hq
  have he : q.add d = t.pos ↔ q = s.pos := by rw [h.pos, Cell.add_cancel]
  simp [Langton.Velocity.step, he, h.board q hq]

theorem Matches.run {d A s t} (h : Matches d A s t) {n : Nat}
    (ha : ∀ j, j < n → A (Langton.Velocity.run s j).pos) :
    Matches d A (Langton.Velocity.run s n) (Langton.Velocity.run t n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (ih (fun j hj => ha j (Nat.lt.step hj))).step (ha n (Nat.lt_succ_self n))

theorem retains_board_agreement {d s t} (h : PoseMatches d s t) (q : Cell) :
    (step t).black (q.add d) = (step s).black q ↔ t.black (q.add d) = s.black q := by
  have he : q.add d = t.pos ↔ q = s.pos := by rw [h.pos, Cell.add_cancel]
  by_cases hc : q = s.pos <;> simp [step, h.pos, Cell.add_cancel, hc]

theorem observed_agreement {d s t} (h : PoseMatches d s t) {k : Nat}
    (bits : ∀ i, i < k → read (run t i) = read (run s i)) :
    Matches d (fun q => ∃ i, i < k ∧ q = (run s i).pos) s t := by
  have aux : ∀ i, i ≤ k → PoseMatches d (run s i) (run t i) ∧
      ∀ q, (run t i).black (q.add d) = (run s i).black q ↔
        t.black (q.add d) = s.black q := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨h, fun _ => Iff.rfl⟩
    | succ i ih =>
      intro hi
      have hi' : i < k := by omega
      obtain ⟨hp, hb⟩ := ih (Nat.le_of_lt hi')
      exact ⟨hp.step (bits i hi'), fun q => (retains_board_agreement hp q).trans (hb q)⟩
  refine ⟨h, ?_⟩
  rintro q ⟨i, hi, rfl⟩
  obtain ⟨hp, he⟩ := aux i (Nat.le_of_lt hi)
  apply (he _).mp
  simpa only [read, hp.pos] using bits i hi

theorem Matches.compose {d e A s t u} (h : Matches d A s t)
    (h' : Matches e A t u) (closed : ∀ q, A q → A (q.add d)) :
    Matches (d.add e) A s u := by
  constructor
  · exact ⟨by rw [h'.pos, h.pos, Cell.add_assoc], h'.head.trans h.head⟩
  · intro q hq
    rw [← Cell.add_assoc, h'.board _ (closed q hq), h.board _ hq]

/-- A certified period: the actual first block stays in A; its translated
    successor agrees on A; A is closed under its displacement. -/
theorem periodic_of_closed_region {s : State} {P : Nat} {d : Cell} {A : Cell → Prop}
    (positive : 0 < P) (nonzero : d ≠ ⟨0,0⟩)
    (closed : ∀ q, A q → A (q.add d))
    (visits : ∀ i, i < P → A (run s i).pos)
    (base : Matches d A s (run s P)) : Translating s := by
  have blocks : ∀ n, Matches (Cell.scale n d) A s (run s (n*P)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      intro q _
      simp
    | succ n ih =>
      have hh := ih.run visits
      have hh' := base.compose hh closed
      have key : d.add (Cell.scale n d) = Cell.scale (n+1) d := by
        cases d
        simp [Cell.add, Cell.scale, Int.add_mul, Int.add_comm]
      rw [key, ← run_add, ← Nat.succ_mul] at hh'
      exact hh'
  refine ⟨0, P, d, positive, nonzero, ?_⟩
  intro n
  let j := n / P
  let r := n % P
  have hr : r < P := Nat.mod_lt _ positive
  have hn : n = j*P+r := by
    have := Nat.mod_add_div n P
    simpa [j,r,Nat.mul_comm,Nat.add_comm] using this.symm
  have h0 := (blocks j).run (fun i hi => visits i (Nat.lt_trans hi hr))
  have h1 := (blocks (j+1)).run (fun i hi => visits i (Nat.lt_trans hi hr))
  have hnext : n+P = (j+1)*P+r := by rw [hn,Nat.succ_mul]; omega
  rw [Nat.zero_add,hnext,hn,run_add,run_add]
  refine ⟨?_, h1.head.trans h0.head.symm, (h1.read_eq (visits r hr)).trans (h0.read_eq (visits r hr)).symm⟩
  rw [h1.pos,h0.pos,Cell.add_scale_succ,Cell.moveShift]

#print axioms periodic_of_closed_region


theorem PoseMatches.run_of_bits {d s t} (h : PoseMatches d s t) {k : Nat}
    (bits : ∀ i, i < k → read (run t i) = read (run s i)) :
    ∀ i, i ≤ k → PoseMatches d (run s i) (run t i) := by
  intro i
  induction i with
  | zero => exact fun _ => h
  | succ i ih =>
    intro hi
    exact (ih (by omega)).step (bits i (by omega))

def FreshX (s : State) : Prop :=
  ∀ q, s.pos.x ≤ q.x → s.black q = false

theorem translate_after_restart {s : State} {t : Nat}
    (h : Translating (run s t)) : Translating s := by
  obtain ⟨T,P,d,hp,hd,ht⟩ := h
  refine ⟨t+T,P,d,hp,hd,?_⟩
  intro n
  have ht' := ht n
  simp only [← run_add] at ht'
  simpa only [Nat.add_assoc] using ht'

/-- The fresh-record pumping step of the speed argument. It is valid even if
    the observed common prefix is longer than the candidate period. -/
theorem fresh_record_capture {s : State} {P k : Nat} {d : Cell}
    (hP : 0 < P) (hd : 0 < d.x)
    (hpose : PoseMatches d s (run s P))
    (fresh0 : FreshX s) (fresh1 : FreshX (run s P))
    (bits : ∀ i, i < k → read (run s (P+i)) = read (run s i))
    (ahead : ∀ i, k ≤ i → i < k+P → s.pos.x ≤ (run s i).pos.x) :
    Translating s := by
  let A : Cell → Prop := fun q => (∃ i, i < k ∧ q = (run s i).pos) ∨ s.pos.x ≤ q.x
  have hb : ∀ i, i < k → read (run (run s P) i) = read (run s i) := by
    simpa only [run_add] using bits
  have ha := observed_agreement hpose hb
  have hs : ∀ i, i ≤ k → PoseMatches d (run s i) (run s (P+i)) := by
    simpa only [run_add] using hpose.run_of_bits hb
  have hv : ∀ i, i < P → A (run s i).pos := by
    intro i hi
    by_cases hk : i < k
    · exact Or.inl ⟨i,hk,rfl⟩
    · exact Or.inr (ahead i (by omega) (by omega))
  have hc : ∀ q, A q → A (q.add d) := by
    intro q hq
    rcases hq with ⟨i,hi,rfl⟩ | hq
    · have he := (hs i (by omega)).pos
      rw [← he]
      by_cases hk : P+i < k
      · exact Or.inl ⟨P+i,hk,rfl⟩
      · exact Or.inr (ahead (P+i) (by omega) (by omega))
    · right
      simp only [Cell.add_x]
      omega
  have hm : Matches d A s (run s P) := by
    refine ⟨hpose, ?_⟩
    intro q hq
    rcases hq with hq | hq
    · exact ha.board _ hq
    · have hq' : (run s P).pos.x ≤ (q.add d).x := by
        simp only [hpose.pos, Cell.add_x]
        omega
      exact (fresh1 _ hq').trans (fresh0 _ hq).symm
  have hne : d ≠ ⟨0,0⟩ := by
    intro h
    rw [h] at hd
    exact (Int.lt_irrefl 0) hd
  exact periodic_of_closed_region hP hne hc hv hm

#print axioms fresh_record_capture


def Ceiling (s : State) (F : Int) : Prop :=
  s.pos.x ≤ F ∧ ∀ q, F < q.x → s.black q = false

def roof (s : State) (F : Int) : Nat → Int
  | 0 => F
  | n+1 => max (roof s F n) (run s (n+1)).pos.x

@[simp] theorem roof_zero (s : State) (F : Int) : roof s F 0 = F := rfl
@[simp] theorem roof_succ (s : State) (F : Int) (n : Nat) :
    roof s F (n+1) = max (roof s F n) (run s (n+1)).pos.x := rfl

theorem ceiling_advance {s F} (h : Ceiling s F) :
    Ceiling (step s) (max F (step s).pos.x) := by
  refine ⟨Int.le_max_right _ _, ?_⟩
  intro q hq
  have hF : F < q.x := Int.lt_of_le_of_lt (Int.le_max_left _ _) hq
  have he : q ≠ s.pos := by
    intro he
    have eqx := congrArg Cell.x he
    have leFx := h.1
    omega
  simp [step, he, h.2 q hF]

theorem roof_valid {s F} (h : Ceiling s F) (n : Nat) : Ceiling (run s n) (roof s F n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ceiling_advance ih

theorem roof_mono_step (s : State) (F : Int) (n : Nat) :
    roof s F n ≤ roof s F (n+1) := Int.le_max_left _ _

theorem roof_mono (s : State) (F : Int) {m n : Nat} (h : m ≤ n) :
    roof s F m ≤ roof s F n := by
  induction n with
  | zero => have : m = 0 := by omega
            simp [this]
  | succ n ih =>
    by_cases h' : m ≤ n
    · exact Int.le_trans (ih h') (roof_mono_step s F n)
    · have : m = n+1 := by omega
      rw [this]
      exact Int.le_refl _

theorem roof_add (s : State) (F : Int) (m n : Nat) :
    roof s F (m+n) = roof (run s m) (roof s F m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, roof_succ, roof_succ, ih, ← run_add]
    congr 2

theorem step_x (s : State) :
    s.pos.x - 1 ≤ (step s).pos.x ∧ (step s).pos.x ≤ s.pos.x + 1 := by
  change s.pos.x - 1 ≤ s.pos.x + (s.head.turn (read s)).delta.x ∧
    s.pos.x + (s.head.turn (read s)).delta.x ≤ s.pos.x + 1
  cases s.head.turn (read s) <;> simp [Heading.delta] <;> omega

theorem travel_x (s : State) (i j : Nat) (h : i ≤ j) :
    (run s i).pos.x - ((j-i : Nat) : Int) ≤ (run s j).pos.x ∧
    (run s j).pos.x ≤ (run s i).pos.x + ((j-i : Nat) : Int) := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
    by_cases hj : i ≤ j
    · have ha := ih hj
      have hb := step_x (run s j)
      simp only [run_succ]
      omega
    · have : i = j+1 := by omega
      rw [this]
      simp

theorem first_record_fresh {s F} (h : Ceiling s F) {i : Nat}
    (record : roof s F i < (run s (i+1)).pos.x) :
    FreshX (run s (i+1)) := by
  intro q hq
  have hvalid := roof_valid h i
  have hgt : roof s F i < q.x := Int.lt_of_lt_of_le record hq
  have hn : q ≠ (run s i).pos := by
    intro he
    have := congrArg Cell.x he
    have := hvalid.1
    omega
  simpa [run_succ, step, hn] using hvalid.2 q hgt

theorem record_ceiling_step {s F} (h : Ceiling s F) (n : Nat) :
    roof s F (n+1) ≤ roof s F n + 1 := by
  have ha := (roof_valid h n).1
  have hb := (step_x (run s n)).2
  simp only [roof_succ, run_succ]
  exact Int.max_le.mpr ⟨by omega, by omega⟩

def bits (s : State) (k : Nat) : Fin k → Bool :=
  fun i => read (run s i.val)

/-- Two clean directional records with the same observed key are impossible
    on one nontranslating trajectory. Time and board cut remain physical. -/
theorem clean_record_key_injective {s : State} {t u k : Nat}
    (htu : t < u)
    (ordered : (run s t).pos.x < (run s u).pos.x)
    (f0 : FreshX (run s t)) (f1 : FreshX (run s u))
    (sameHead : (run s u).head = (run s t).head)
    (sameBits : bits (run s u) k = bits (run s t) k)
    (forward : ∀ i, t+k ≤ i → i < u+k → (run s t).pos.x ≤ (run s i).pos.x) :
    Translating s := by
  let d := (run s u).pos.sub (run s t).pos
  have hd : 0 < d.x := by simp [d, Cell.sub]; omega
  have hpos : (run s u).pos = (run s t).pos.add d := by
    have all : ∀ p q : Cell, p = q.add (p.sub q) := by
      intro p q
      cases p; cases q
      simp only [Cell.add, Cell.sub, Cell.mk.injEq]
      omega
    exact all _ _
  have hu : run (run s t) (u-t) = run s u := by
    rw [← run_add]
    congr 1
    omega
  apply translate_after_restart (t:=t)
  apply fresh_record_capture (P:=u-t) (k:=k) (d:=d) (by omega) hd
    ⟨by rw [hu,hpos], by rw [hu,sameHead]⟩ f0 (hu.symm ▸ f1)
  · intro i hi
    rw [run_add,hu]
    exact congrFun sameBits ⟨i,hi⟩
  · intro i hi hik
    rw [← run_add]
    exact forward _ (by omega) (by omega)

#print axioms clean_record_key_injective

end Langton.Velocity
