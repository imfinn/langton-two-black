import Langton.DiagonalPair

/-!
# A certificate using the critical base and a second smaller base

A cost has a leading coefficient a+bα in the real quadratic field
and an integer coefficient at the smaller base 3/2. The two tests
below bound twice the first gain and six times the second gain.
All calculations on a concrete row are over integers.
-/
namespace Langton.Diagonal.Critical

structure Cost where
  x : ℤ
  y : ℤ
  z : ℤ

noncomputable def Cost.val (e : Cost) : ℝ := e.x + e.y*alpha

structure Entry where
  word : List Bool
  cost : Cost
  down : ℕ
  up : ℕ

structure Duo where
  size : ℕ
  get : ℕ → Entry

def amp : ℤ := 12280000
def beta : ℤ := -28
def limit : ℤ := 707000000

def A (u v : Bool) (x y : Cost) :=
  (if v then y.y else 2*y.y-6*y.x) - 2*x.x - 2*(if u == v then amp else -amp)
def B (v : Bool) (x y : Cost) :=
  (if v then 2*y.x+3*y.y else 4*y.x) - 2*x.y
def C (u v : Bool) (x y : Cost) :=
  (if v then 9 else 4)*y.z - 6*x.z - 6*(if u == v then beta else -beta)

def pays (m n t : ℤ) : Prop :=
  (m = 0 ∧ n = 0 ∧ 6 ≤ t) ∨
  (2000000000 ≤ 10000*m+17807*n ∧ 2000000000 ≤ 10000*m+17808*n ∧ -300 ≤ t)

instance (m n t : ℤ) : Decidable (pays m n t) := by unfold pays; infer_instance

def price (u v : Bool) (x y : Cost) := pays (A u v x y) (B v x y) (C u v x y)

def Duo.edge (d : Duo) (w : List Bool) (y : Cost) (u v : Bool) (hint : ℕ) : Bool :=
  let j := hint / 2
  if hint % 2 == 1 then illegal ((u::w).take j)
  else decide (j < d.size) &&
    (((u::w).take (d.get j).word.length) == (d.get j).word) &&
    decide (pays (A u v (d.get j).cost y) (B v (d.get j).cost y) (C u v (d.get j).cost y))

def small (x : Cost) : Prop := |x.x| + 2*|x.y| ≤ limit ∧ |x.z| ≤ limit
instance (x : Cost) : Decidable (small x) := by unfold small; infer_instance

def Duo.check (d : Duo) (i : ℕ) : Bool :=
  let r := d.get i
  match r.word with
  | [] => false
  | v :: _ =>
    decide (small r.cost) && d.edge r.word r.cost false v r.down &&
    d.edge r.word r.cost true v r.up

def Duo.Valid (d : Duo) : Prop :=
  (1 < d.size ∧ (d.get 0).word = [false] ∧ (d.get 1).word = [true]) ∧
    ∀ i < d.size, d.check i = true

def Duo.block (d : Duo) (start n : ℕ) := (List.range n).all fun j => d.check (start+j)

theorem Duo.block_sound (d : Duo) {start n i : ℕ} (h : d.block start n) (lo : start ≤ i)
    (hi : i < start+n) : d.check i = true := by
  have a := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using a

namespace Duo

variable {d : Duo} {a b : ℤ}
def Seen (d : Duo) (a b : ℤ) (s : State) (i : ℕ) : Prop :=
  i < d.size ∧ letters a b s (d.get i).word.length = (d.get i).word

theorem begin_run (h : d.Valid) (a b : ℤ) (s : State) :
    ∃ i, d.Seen a b s i := by
  obtain ⟨hi,down,above⟩ := h.1
  cases e : up a b s.dir with
  | false =>
    refine ⟨0, by omega, ?_⟩
    simp [down, letters, e]
  | true =>
    refine ⟨1, hi, ?_⟩
    simp [above, letters, e]

private lemma take_letters (a b : ℤ) (s : State) (n m : ℕ) :
    (letters a b s n).take m = letters a b s (min n m) := by
  induction n generalizing s m with
  | zero => simp [letters]
  | succ n ih =>
    cases m with
    | zero => simp [letters]
    | succ m =>
      rw [Nat.succ_min_succ, letters, letters, List.take_succ_cons, ih]

private lemma read_edge (h : d.Valid) (s : State) {j : ℕ}
    (hj : d.Seen a b (step s) j) :
    ∃ hint, d.edge (d.get j).word
      (d.get j).cost (up a b s.dir) (up a b (step s).dir) hint = true := by
  have ok := h.2 j hj.1
  have eq := hj.2
  cases e : (d.get j).word with
  | nil => simp [Duo.check,e] at ok
  | cons v t =>
    simp only [Duo.check, e, Bool.and_eq_true] at ok
    rw [e, List.length_cons, letters, List.cons.injEq] at eq
    rw [eq.1]
    cases up a b s.dir
    · exact ⟨_,ok.1.2⟩
    · exact ⟨_,ok.2⟩

theorem prepend (h : d.Valid) (hs : Sign a b) (s : State) {j : ℕ}
    (hj : d.Seen a b (step s) j) :
    ∃ i, d.Seen a b s i ∧
      price (up a b s.dir) (up a b (step s).dir) (d.get i).cost (d.get j).cost := by
  obtain ⟨hint,ok⟩ := read_edge h s hj
  have letr : letters a b s ((d.get j).word.length + 1) =
      up a b s.dir :: (d.get j).word := by rw [letters, hj.2]
  simp only [edge, ← letr, take_letters] at ok
  split at ok
  · rw [letters_legal hs] at ok
    contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨hi,pref⟩,price⟩ := ok
    have len (s : State) (k : ℕ) : (letters a b s k).length = k := by
      induction k generalizing s <;> simp [letters, *]
    have hm := congrArg List.length pref
    rw [len] at hm
    rw [hm] at pref
    exact ⟨_,⟨hi,pref⟩,price⟩

end Duo
end Langton.Diagonal.Critical
