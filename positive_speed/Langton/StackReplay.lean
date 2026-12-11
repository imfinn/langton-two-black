import Langton.StackRoute
import Langton.MarkersWord

/-! Small, kernel-reduced certificates for the two connectors and the
standard highway launch. A finite list records the black squares, with
no reliance on an external simulator. -/

namespace Langton.Stack

def color (L : List Point) (z : Point) := decide (z ∈ L)

def edit (L : List Point) (x : Point) :=
  if color L x then L.filter (· != x) else x :: L

theorem color_edit (L : List Point) (x z : Point) :
    color (edit L x) z = if z = x then !(color L z) else color L z := by
  by_cases he : z = x <;> by_cases hm : x ∈ L <;> simp [edit, color, he, hm]

def check (A : Point → Bool) (test : ℕ → Bool → Bool) (done : List Point → Bool)
    (q : Point) (e : Dir) : ℕ → ℕ → List Point → Point → Dir → Bool
  | 0, _, L, p, d => decide (p = q ∧ d = e) && done L
  | t+1, i, L, p, d =>
    let b := color L p
    let h := turn b d
    A p && test i b && check A test done q e t (i+1) (edit L p) (p + vec h) h

theorem checked {A test done q e t i L p d} (good : check A test done q e t i L p d)
    (s : State) (hp : s.pos = p) (hd : s.dir = d)
    (hb : ∀ z, A z → s.board z = color L z) :
    (∀ j < t, A (run s j).pos ∧ test (i+j) (read s j)) ∧
    (run s t).pos = q ∧ (run s t).dir = e ∧
    ∃ L', done L' ∧ ∀ z, A z → (run s t).board z = color L' z := by
  induction t generalizing s i L p d with
  | zero =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at good
    exact ⟨fun j hj => by omega, hp.trans good.1.1, hd.trans good.1.2, L, good.2, hb⟩
  | succ t ih =>
    simp only [check, Bool.and_eq_true] at good
    subst p d
    have bit := hb _ good.1.1
    obtain ⟨runTest, out⟩ := ih good.2 (step s) (by simp only [step,bit]) (by simp only [step,bit]) (by
      intro z hz
      simp only [step, color_edit, hb z hz])
    rw [Nat.add_comm t 1,run_add]
    refine ⟨?_,out⟩
    intro j hj
    cases j with
    | zero => exact ⟨good.1.1, by simpa [read,run,bit] using good.1.2⟩
    | succ j =>
      have h := runTest j (by omega)
      unfold read at *
      rw [Nat.add_comm j 1,run_add,show i+(1+j) = i+1+j by omega]
      exact h

def westLink (z : Point) := decide (-1 ≤ z.1 ∧ z.1 ≤ 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ 3)
def eastLink (z : Point) := decide (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 7)

theorem westPath : Route (fun z => westLink z) (0,0) .west (1,3) .east 6 false := by
  let L : List Point := [(0,1),(0,2)]
  have h : check westLink (fun i b => i != 5 || !b) (fun _ => true)
      (1,3) .east 6 0 L (0,0) .west := by decide +kernel
  refine ⟨color L, fun s hp hd hb => ?_⟩
  obtain ⟨a,b,c,_⟩ := checked h s hp hd hb
  exact ⟨fun i hi => (a i hi).1, b, c, by simpa using (a 5 (by decide)).2⟩

theorem eastPath : Route (fun z => eastLink z) (0,0) .east (-1,7) .west 14 true := by
  let L : List Point := [(0,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(0,7)]
  have h : check eastLink (fun i b => i != 13 || b) (fun _ => true)
      (-1,7) .west 14 0 L (0,0) .east := by decide +kernel
  refine ⟨color L, fun s hp hd hb => ?_⟩
  obtain ⟨a,b,c,_⟩ := checked h s hp hd hb
  exact ⟨fun i hi => (a i hi).1, b, c, by simpa using (a 13 (by decide)).2⟩

open Markers

def launchInk : List Point :=
  [(-6,1),(-5,1),(-5,2),(-4,1),(-4,3),(-3,0),(-3,3),(-2,0),(-2,2),(-1,2),(0,1),(0,2),(0,3)]

def drift : Point := (-2,2)
def front (p : Point) := decide (p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ (p.2 = 0 → -3 ≤ p.1))

def agrees (L : List Point) :=
  (launchInk ++ L.map (· - drift)).all (fun p =>
    !front p || color L (p+drift) == color launchInk p)

theorem launch_check :
    check front (fun i b => b == standardBit (80+i)) agrees
      drift .west 104 0 launchInk (0,0) .west := by
  decide +kernel

end Langton.Stack
