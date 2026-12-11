import Langton.Core

/-!
A route fixes the paint only at possible read positions. Its last landing is
allowed to be outside that region. This makes two disjoint routes composable
without assumptions on either spent board.
-/

namespace Langton.Stack

def Rect (x y w h : ℤ) (p : Point) : Prop :=
  x ≤ p.1 ∧ p.1 < x+w ∧ y ≤ p.2 ∧ p.2 < y+h

def Route (A : Point → Prop) (p : Point) (d : Dir) (q : Point) (e : Dir)
    (t : ℕ) (last : Bool) : Prop :=
  ∃ b : Point → Bool, ∀ s : State, s.pos = p → s.dir = d →
    (∀ z, A z → s.board z = b z) →
    (∀ i < t, A (run s i).pos) ∧ (run s t).pos = q ∧ (run s t).dir = e ∧
    read s (t-1) = last

theorem untouched {s : State} {z : Point} {t : ℕ}
    (h : ∀ i < t, (run s i).pos ≠ z) :
    (run s t).board z = s.board z := by
  induction t with
  | zero => rfl
  | succ i ih =>
    simp only [run, step, if_neg (Ne.symm (h i (by omega)))]
    exact ih fun j hj => h j (by omega)

variable {A B C : Point → Prop} {p q r : Point} {d e f : Dir} {t u : ℕ} {a b : Bool}

theorem Route.grow (h : Route A p d q e t a) (sub : ∀ z, A z → B z) :
    Route B p d q e t a := by
  obtain ⟨ink,hr⟩ := h
  refine ⟨ink, fun s hp hd hb => ?_⟩
  obtain ⟨path,last⟩ := hr s hp hd (fun z hz => hb z (sub z hz))
  exact ⟨fun i hi => sub _ (path i hi), last⟩

theorem Route.join (h : Route A p d q e t a) (k : Route B q e r f u b)
    (pos : 0 < u) (dis : ∀ z, A z → B z → False) :
    Route (fun z => A z ∨ B z) p d r f (t+u) b := by
  classical
  obtain ⟨ink,h₁⟩ := h
  obtain ⟨more,h₂⟩ := k
  refine ⟨fun z => if A z then ink z else more z, fun s hp hd hb => ?_⟩
  obtain ⟨path,hq,he,_⟩ := h₁ s hp hd (fun z hz => by simpa [hz] using hb z (.inl hz))
  have hs : ∀ z, B z → (run s t).board z = more z := by
    intro z hz
    have na : ¬ A z := fun ha => dis z ha hz
    rw [untouched (s:=s) (z:=z) (t:=t) (fun j hj hjz => na (hjz ▸ path j hj))]
    simpa [na] using hb z (.inr hz)
  obtain ⟨path₂,hr,hf,hl⟩ := h₂ _ hq he hs
  refine ⟨?_, by rw [run_add]; exact hr, by rw [run_add]; exact hf, ?_⟩
  · intro i hi
    by_cases hit : i < t
    · exact .inl (path i hit)
    · rw [show i = t + (i-t) by omega, run_add]
      exact .inr (path₂ _ (by omega))
  · unfold read at *
    rwa [show t+u-1 = t+(u-1) by omega, run_add]

def shift (v : Point) (s : State) : State :=
  ⟨fun z => s.board (z+v), s.pos-v, s.dir⟩

theorem shift_run (v : Point) (s : State) (i : ℕ) :
    run (shift v s) i = shift v (run s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, ih, run]
    generalize run s i = c
    simp only [shift, step, sub_add_cancel, State.mk.injEq]
    refine ⟨?_, by abel, trivial⟩
    funext z
    simp [eq_sub_iff_add_eq]

theorem Route.move (h : Route A p d q e t a) (v : Point) :
    Route (fun z => A (z-v)) (p+v) d (q+v) e t a := by
  obtain ⟨ink,hr⟩ := h
  refine ⟨fun z => ink (z-v), fun s hp hd hb => ?_⟩
  obtain ⟨path,final,dir,hl⟩ := hr (shift v s) (by simp [shift, hp]) hd (by
    intro z hz
    simpa [shift] using hb (z+v) (by simpa using hz))
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · have h := path i hi; rw [shift_run] at h; exact h
  · rw [shift_run] at final
    exact sub_eq_iff_eq_add.mp final
  · rw [shift_run] at dir
    exact dir
  · unfold read at hl; rw [shift_run] at hl; simpa [shift, read] using hl

def opposite : Dir → Dir
  | .east => .west | .west => .east | .north => .south | .south => .north

def half (v : Point) (s : State) : State :=
  ⟨fun z => s.board (v-z), v-s.pos, opposite s.dir⟩

theorem half_run (v : Point) (s : State) (i : ℕ) :
    run (half v s) i = half v (run s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, ih, run]
    generalize run s i = c
    have ho (a : Bool) (g : Dir) : turn a (opposite g) = opposite (turn a g) := by
      cases a <;> cases g <;> rfl
    have hv (g : Dir) : vec (opposite g) = -vec g := by cases g <;> rfl
    simp only [half, step, sub_sub_cancel, ho, hv, State.mk.injEq]
    refine ⟨?_, by abel, trivial⟩
    funext z
    simp only [show z = v-c.pos ↔ v-z = c.pos by
      constructor <;> intro heq
      · rw [heq, sub_sub_cancel]
      · rw [←heq,sub_sub_cancel]]

theorem Route.rotate (h : Route A p d q e t a) (v : Point) :
    Route (fun z => A (v-z)) (v-p) (opposite d) (v-q) (opposite e) t a := by
  obtain ⟨ink,hr⟩ := h
  have oo (g : Dir) : opposite (opposite g) = g := by cases g <;> rfl
  refine ⟨fun z => ink (v-z), fun s hp hd hb => ?_⟩
  obtain ⟨path,final,dir,hl⟩ := hr (half v s) (by simp [half, hp]) (by simp [half, hd, oo]) (by
    intro z hz
    simpa [half] using hb (v-z) (by simpa using hz))
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · have h := path i hi; rw [half_run] at h; exact h
  · rw [half_run] at final
    simpa [half] using congrArg (v - ·) final
  · rw [half_run] at dir
    simpa [half, oo] using congrArg opposite dir
  · unfold read at hl; rw [half_run] at hl; simpa [half, read] using hl

end Langton.Stack
