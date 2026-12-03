import FiveRow.Order

namespace FiveRow

abbrev Histories := ℤ → List Tx

def nextColumn (x : ℤ) (e : ℕ) : ℤ := if e < 5 then x+1 else x-1

def Enter (right : Bool) (d : ℕ) : List ℕ :=
  if decide (5 ≤ d) == right then [d] else []

def Leave (right : Bool) : Option ℕ → List ℕ
  | none => []
  | some d => if decide (d < 5) == right then [d] else []

abbrev edge (right : Bool) (ts : List Tx) := ts.flatMap (edgeEvent right)

theorem edge_cons (b : Bool) (u : Tx) (tail : List Tx) :
    edge b (u::tail) = Enter b u.input ++ (Leave b u.output ++ edge b tail) := by
  simp only [edge, List.flatMap_cons, edgeEvent, Enter, List.append_assoc]
  cases u.output <;> rfl

/-- At the current head, the incoming crossing has already taken place. -/
def pending (C : Histories) (head atCol : ℤ) (side : Bool) : List ℕ :=
  if atCol = head then
    match C atCol with
    | [] => []
    | u :: us => Leave side u.output ++ edge side us
  else edge side (C atCol)

def Balanced (C : Histories) (head : ℤ) := ∀ i,
  pending C head i true = pending C head (i+1) false

def EndsToward (x goal : ℤ) (u : Tx) : Prop :=
  (x < goal → ∃ e, u.output = some e ∧ e < 5) ∧
  (goal < x → ∃ e, u.output = some e ∧ 5 ≤ e) ∧
  (x = goal → u.output = none)

structure Cursor (C : Histories) (x goal : ℤ) : Prop where
  balanced : Balanced C x
  ordered : ∀ i, Ordered (C i)
  heads : ∀ i u us, C i = u::us → (i < x → 5 ≤ u.input) ∧ (x < i → u.input < 5)
  ends : ∀ i pre u, C i = pre ++ [u] → EndsToward i goal u

private theorem pending_pop {C : Histories} {x : ℤ} {u : Tx} {us : List Tx}
    (atHead : C x = u::us) (i : ℤ) (b : Bool) :
    pending C x i b = (if i = x then Leave b u.output else []) ++
      edge b (Function.update C x us i) := by
  by_cases hi : i = x <;> simp_all [pending, Function.update]

private theorem pending_enter {C : Histories} {x : ℤ} {u : Tx} {us : List Tx}
    (atHead : C x = u::us) (i : ℤ) (b : Bool) :
    edge b (C i) = (if i = x then Enter b u.input else []) ++ pending C x i b := by
  by_cases hi : i = x
  · subst i
    simp only [pending, if_pos rfl, atHead, edge_cons, if_true]
  · simp [pending, hi]

private theorem next_ne (x : ℤ) (e : ℕ) : nextColumn x e ≠ x := by
  unfold nextColumn
  split <;> omega

private theorem neighbor {C : Histories} {x goal : ℤ} (cur : Cursor C x goal)
    {u : Tx} {us : List Tx} (atHead : C x = u::us) {e : ℕ} (out : u.output = some e) :
    ∃ v vs, C (nextColumn x e) = v::vs ∧ v.input = e := by
  by_cases dir : e < 5
  · rw [nextColumn, if_pos dir]
    have matched := cur.balanced x
    have ne : x+1 ≠ x := by omega
    simp only [pending, if_pos rfl, atHead, out, Leave, decide_eq_true dir,
      ↓reduceIte, List.singleton_append, if_neg ne] at matched
    cases hn : C (x+1) with
    | nil => simp [hn, edge] at matched
    | cons v vs =>
      have hd := (cur.heads _ _ _ hn).2 (by omega)
      rw [hn, edge_cons] at matched
      have entry : Enter false v.input = [v.input] := by simp [Enter, Nat.not_le.mpr hd]
      rw [entry, List.singleton_append] at matched
      exact ⟨v, vs, rfl, (List.cons.inj matched).1.symm⟩
  · rw [nextColumn, if_neg dir]
    have matched := (cur.balanced (x-1)).symm
    have ne : x-1 ≠ x := by omega
    have west : 5 ≤ e := by omega
    simp only [sub_add_cancel, pending, if_pos rfl, atHead, out, Leave, decide_eq_false dir,
      ↓reduceIte, List.singleton_append, if_neg ne] at matched
    cases hn : C (x-1) with
    | nil => simp [hn, edge] at matched
    | cons v vs =>
      have hd := (cur.heads _ _ _ hn).1 (by omega)
      rw [hn, edge_cons] at matched
      have entry : Enter true v.input = [v.input] := by simp [Enter, hd]
      rw [entry, List.singleton_append] at matched
      exact ⟨v, vs, rfl, (List.cons.inj matched).1.symm⟩

private theorem prefixes (x i : ℤ) (e : ℕ) :
    (if i=x then Leave true (some e) else []) ++
        (if i=nextColumn x e then Enter true e else []) =
    (if i+1=x then Leave false (some e) else []) ++
        (if i+1=nextColumn x e then Enter false e else []) := by
  by_cases east : e < 5
  · have west : ¬ 5 ≤ e := by omega
    simp [Leave, Enter, east, west, nextColumn]
  · have west : 5 ≤ e := by omega
    simp [Leave, Enter, east, west, nextColumn]
    split_ifs <;> simp_all; omega

private theorem cursor_step {C : Histories} {x goal : ℤ} (cur : Cursor C x goal)
    {u : Tx} {us : List Tx} (atHead : C x = u::us) {e : ℕ} (out : u.output = some e)
    {v : Tx} {vs : List Tx} (atNext : C (nextColumn x e) = v::vs) (row : v.input = e) :
    Cursor (Function.update C x us) (nextColumn x e) goal := by
  let C' := Function.update C x us
  have atNext' : C' (nextColumn x e) = v::vs := by simpa [C', next_ne] using atNext
  constructor
  · intro i
    have matched := cur.balanced i
    rw [pending_pop atHead, pending_pop atHead, pending_enter atNext' i true,
      pending_enter atNext' (i+1) false, ← List.append_assoc, ← List.append_assoc,
      out, row, prefixes] at matched
    exact List.append_cancel_left matched
  · intro i
    by_cases eq : i = x
    · subst i
      simp only [Function.update_self]
      have ord := cur.ordered x
      rw [atHead] at ord
      cases us with
      | nil => trivial
      | cons t ts => exact ord.2
    · simpa [Function.update_of_ne eq] using cur.ordered i
  · intro i z zs hz
    by_cases eq : i = x
    · subst i
      simp only [Function.update_self] at hz
      have ord := cur.ordered x
      rw [atHead, hz] at ord
      obtain ⟨f, hf, side⟩ := ord.1
      rw [out, Option.some.injEq] at hf
      subst f
      unfold nextColumn
      split <;> constructor <;> intro h <;> omega
    · rw [Function.update_of_ne eq] at hz
      have hs := cur.heads i z zs hz
      unfold nextColumn
      split <;> constructor <;> intro h
      all_goals first | exact hs.1 (by omega) | exact hs.2 (by omega)
  · intro i pre last h
    by_cases eq : i = x
    · subst i
      simp only [Function.update_self] at h
      exact cur.ends x (u::pre) last (by rw [atHead,h]; rfl)
    · rw [Function.update_of_ne eq] at h
      exact cur.ends i pre last h

theorem balanced_of_edges {C : Histories} {x : ℤ} {u : Tx} {us : List Tx}
    (atHead : C x = u :: us) (east : u.input < 5)
    (h : ∀ i, (if i+1=x then u.input :: rightEdge (C i) else rightEdge (C i)) =
      leftEdge (C (i+1))) : Balanced C x := by
  intro i
  have he := h i
  change (if i+1=x then u.input :: edge true (C i) else edge true (C i)) =
    edge false (C (i+1)) at he
  rw [pending_enter atHead i true, pending_enter atHead (i+1) false] at he
  have west : ¬5 ≤ u.input := by omega
  by_cases hi : i+1=x <;> simpa [hi, Enter, west] using he

private theorem split_last {α : Type} {xs : List α} (hn : xs ≠ []) :
    ∃ p u, xs = p ++ [u] := by
  exact ⟨xs.dropLast, xs.getLast hn, (List.dropLast_append_getLast hn).symm⟩

private theorem nonempty_edge {xs : List Tx} {p : List Tx} {u : Tx} {e : ℕ}
    (hl : xs = p ++ [u]) (out : u.output = some e) (b : Bool)
    (dir : decide (e < 5) = b) : edge b xs ≠ [] := by
  rw [hl]
  simp [edge, List.flatMap_append, edgeEvent, out, dir]

private theorem cursor_exit {C : Histories} {x goal : ℤ} (cur : Cursor C x goal)
    {u : Tx} {us : List Tx} (atHead : C x = u::us) (out : u.output = none) :
    x = goal ∧ ∀ i, Function.update C x us i = [] := by
  have last : us = [] := by
    cases us with
    | nil => rfl
    | cons t ts =>
      have ord := cur.ordered x
      rw [atHead] at ord
      obtain ⟨e, he, _⟩ := ord.1
      simp [out] at he
  subst us
  have ends := cur.ends x [] u (by simpa using atHead)
  have xg : x = goal := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with lt | gt
    · obtain ⟨e, he, _⟩ := ends.1 lt
      simp [out] at he
    · obtain ⟨e, he, _⟩ := ends.2.1 gt
      simp [out] at he
  refine ⟨xg, ?_⟩
  subst goal
  let C' := Function.update C x ([] : List Tx)
  change ∀ i, C' i = []
  have matched (i : ℤ) : edge true (C' i) = edge false (C' (i+1)) := by
    have h := cur.balanced i
    rw [pending_pop atHead, pending_pop atHead, out] at h
    simpa [Leave, C'] using h
  have center : C' x = [] := by simp [C']
  have leftward (n : ℕ) : C' (x - n) = [] := by
    induction n with
    | zero => simpa using center
    | succ n ih =>
      let i := x - (↑(n+1):ℤ)
      have ix : i < x := by dsimp [i]; omega
      have near : i+1 = x-n := by dsimp [i]; omega
      change C' i = []
      by_contra hn
      obtain ⟨p, v, hv⟩ := split_last hn
      have hh : C i = p ++ [v] := by simpa [C', Function.update_of_ne ix.ne] using hv
      obtain ⟨e, he, dir⟩ := (cur.ends i p v hh).1 ix
      have active := nonempty_edge hv he true (by simp [dir])
      simp [matched i, near, ih, edge] at active
  have rightward (n : ℕ) : C' (x + n) = [] := by
    induction n with
    | zero => simpa using center
    | succ n ih =>
      let i := x + (↑(n+1):ℤ)
      have xi : x < i := by dsimp [i]; omega
      have near : x+n+1 = i := by dsimp [i]; omega
      change C' i = []
      by_contra hn
      obtain ⟨p, v, hv⟩ := split_last hn
      have hh : C i = p ++ [v] := by simpa [C', Function.update_of_ne xi.ne'] using hv
      obtain ⟨e, he, dir⟩ := (cur.ends i p v hh).2.1 xi
      have active := nonempty_edge hv he false (by simp [Nat.not_lt.mpr dir])
      have eq := matched (x+n)
      rw [near, ih] at eq
      exact active eq.symm
  intro i
  by_cases hi : i < x
  · convert leftward (x-i).toNat using 2; omega
  · convert rightward (i-x).toNat using 2; omega

def Legal : ℕ → List Tx → Prop
  | _, [] => True
  | m, u::us => (move m u.input).2 = u.output ∧ Legal (move m u.input).1 us

theorem replay_legal (m : ℕ) (w : List ℕ) : Legal m (replay m w).2 := by
  induction w generalizing m with
  | nil => trivial
  | cons d ds ih => exact ⟨rfl, ih _⟩

/-- A complete first-exit execution. Each horizontal arrival starts one column visit.
The final visit leaves vertically after one update. All earlier visits take two updates. -/
inductive ColumnRun (region : Finset ℤ) (terminal : ℤ) (finalDigit : ℕ) :
    (ℤ → ℕ) → ℤ → ℕ → ℕ → Prop where
  | exit {mask x d} (inside : x ∈ region) (goal : x = terminal) (finalEntry : d = finalDigit)
      (out : (move (mask x) d).2 = none) : ColumnRun region terminal finalDigit mask x d 1
  | step {mask x d e k} (inside : x ∈ region) (out : (move (mask x) d).2 = some e)
      (later : ColumnRun region terminal finalDigit (Function.update mask x (move (mask x) d).1)
        (nextColumn x e) e k) : ColumnRun region terminal finalDigit mask x d (k+2)

def budget (region : Finset ℤ) (C : Histories) := ∑ i ∈ region, (C i).length

private theorem budget_pop {region : Finset ℤ} {C : Histories} {x : ℤ} {u : Tx} {us : List Tx}
    (hi : x ∈ region) (atHead : C x = u :: us) :
    budget region C = budget region (Function.update C x us) + 1 := by
  let C' := Function.update C x us
  have er : ∑ i ∈ region.erase x, (C i).length = ∑ i ∈ region.erase x, (C' i).length := by
    apply Finset.sum_congr rfl
    intro i mem
    simp [C', Function.update_of_ne (Finset.mem_erase.mp mem).1]
  have old := Finset.sum_erase_add region (fun i => (C i).length) hi
  have new := Finset.sum_erase_add region (fun i => (C' i).length) hi
  dsimp only at old new
  rw [atHead, List.length_cons, er] at old
  have sz : (C' x).length = us.length := by simp [C']
  rw [sz] at new
  change (∑ i ∈ region, (C i).length) = (∑ i ∈ region, (C' i).length) + 1
  omega

/-- Realize compatible local histories as a single chronological ant execution. -/
theorem join {region : Finset ℤ} {mask : ℤ → ℕ} {C : Histories} {x goal : ℤ}
    {u : Tx} {us : List Tx} {fd : ℕ} (cur : Cursor C x goal) (atHead : C x = u::us)
    (finalEntry : ∀ p v, C goal = p ++ [v] → v.input = fd)
    (legal : ∀ i, Legal (mask i) (C i)) (support : ∀ i, i ∉ region → C i = []) :
    ColumnRun region goal fd mask x u.input (2 * budget region C - 1) := by
  have hi : x ∈ region := by
    by_contra hn
    simpa [atHead] using support x hn
  have legalHead := legal x
  rw [atHead] at legalHead
  have len := budget_pop hi atHead
  cases out : u.output with
  | none =>
    obtain ⟨hg, rem⟩ := cursor_exit cur atHead out
    have zero : budget region (Function.update C x us) = 0 := by simp [budget, rem]
    have one : 2 * budget region C - 1 = 1 := by omega
    rw [one]
    have hu : us = [] := by simpa using rem x
    exact .exit hi hg (finalEntry [] u (by simp [← hg, atHead, hu])) (legalHead.1.trans out)
  | some e =>
    obtain ⟨v,vs,hn,hd⟩ := neighbor cur atHead out
    let C' := Function.update C x us
    let mask' := Function.update mask x (move (mask x) u.input).1
    have next : C' (nextColumn x e) = v :: vs := by simpa [C', next_ne] using hn
    have sl (i : ℤ) : Legal (mask' i) (C' i) := by
      by_cases h : i=x
      · subst i
        simpa [mask', C'] using legalHead.2
      · simpa [mask', C', Function.update_of_ne h] using legal i
    have ss (i : ℤ) (h : i ∉ region) : C' i = [] := by
      have ne : i ≠ x := by rintro rfl; contradiction
      simpa [C', Function.update_of_ne ne] using support i h
    have inside : nextColumn x e ∈ region := by
      by_contra h
      simpa [next] using ss _ h
    have pos := budget_pop inside next
    have sf (p : List Tx) (z : Tx) (hz : C' goal = p ++ [z]) : z.input = fd := by
      by_cases h : goal = x
      · subst goal
        simp [C'] at hz
        exact finalEntry (u::p) z (by rw [atHead,hz]; rfl)
      · exact finalEntry p z (by simpa [C', Function.update_of_ne h] using hz)
    have rec := join (cursor_step cur atHead out hn hd) next sf sl ss
    rw [hd] at rec
    have sz : 2 * budget region C - 1 = (2 * budget region C' - 1)+2 := by
      change budget region C = budget region C' + 1 at len
      omega
    rw [sz]
    exact .step hi (legalHead.1.trans out) rec
termination_by budget region C
decreasing_by
  change budget region (Function.update C x us) < budget region C
  omega

end FiveRow
