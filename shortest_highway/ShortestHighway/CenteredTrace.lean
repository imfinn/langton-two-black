import ShortestHighway.ShortTrace
import ShortestHighway.OraclePrefix

namespace Highway.Crossing

open Prefix WordCriterion

/-- Standard axes for the bounded census, with final entry at the origin facing
east. The entrance class in ShortReturns forces every prior inlet row even. -/
def CenteredCandidate (P : Nat) (bits : Nat → Bool) : Prop :=
  ∃ (k : Nat) (st : State), ShortReturns .east 0 1 k (masked .east 0 st.board) ∧ k+1 ≤ 13 ∧
    st.dir = .east ∧ st.pos = (0,0) ∧
    (∀ i ≤ 104, 0 ≤ (run st i).pos.1) ∧
    0 < P ∧ P ≤ 104 ∧ P % 2 = 0 ∧ (run st P).dir = .east ∧
    2 ≤ (run st P).pos.1 ∧ (-(run st P).pos.1 ≤ (run st P).pos.2 ∧ (run st P).pos.2 ≤ (run st P).pos.1) ∧
    (∀ i, i+P < 104 → readAt st (i+P) = readAt st i) ∧ (∀ i < P, bits i = readAt st i)

theorem centered_inlet_even (p : Pos) (hx : coord .east p = 0) :
    entryClass p .east = 1 ↔ p.2 % 2 = 0 := by
  simp only [coord] at hx
  change (p.1 + p.2 + 1) % 2 = 1 ↔ _
  rw [hx]; constructor <;> intro h <;> omega

private def centered (a : Dir) (c y : Int) (p : Pos) : Pos :=
  ((localPos a c p).1,(localPos a c p).2-y)

private def source (a : Dir) (c y : Int) (q : Pos) : Pos := place a c (q.1,q.2+y)

private theorem source_centered (a : Dir) (c y : Int) (p : Pos) :
    source a c y (centered a c y p) = p := by
  simp only [source,centered,Int.sub_add_cancel]; exact inv_place a c p

private theorem centered_source (a : Dir) (c y : Int) (q : Pos) :
    centered a c y (source a c y q) = q := by simp [source,centered,inv_local]

private theorem to_centered_eq (a : Dir) (c y : Int) (q p : Pos) :
    source a c y q = p ↔ q = centered a c y p := by
  constructor
  · rintro rfl; rw [centered_source]
  · rintro rfl; exact source_centered .. 

private def rebase (a : Dir) (c y : Int) (s : State) : State :=
  ⟨centered a c y s.pos,localDir a s.dir,s.board ∘ source a c y⟩

private theorem rebase_step (a : Dir) (c y : Int) (s : State) :
    rebase a c y (step s) = step (rebase a c y s) := by
  have hm (p : Pos) (d : Dir) : centered a c y (d.move p) = (localDir a d).move (centered a c y p) := by
    simp only [centered,norm_move]
    cases localDir a d <;> apply Prod.ext <;> simp [Dir.move] <;> omega
  simp only [rebase,step,Function.comp_apply,source_centered,norm_turn,hm,State.mk.injEq,true_and]
  funext q
  simp only [Function.comp_apply,to_centered_eq]; rfl

private theorem rebase_run (a : Dir) (c y : Int) (s : State) (n : Nat) :
    run (rebase a c y s) n = rebase a c y (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih => change step (run _ n) = _; rw [ih,←rebase_step]; rfl

private theorem rebase_read (a : Dir) (c y : Int) (s : State) (n : Nat) :
    readAt (rebase a c y s) n = readAt s n := by
  unfold readAt
  rw [rebase_run]
  change (run s n).board (source a c y (centered a c y (run s n).pos)) = _
  rw [source_centered]

private theorem mask_pull (a : Dir) (c y : Int) (B : Pos → Bool) :
    (masked a c B) ∘ source a c y = masked .east 0 (B ∘ source a c y) := by
  funext q
  have eq : coord a (source a c y q) = c+q.1 := by cases a <;> simp [source,place,coord]
  change (if c ≤ coord a (source a c y q) then B (source a c y q) else false) =
    if 0 ≤ q.1 then B (source a c y q) else false
  rw [eq]
  by_cases e : 0 ≤ q.1
  · simp only [ite_eq_left e, ite_eq_left (show c ≤ c+q.1 by omega)]
  · simp only [ite_eq_right e, ite_eq_right (show ¬ c ≤ c+q.1 by omega)]

private theorem centered_class (a : Dir) (c : Int) (p q : Pos)
    (hp : coord a p=c) (hq : coord a q=c) (h : entryClass p a = entryClass q a) :
    entryClass (centered a c (localPos a c q).2 p) .east = 1 := by
  cases a <;> simp [coord,localPos,centered,entryClass,Dir.horizontal] at * <;> omega

private theorem center_returns {a c cls k B} (h : ShortReturns a c cls k B)
    (origin : Pos) (hx : coord a origin = c) (hc : entryClass origin a = cls) :
    ShortReturns .east 0 1 k (B ∘ source a c (localPos a c origin).2) := by
  let y := (localPos a c origin).2
  induction h with
  | blank => exact ShortReturns.blank
  | returned st len prior hd seam parity short inside exit ih =>
    have hD : (rebase a c y st).dir = .east := by
      change localDir a st.dir = .east
      rw [hd]; cases a <;> rfl
    have hP : coord .east (rebase a c y st).pos = 0 := by
      change (localPos a c st.pos).1 = 0
      rw [local_x,seam]; omega
    have hC := centered_class a c st.pos origin seam hx (parity.trans hc.symm)
    rw [mask_pull] at ih ⊢
    have xx (i : Nat) : coord .east (run (rebase a c y st) i).pos = coord a (run st i).pos - c := by
      rw [rebase_run]; exact local_x ..
    have ret := ShortReturns.returned (rebase a c y st) len ih hD hP hC short
      (fun i hi => by rw [xx]; have := inside i hi; omega)
      (by rw [xx]; omega)
    rw [rebase_run] at ret
    exact ret

theorem center_candidate {P bits} (h : ShortCensusCandidate P bits) : CenteredCandidate P bits := by
  obtain ⟨a,c,cls,k,st,v,history,budget,hd,seam,parity,inside,positive,short,evenP,
    finalD,finalP,adv,dom,repeatBits,words⟩ := h
  let y := (localPos a c st.pos).2
  let normalized := rebase a c y st
  have his := center_returns history st.pos seam parity
  rw [mask_pull] at his
  have hD : normalized.dir = .east := by
    change localDir a st.dir = .east
    rw [hd]; cases a <;> rfl
  have hpos : (run normalized P).pos = (coord a v,coord (a.turn true) v) := by
    change (run (rebase a c y st) P).pos = _
    rw [rebase_run]; change centered a c y (run st P).pos = _
    rw [finalP]; unfold centered y
    cases a <;> apply Prod.ext <;> simp [localPos,coord,add,Dir.turn] at * <;> omega
  refine ⟨k,normalized,his,budget,hD,?_,?_,positive,short,evenP,?_,?_,?_,?_,?_⟩
  · apply Prod.ext <;> simp [normalized,rebase,centered,local_x,seam,y]
  · intro i hi
    change 0 ≤ (run (rebase a c y st) i).pos.1
    rw [rebase_run]; change 0 ≤ (localPos a c (run st i).pos).1
    rw [local_x]; have := inside i hi; omega
  · change (run (rebase a c y st) P).dir = _
    rw [rebase_run]; change localDir a (run st P).dir = _
    rw [finalD]; exact hD
  · rw [hpos]; exact adv
  · rw [hpos]; exact dom
  · simpa only [normalized,rebase_read] using repeatBits
  · simpa only [normalized,rebase_read] using words

/-- Translate board rows so that the inlet at row y moves to row zero. -/
def rowShift (y : Int) (B : Pos → Bool) : Pos → Bool :=
  fun q => B (q.1,q.2+y)

/-- Fresh call at the origin with the retained area to its east. -/
def inlet (B : Pos → Bool) : State := ⟨(0,0),.east,B⟩

private def rightView (s : State) : State := { s with board := masked .east 0 s.board }

private theorem view_step (s : State) (hin : 0 ≤ s.pos.1) :
    step (rightView s) = rightView (step s) := by
  have h : masked .east 0 s.board s.pos = s.board s.pos := by simp [masked,coord,hin]
  simp only [rightView,step,h,State.mk.injEq,true_and]
  funext q
  by_cases eq : q=s.pos
  · subst q; simp [masked,coord,hin]
  · simp [masked,eq]

private theorem view_run (s : State) (n : Nat) (hin : ∀ i < n, 0 ≤ (run s i).pos.1) :
    run (rightView s) n = rightView (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (run _ n) = _
    rw [ih (fun i hi => hin i (by omega)),view_step _ (hin n (by omega))]
    rfl

private theorem shift_center (y : Int) (B : Pos → Bool) :
    B ∘ source .east 0 y = rowShift y B := by
  funext p; simp [source,place,rowShift]

private theorem shift_then_unshift (y : Int) (B : Pos → Bool) :
    rowShift (-y) (rowShift y B) = B := by
  funext q; change B (q.1,q.2+ -y+y) = B q
  rw [show q.2+ -y+y = q.2 by omega]

/-- Sound induction rule for ledger implementations. A verifier can accept
only centered calls over a masked board. Each actual returning call has
exactly that form after a common even translation and restriction to x≥0. -/
theorem short_returns_induction {R : Nat → (Pos → Bool) → Prop}
    (blank : R 0 (fun _ => false))
    (shift : ∀ k B y, y%2=0 → R k B → R k (rowShift y B))
    (returned : ∀ k B len, k < 12 → R k B → len < 104 →
      (∀ i<len, 0 ≤ (run (inlet B) i).pos.1) →
      (run (inlet B) len).pos.1 < 0 → R (k+1) (run (inlet B) len).board)
    {k B} (history : ShortReturns .east 0 1 k B) (hk : k ≤ 12) : R k B := by
  induction history with
  | blank => exact blank
  | @returned prevCount st len prior hd seam parity short inside exit ih =>
    let y := st.pos.2
    let norm := rebase .east 0 y st
    let base := rowShift y (masked .east 0 st.board)
    have even : y%2=0 := (centered_inlet_even _ seam).mp parity
    have he : (-y)%2=0 := by omega
    have old := shift prevCount _ _ even (ih (by omega))
    have initial : inlet base = rightView norm := by
      have pos : norm.pos = (0,0) := by
        change st.pos.1=0 at seam
        apply Prod.ext <;> simp [norm,rebase,centered,localPos,y,seam]
      have dir : norm.dir = .east := hd
      have board : masked .east 0 norm.board = base := by
        have p := mask_pull .east 0 y st.board
        rw [shift_center,shift_center] at p
        change masked .east 0 (st.board ∘ source .east 0 y) = base
        rw [shift_center]; exact p.symm
      simp only [inlet,rightView,pos,dir,board]
    have nx (i : Nat) : (run norm i).pos.1 = (run st i).pos.1 := by
      change (run (rebase .east 0 y st) i).pos.1 = _
      rw [rebase_run]; simp [rebase,centered,localPos]
    have sim (i : Nat) (hi : i ≤ len) : run (inlet base) i = rightView (run norm i) := by
      rw [initial,view_run]
      exact fun j hj => by rw [nx]; exact inside j (by omega)
    have pre (i : Nat) (hi : i < len) : 0 ≤ (run (inlet base) i).pos.1 := by
      rw [sim i (by omega)]; change 0 ≤ (run norm i).pos.1; rw [nx]; exact inside i hi
    have stop : (run (inlet base) len).pos.1 < 0 := by
      rw [sim len (Nat.le_refl _)]; change (run norm len).pos.1 < 0; rw [nx]; exact exit
    have result := returned prevCount base len (by omega) old short pre stop
    rw [sim _ (Nat.le_refl _)] at result
    change R (prevCount+1) (masked .east 0 (run (rebase .east 0 y st) len).board) at result
    rw [rebase_run] at result
    change R _ (masked .east 0 ((run st len).board ∘ source .east 0 y)) at result
    rw [←mask_pull,shift_center] at result
    simpa only [shift_then_unshift] using shift (prevCount+1) _ _ he result

/-- The terminal call can be simulated on the retained paint alone. A model
which represents the final retained board may directly inspect these reads. -/
theorem terminal_right_view (st : State) (hd : st.dir = .east) (hp : st.pos = (0,0))
    (h : ∀ i ≤ 104, 0 ≤ (run st i).pos.1) (i : Nat) (hi : i ≤ 104) :
    let B := masked .east 0 st.board
    (run (inlet B) i).pos = (run st i).pos ∧
    (run (inlet B) i).dir = (run st i).dir ∧
    readAt (inlet B) i = readAt st i := by
  have init : inlet (masked .east 0 st.board) = rightView st := by simp [inlet,rightView,hp,hd]
  have same := view_run st i (fun j hj => h j (by omega))
  dsimp only
  rw [init]
  have read : readAt (rightView st) i = readAt st i := by
    unfold readAt
    rw [same]
    change masked .east 0 (run st i).board (run st i).pos = _
    simp [masked,coord,h i hi]
  exact ⟨by rw [same]; rfl,by rw [same]; rfl,read⟩

end Highway.Crossing
