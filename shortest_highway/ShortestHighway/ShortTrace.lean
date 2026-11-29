import ShortestHighway.ShortWitness
import ShortestHighway.ShortCalls

namespace Highway.Crossing

open WordCriterion

/-- The retained paint after k complete excursions. Each entry uses the fixed
checker class. Its exterior board may be arbitrary because the run stops on
its first exit. Only the half-plane paint passes to the next call. -/
inductive ShortReturns (a : Dir) (c cls : Int) : Nat → (Pos → Bool) → Prop where
  | blank : ShortReturns a c cls 0 (fun _ => false)
  | returned {k} (st : State) (len : Nat)
      (prior : ShortReturns a c cls k (masked a c st.board))
      (head : st.dir = a) (seam : coord a st.pos = c)
      (parity : entryClass st.pos a = cls) (short : len < 104)
      (inside : ∀ i < len, c ≤ coord a (run st i).pos)
      (exit : coord a (run st len).pos < c) :
      ShortReturns a c cls (k+1) (masked a c (run st len).board)

/-- Semantic target of the truncated first-contact census. After up to twelve
short returns a final call spends 104 ticks inside. The filters are stated in
the entry direction's coordinates. Colors outside the requested word may take
arbitrary values. -/
def ShortCensusCandidate (P : Nat) (bits : Nat → Bool) : Prop :=
  ∃ (a : Dir) (c cls : Int) (k : Nat) (st : State) (v : Pos),
    ShortReturns a c cls k (masked a c st.board) ∧ k+1 ≤ 13 ∧
    st.dir = a ∧ coord a st.pos = c ∧ entryClass st.pos a = cls ∧
    (∀ i ≤ 104, c ≤ coord a (run st i).pos) ∧
    0 < P ∧ P ≤ 104 ∧ P % 2 = 0 ∧
    (run st P).dir = st.dir ∧ (run st P).pos = add st.pos v ∧
    2 ≤ coord a v ∧ (-coord a v ≤ coord (a.turn true) v ∧ coord (a.turn true) v ≤ coord a v) ∧
    (∀ i, i+P < 104 → readAt st (i+P) = readAt st i) ∧
    (∀ i < P, bits i = readAt st i)

private def AtPrefix (a : Dir) (c cls : Int) (s : State) (t : Nat) : Prop :=
  let inside := c ≤ coord a (run s t).pos
  let k := (admissions a s t).count c
  if inside then
    ∃ u ≤ t, ∃ j, ShortReturns a c cls j (masked a c (run s u).board) ∧ k=j+1 ∧
      (run s u).dir = a ∧ coord a (run s u).pos = c ∧
      (∀ i, u ≤ i → i ≤ t → c ≤ coord a (run s i).pos)
  else
    ShortReturns a c cls k (masked a c (run s t).board)

private theorem prefix_short {s o P v} (tr : Translates s o P v)
    (short : P ≤ 104) (a : Dir) (adv : 0 < coord a v) (c : Int)
    (h0 : coord a s.pos < c) (virgin : ∀ q, c ≤ coord a q → s.board q = false)
    (mature : ∀ t, c ≤ coord a (run s t).pos → o ≤ t) (t : Nat) :
    AtPrefix a c (entryClass s.pos s.dir) s t := by
  let cls := entryClass s.pos s.dir
  induction t with
  | zero =>
    have hb : masked a c s.board = fun _ => false := by
      funext q
      by_cases h : c ≤ coord a q <;> simp [masked,h,virgin]
    simpa [AtPrefix,run,admissions,Int.not_le.mpr h0,hb] using ShortReturns.blank (a:=a) (c:=c) (cls:=cls)
  | succ t ih =>
    let st := run s t
    unfold AtPrefix at ih ⊢
    dsimp only at ih ⊢
    rw [count_next]
    by_cases cur : c ≤ coord a st.pos
    · rw [ite_eq_left cur] at ih
      obtain ⟨u,hu,j,hist,num,heading,seam,path⟩ := ih
      have no : ¬((step st).dir = a ∧ coord a (step st).pos = c) := by
        rintro ⟨hd,hc⟩
        have aux := enter_from a st hd
        omega
      simp only [show ¬((run s (t+1)).dir = a ∧ coord a (run s (t+1)).pos = c) from no,
        ite_false,Nat.add_zero,num]
      by_cases dest : c ≤ coord a (run s (t+1)).pos
      · rw [ite_eq_left dest]
        refine ⟨u, by omega, j, hist, rfl, heading, seam, fun i hi he => ?_⟩
        by_cases atEnd : i=t+1
        · simpa only [atEnd] using dest
        · exact path i hi (by omega)
      · rw [ite_eq_right dest]
        let len := t+1-u
        have finish : u+len=t+1 := by dsimp [len]; omega
        have inner (i : Nat) (hi : i<len) : c ≤ coord a (run s (u+i)).pos :=
          path _ (by omega) (by dsimp [len] at hi; omega)
        have beyond : coord a (run s (u+len)).pos < c := by simpa only [finish] using Int.lt_of_not_ge dest
        have hlen := return_before_period tr a adv u len c (mature _ (by omega)) inner beyond
        have he : entryClass (run s u).pos a = cls := by rw [←heading]; exact run_class _ _
        have ret := ShortReturns.returned (a:=a) (c:=c) (cls:=cls) (run s u) len hist
          heading seam he (by omega)
          (fun i hi => by simpa only [←run_add] using inner i hi)
          (by simpa only [←run_add] using beyond)
        simpa only [←run_add,finish] using ret
    · rw [ite_eq_right cur] at ih
      have off := Int.lt_of_not_ge cur
      have B := exterior_mask a c st off
      change masked a c (run s (t+1)).board = _ at B
      by_cases dest : c ≤ coord a (run s (t+1)).pos
      · obtain ⟨hd,hc⟩ := approach a (run s (t+1)).dir st.pos c off dest
        change coord a (run s (t+1)).pos = c at hc
        rw [ite_eq_left dest]
        refine ⟨t+1, Nat.le_refl _,(admissions a s t).count c, ?_,by simp [hd,hc],hd,hc,fun i hi he => ?_⟩
        · rw [B]; exact ih
        · simpa only [show i=t+1 by omega] using dest
      · have no : coord a (run s (t+1)).pos ≠ c := by omega
        simpa only [ite_eq_right dest,no,and_false,ite_false,Nat.add_zero,B] using ih

/-- An actual counterexample to shortest period or equality-case uniqueness
would reach one of the admissible terminal words in the bounded-call census. -/
theorem short_candidate_of_bad {s o P v} (finite : FinitePaint s) (tr : Translates s o P v)
    (bad : P < 104 ∨ (P = 104 ∧ ¬ Standard s)) :
    ∃ bits : Nat → Bool, ShortCensusCandidate P bits ∧ competingWord P bits = true := by
  have short : P ≤ 104 := by rcases bad with h | ⟨h,_⟩ <;> omega
  obtain ⟨a,advance,dom,reach⟩ := short_low_admissions finite tr short
  -- Depth 104 forces at least 104 ticks of the currently active excursion.
  obtain ⟨c,start,stop,h0,hs,_,white,_,prior,deep,_,count⟩ :=
    reach (coord a s.pos) 104 (by decide)
  have mature (i : Nat) (inside : c ≤ coord a (run s i).pos) : o ≤ i := by
    by_cases e : i < start
    · have := prior i e; omega
    · omega
  have hpre := prefix_short tr short a (by omega) c h0 white mature stop
  unfold AtPrefix at hpre
  dsimp only at hpre
  rw [ite_eq_left (show c ≤ coord a (run s stop).pos by omega)] at hpre
  obtain ⟨u,hu,j,history,nj,hd,seam,path⟩ := hpre
  let st := run s u
  have len := travel_bound a st (stop-u)
  change coord a (run (run s u) (stop-u)).pos ≤ coord a (run s u).pos + _ at len
  rw [←run_add,show u+(stop-u)=stop by omega] at len
  have h104 : u+104 ≤ stop := by omega
  have um := mature u (by omega)
  let bits := fun i => readAt s (u+i)
  refine ⟨bits, ?_, actual_competing_word finite tr bad u um⟩
  let cls := entryClass s.pos s.dir
  refine ⟨a,c,cls,j,st,v,history,by omega,hd,seam,?_,?_,tr.positive,short,tr.parity.1,?_,?_,
    advance,dom,?_,?_⟩
  · change entryClass (run s u).pos a = _
    rw [←hd]
    exact run_class s u
  · intro i hi
    change c ≤ coord a (run (run s u) i).pos
    rw [←run_add]
    exact path _ (by omega) (by omega)
  · have h := (tr.later u um).dir_shift 0
    simpa only [Nat.add_zero,run_add s u] using h
  · have h := (tr.later u um).pos_shift 0
    simpa only [Nat.add_zero,run_add s u] using h
  · intro i _
    have h := period_reads (tr.later u um) i
    simpa only [readAt,st,←run_add,Nat.add_assoc] using h
  · intro i _
    simp only [bits,readAt,st,←run_add]

end Highway.Crossing
