import ShortestHighway.KernelContact

/-! A checked initial segment of the census has a global ant-theoretic consequence.
The cutoff determined by K admissions is P < 8*K+4. The witness construction
tracks the actual number K through the remote-cut and rotation steps. -/
namespace Highway.Census.KernelContact
open Crossing Crossing.Prefix WordCriterion

private theorem crosses_slowly (a : Dir) (s : State) (t : Nat) :
    coord a (run s (t+1)).pos ≤ coord a (run s t).pos + 1 := by
  change coord a ((run s (t+1)).dir.move (run s t).pos) ≤ _
  cases a <;> cases (run s (t+1)).dir <;> simp [coord,Dir.move] <;> omega

theorem travel_bound (a : Dir) (s : State) (t : Nat) :
    coord a (run s t).pos ≤ coord a s.pos + (t : Int) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have h := crosses_slowly a s t
    omega

private theorem first_true (Q : Nat → Prop) (n : Nat) (h : Q n) :
    ∃ t ≤ n, Q t ∧ ∀ j < t, ¬ Q j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h' : ∃ j < n, Q j
    · obtain ⟨j,hj,hQ⟩ := h'
      obtain ⟨k,hk,hQk,hfirst⟩ := ih j hj hQ
      exact ⟨k,by omega,hQk,hfirst⟩
    · exact ⟨n,Nat.le_refl _,h,fun j hj hQ => h' ⟨j,hj,hQ⟩⟩

private theorem first_at_cut (a : Dir) (s : State) (c : Int) (n : Nat)
    (h0 : coord a s.pos < c) (hn : c ≤ coord a (run s n).pos) :
    ∃ t ≤ n, coord a (run s t).pos = c ∧ ∀ j < t, coord a (run s j).pos < c := by
  obtain ⟨t,ht,high,below⟩ := first_true (fun j => c ≤ coord a (run s j).pos) n hn
  have lt (j : Nat) (hj : j < t) := Int.lt_of_not_ge (below j hj)
  refine ⟨t,ht,?_,lt⟩
  cases t with
  | zero => exact False.elim ((Int.not_le.mpr h0) high)
  | succ t => have z := lt t (by omega)
              have h := crosses_slowly a s t
              omega

private theorem admissions_mono (a : Dir) (s : State) (c : Int) (t n : Nat) (h : t ≤ n) :
    (admissions a s t).count c ≤ (admissions a s n).count c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    specialize ih (by omega)
    rw [←Nat.add_assoc,admissions]
    split
    · rw [List.count_cons]; split <;> omega
    · exact ih

private theorem limited_admissions {s o P v} (K : Nat) (finite : FinitePaint s) (tr : Translates s o P v)
    (short : P<8*K+4) :
    ∃ a : Dir, 2 ≤ coord a v ∧ (-coord a v ≤ coord (a.turn true) v ∧
      coord (a.turn true) v ≤ coord a v) ∧
    ∀ (m depth : Int), 0 ≤ depth →
      ∃ (c : Int) (start stop : Nat), m < c ∧ o ≤ start ∧ start ≤ stop ∧
      (∀ q, c ≤ coord a q → s.board q = false) ∧
      coord a (run s start).pos = c ∧ (∀ t < start, coord a (run s t).pos < c) ∧
      coord a (run s stop).pos = c+depth ∧
      (∀ t < stop, coord a (run s t).pos < c+depth) ∧
      (admissions a s stop).count c ≤ K := by
  obtain ⟨a,ha,dom⟩ := dominant_coordinate finite tr
  refine ⟨a,ha,dom,?_⟩
  intro m depth positive
  obtain ⟨seed,hs,hb⟩ := finite_bound finite a
  let M := max m (seed+(o:Int))
  have M1 : m ≤ M := Int.le_max_left _ _
  have M2 : seed+(o:Int) ≤ M := Int.le_max_right _ _
  have reach : ∃ (t : Nat) (c : Int), M < c ∧ c+depth ≤ coord a (run s t).pos ∧
      (admissions a s t).count c ≤ K := by
    apply Classical.byContradiction
    intro no
    have fa := affine_of_admissions_axis (s := s) (count := K+1) (depth := depth) a M
      (fun t c above deep => Nat.le_of_not_gt (fun low => no ⟨t,c,above,by omega,by omega⟩))
    have bad := slope_of_affine tr a _ fa
    have twice := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*((K+1 : Nat):Int)-2 by omega)
    omega
  obtain ⟨t,c,hc,deep,low⟩ := reach
  obtain ⟨stop,hto,hD,priorD⟩ := first_at_cut a s (c+depth) t (by omega) deep
  obtain ⟨start,hts,hS,priorS⟩ := first_at_cut a s c stop (by omega) (by omega)
  have bound := travel_bound a s start
  refine ⟨c,start,stop,by omega,by omega,hts,?_,hS,priorS,hD,priorD,?_⟩
  · intro q hq
    cases e : s.board q with
    | false => rfl
    | true => have := hb q e; omega
  · exact Nat.le_trans (admissions_mono a s c stop t hto) low

private def LimitedCandidate (K P : Nat) (bits : Nat → Bool) : Prop :=
  ∃ (a : Dir) (c cls : Int) (k : Nat) (st : State) (v : Pos),
    ShortReturns a c cls k (masked a c st.board) ∧ k+1 ≤ K ∧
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

private theorem limited_candidate {s o P v} {K : Nat} (small : P<8*K+4) (finite : FinitePaint s) (tr : Translates s o P v)
    (bad : P < 104 ∨ (P = 104 ∧ ¬ Standard s)) :
    ∃ bits : Nat → Bool, LimitedCandidate K P bits ∧ competingWord P bits = true := by
  have short : P ≤ 104 := by rcases bad with h | ⟨h,_⟩ <;> omega
  obtain ⟨a,advance,dom,reach⟩ := limited_admissions K finite tr small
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

private def LimitedCentered (K P : Nat) (bits : Nat → Bool) : Prop :=
  ∃ (k : Nat) (st : State), ShortReturns .east 0 1 k (masked .east 0 st.board) ∧ k+1 ≤ K ∧
    st.dir = .east ∧ st.pos = (0,0) ∧
    (∀ i ≤ 104, 0 ≤ (run st i).pos.1) ∧
    0 < P ∧ P ≤ 104 ∧ P % 2 = 0 ∧ (run st P).dir = .east ∧
    2 ≤ (run st P).pos.1 ∧ (-(run st P).pos.1 ≤ (run st P).pos.2 ∧ (run st P).pos.2 ≤ (run st P).pos.1) ∧
    (∀ i, i+P < 104 → readAt st (i+P) = readAt st i) ∧ (∀ i < P, bits i = readAt st i)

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

private theorem limited_center {K P bits} (h : LimitedCandidate K P bits) : LimitedCentered K P bits := by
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

/-- K certified admissions exclude every period below 8*K+4 for K ≤ 12. -/
theorem period_of_coverage {K : Nat} (hk : K≤12) (cover : CoverageTo K)
    {s o P v} (finite : FinitePaint s) (tr : Translates s o P v) : 8*K+4 ≤ P := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨bits,candidate,hb⟩ := limited_candidate small finite tr (Or.inl (by omega))
  obtain ⟨k,st,history,budget,hd,hp,inside,positive,short,evenP,_,_,_,echo,reads⟩ :=
    limited_center candidate
  have ok := cover _ _ history (by omega) hd hp inside
  let code := packReads (WordCriterion.readAt st) 104
  have bit (i : Nat) (hi : i<104) : code.testBit i = WordCriterion.readAt st i := by
    simp [code,packReads_bit,hi]
  have hfail := endsOkay_excludes (reads := bits) ok positive short evenP
    (fun i hi => (bit _ hi).trans ((echo i hi).trans (bit _ (by omega)).symm))
    (fun i hi => (bit _ (by omega)).trans (reads i hi).symm)
  simp_all

end Highway.Census.KernelContact
