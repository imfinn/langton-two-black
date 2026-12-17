import Langton.B92Source

/-!
# Inverse pure roles have bounded whole periods

An inverse pure role has no outgoing matched versions to other roles.
The reverse return clock bounds the wait at every White write by
induction from the highest ranks down. Use a padded segment of the
actual inverse ant so that all its Black reads have earlier writers,
even when the corresponding eraser comes after the cut. A finite mask
then realizes the entire signed past. The period bound is the same as
for forward sources.
-/

namespace Langton.F63.B92.Replay
open Filter Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
variable (h : Replay A x)

/-- No outgoing family means there is a finite upper bound on the
forward offset to this particular mate in sufficiently late replays. -/
private theorem upper_lag (w : Word) (no : h.role (w*star) ≤ h.role w) :
    ∃ d : ℕ, ∀ᶠ i in atTop, h.time i (w*star) < h.time i w + d := by
  have not_far : ¬ Far x w (w*star) := fun f => not_lt_of_ge no ((h.less _ _).mpr f)
  unfold Far at not_far
  push_neg at not_far
  obtain ⟨d,bad⟩ := not_far
  refine ⟨d,?_⟩
  filter_upwards [h.gap w (w*star) d] with i e
  exact lt_of_not_ge (mt e.mpr bad)

/-- Bound the life of a version starting at this call if its rank is
among the top j. The bound is independent of its individual lag. -/
private theorem inverse_young (w : Word)
    (no : ∀ u, h.role u = h.role w → h.role (u*star) ≤ h.role u) (j : ℕ) :
    ∀ᶠ i in atTop, (h.vert i w).w = h.time i w + 1 →
      k ≤ (A (h.n i)).ρ (h.vert i w) + j →
      (h.vert i w).r ≤ (h.vert i w).w + bound (raceClock R k) R j := by
  induction j generalizing w with
  | zero =>
    filter_upwards [h.at_vertex w] with i atw
    have := (A (h.n i)).ranked.1 _ atw.1
    omega
  | succ j ih =>
    obtain ⟨d,lag⟩ := h.upper_lag w (no w rfl)
    have obs := (eventually_all_finset (range d)).mpr fun t _ =>
      (h.ztime w (t:ℤ)).and ((h.good (w*tick^(t:ℤ))).and
        (ih (w*tick^(t:ℤ)) (fun u e => no u (e.trans (h.zrole _ _)))))
    filter_upwards [h.at_vertex w,h.endpoints w,lag,obs] with i atw ends later known
    intro iw high
    let a := A (h.n i)
    let I := h.vert i w
    let t := h.time i w
    let r := h.time i (w*star)
    have m : I ∈ a.S := atw.1
    have order := (a.sound _ m).order
    change I.w = t+1 at iw
    change k ≤ a.ρ I + (j+1) at high
    have ir : I.r = r+1 := by
      change (I.w = t+1 ∧ I.r = r+1) ∨ (I.r = t+1 ∧ I.w = r+1) at ends
      omega
    have lt : r < a.T := (h.idx i (w*star)).isLt
    change r < t+d at later
    have dates (u : ℕ) (l : t ≤ u) (b : u ≤ r) :
        ∃ v : Word, h.time i v = u ∧ Has a.S u ∧
          ((h.vert i v).w = u+1 → k ≤ a.ρ (h.vert i v) + j →
            (h.vert i v).r ≤ (h.vert i v).w + bound (raceClock R k) R j) := by
      obtain ⟨date,good,young⟩ := known (u-t) (mem_range.mpr (by omega))
      have e : h.time i (w*tick^((u-t:ℕ):ℤ)) = u := by unfold t at *; omega
      rw [e] at good young
      exact ⟨_,e,good.1,young⟩
    have cover (u : ℕ) (l : t ≤ u) (b : u ≤ r) : Has a.S u := (dates u l b).choose_spec.2.1
    have clock := (effective_clock R k a.c a.T a.S a.ρ a.sound a.ranked
      t r (by omega) lt cover).2
    change I.r ≤ I.w + bound (raceClock R k) R (j+1)
    rw [bound]
    by_contra! big
    obtain ⟨J,s,e,long,u,l,b,ju⟩ := next_arrow clock a.sound (threshold (raceClock R k) R j)
      iw ir m lt (fun u l b => cover _ l.le b.le) (by omega)
    have := a.ranked.2 _ m _ s e
    obtain ⟨v,date,_,young⟩ := dates u l.le b.le
    have fix : h.vert i v = J := a.unique (i:=h.idx i v) s (.inl (ju.trans (congrArg Nat.succ date.symm)))
    rw [fix] at young
    exact long ⟨a.full _ s, young ju (by omega)⟩

/-- Physical reverse reading at i steps before the last forward call. -/
private theorem read_inverse (s : State) (a i : ℕ) (hi : i ≤ a) :
    read (inverse (run s (a+1))) i = !(read s (a-i)) := by
  unfold read
  rw [inverse_run _ _ _ hi,run,inverse_pos]
  simp [inverse,step]

/-- A rank-uniform waiting time puts each future eraser of a White write
within a fixed distance in the replay. -/
theorem inverse_paid (w : Word)
    (no : ∀ u, h.role u = h.role w → h.role (u*star) ≤ h.role u) :
    ∀ᶠ i in atTop, read (A (h.n i)).c (h.time i w) = false →
      ∃ r : ℕ, h.time i w < r ∧ r ≤ h.time i w + sourceRadius R k ∧
        (run (A (h.n i)).c r).pos = (run (A (h.n i)).c (h.time i w)).pos := by
  filter_upwards [h.inverse_young w no k,h.good w] with i young covered
  intro white
  let a := A (h.n i)
  let I := h.vert i w
  have atw := a.chosen (h.idx i w) covered.1
  have m : I ∈ a.S := atw.1
  have good := a.sound _ m
  obtain ⟨site,write,_⟩ := atCall good (h.idx i w).isLt atw.2
  have iw := write white
  have small : I.r ≤ I.w + sourceRadius R k := young iw (by omega)
  have order := good.order
  have lim := (a.full _ m).2
  change I.w = h.time i w+1 at iw
  refine ⟨I.r-1,by omega,by omega,?_⟩
  exact (good.eraser _ (by omega) (by omega)).1.trans site.symm

/-- Start the inverse ant at a later cut than the one of interest.
Padding by b calls provides earlier reverse visits even to cells whose
original erasers fall strictly after the cut. -/
private theorem clip_inverse (c : State) (a b n : ℕ) (lim : n ≤ a)
    (paid : ∀ t, t ≤ a → a < t+n → read c t = false →
      ∃ r : ℕ, t < r ∧ r ≤ t+b ∧ (run c r).pos = (run c t).pos) :
    let s := inverse (run c (a+1))
    Prefix s (launch b (encode b s)) n := by
  let u := inverse (run c (a+b+1))
  have e : run u b = inverse (run c (a+1)) := by
    unfold u
    rw [inverse_run _ _ _ (by omega),Nat.add_sub_cancel]
  dsimp only
  rw [← e]
  apply clip_paid
  intro i l h col
  unfold u at *
  rw [read_inverse _ _ _ (by omega),Bool.not_eq_true'] at col
  obtain ⟨r,lt,bound,site⟩ := paid (a+b-i) (by omega) (by omega) col
  refine ⟨a+b-r,by omega,by omega,?_⟩
  rw [inverse_run_pos _ _ _ (by omega),inverse_run_pos _ _ _ (by omega),
    show a+b-(a+b-r) = r by omega]
  exact site

/-- The inverse letter uses the opposite outgoing heading and the
complement of the forward pre-read color. -/
noncomputable def backLetter (x : Film) (v : Word) : Dir × Bool :=
  (left (left (hd x (v*tick))), !(x (v,.black)))

theorem replay_backLetter (w : Word) (n : ℕ) :
    ∀ᶠ i in atTop, letter (inverse (run (A (h.n i)).c (h.time i w + 1))) n =
      backLetter x (w*tick^(-(n:ℤ))) := by
  let v := w*tick^(-(n:ℤ))
  filter_upwards [h.ztime w (-(n:ℤ)),h.tick_time v,h.color v,h.direction (v*tick)]
    with i date next paint dir
  have eq : h.time i w-n = h.time i v := by unfold v; omega
  have le : n ≤ h.time i w := by omega
  unfold letter
  rw [read_inverse _ _ _ le,inverse_run _ _ _ le,eq,paint,← next]
  exact Prod.ext (congrArg (fun d => left (left d)) dir) rfl

/-- One finite launch realizes the entire inverse signed future. -/
theorem inverse_mask (w : Word)
    (no : ∀ u, h.role u = h.role w → h.role (u*star) ≤ h.role u) :
    ∃ m : Mask (sourceRadius R k), ∀ n : ℕ,
      letter (launch (sourceRadius R k) m) n = backLetter x (w*tick^(-(n:ℤ))) := by
  apply one_launch
  intro n
  have obs := (eventually_all_finset (range n)).mpr fun j _ =>
    (h.ztime w (-(j:ℤ))).and ((h.replay_backLetter w j).and
      (h.inverse_paid (w*tick^(-(j:ℤ))) (fun u e => no u (e.trans (h.zrole _ _)))))
  obtain ⟨i,left,known⟩ := ((h.ztime w (-(n:ℤ))).and obs).exists
  have lim : n ≤ h.time i w := by omega
  let c := (A (h.n i)).c
  let s := inverse (run c (h.time i w+1))
  have fit : Prefix s (launch (sourceRadius R k) (encode (sourceRadius R k) s)) n := by
    apply clip_inverse c _ _ _ lim
    intro t l u
    obtain ⟨date,_,paid⟩ := known (h.time i w-t) (mem_range.mpr (by omega))
    have e : h.time i (w*tick^(-((h.time i w-t:ℕ):ℤ))) = t := by omega
    rw [e] at paid
    exact paid
  refine ⟨encode _ s,?_⟩
  intro j hj
  exact (prefix_letter fit hj).symm.trans (known j (mem_range.mpr hj)).2.1

/-- The reverse word has a whole period from a finite set of launch masks. -/
theorem backLetter_period (w : Word)
    (no : ∀ u, h.role u = h.role w → h.role (u*star) ≤ h.role u) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Q R k ∧ ∀ z : ℤ,
      backLetter x (w*tick^(z+p)) = backLetter x (w*tick^z) := by
  have masks (z : ℤ) := h.inverse_mask (w*tick^(-z)) (fun u e => no u (e.trans (h.zrole _ _)))
  choose code eq using masks
  rw [Q,← card_masks]
  let f (z : ℤ) := backLetter x (w*tick^(-z))
  have same (a b : ℤ) (e : code a = code b) (n : ℕ) : f (a+n) = f (b+n) := by
    have l := eq a n
    have r := eq b n
    rw [e] at l
    simpa only [f,neg_add,zpow_add,←mul_assoc] using l.symm.trans r
  obtain ⟨p,hp,hq,per⟩ := finite_futures f code same
  refine ⟨p,hp,hq,fun z => ?_⟩
  have pe := (per (-(z+p))).symm
  dsimp only [f] at pe
  rwa [neg_neg,show -(-(z+p)+p)=z by omega] at pe

/-- Recover the original signed calendar, including pre-turn heading. -/
theorem inverse_signed_period (w : Word)
    (no : ∀ u, h.role u = h.role w → h.role (u*star) ≤ h.role u) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Q R k ∧ ∀ z : ℤ,
      signed x (w*tick^(z+p)) = signed x (w*tick^z) := by
  obtain ⟨p,hp,hq,per⟩ := h.backLetter_period w no
  refine ⟨p,hp,hq,fun z => Prod.ext ?_ ?_⟩
  · have inj : Function.Injective (fun d : Dir => left (left d)) := by
      intro d e
      cases d <;> cases e <;> decide
    apply inj
    have eq := congrArg Prod.fst (per (z-1))
    simp only [backLetter,mul_assoc,←zpow_add_one,sub_add_cancel,
      show z-1+p+1=z+p by omega] at eq
    exact eq
  · have eq := congrArg Prod.snd (per z)
    simpa [backLetter,signed] using eq

/-- A sink's positions translate on all integer dates with the same
uniform period bound as the corresponding forward-source theorem. -/
theorem inverse_period (w : Word)
    (no : ∀ u, h.role u = h.role w → h.role (u*star) ≤ h.role u) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Q R k ∧ ∃ e : Point, ∀ z : ℤ,
      pos x (w*tick^(z+p)) = pos x (w*tick^z) + e := by
  obtain ⟨p,hp,hq,per⟩ := h.inverse_signed_period w no
  let f (z : ℤ) := pos x (w*tick^z)
  let d (z : ℤ) := f (z+p)-f z
  have step (z : ℤ) : f (z+1) = f z + vec (hd x (w*tick^(z+1))) := by
    simp only [f,zpow_add_one,← mul_assoc,h.step_eq (w*tick^z)]
  have same (z : ℤ) : d (z+1) = d z := by
    have dir : hd x (w*tick^(z+1+p)) = hd x (w*tick^(z+1)) := congrArg Prod.fst (per _)
    unfold d
    rw [add_right_comm z,step (z+p),step z,add_right_comm z,dir,add_sub_add_right_eq_sub]
  refine ⟨p,hp,hq,d 0,fun z => ?_⟩
  have all : d z = d 0 := by
    induction z using Int.induction_on with
    | hz => rfl
    | hp i ih => exact (same _).trans ih
    | hn i ih =>
      have e := same (-(i:ℤ)-1)
      rw [sub_add_cancel] at e
      exact e.symm.trans ih
  change f (z+p) = f z + d 0
  rw [← all]
  dsimp only [d]
  abel

end Langton.F63.B92.Replay
