import Langton.Velocity.Theorem

/-! Uniform-in-start-time extension of the finite pilot argument, with a
    computable (very loose) modulus. The launch annulus is measured from
    the initial pose, not the head at the beginning of each window. -/
open Finset Classical

namespace Langton.Velocity.Window51
noncomputable section

def pilotNext (q B : Nat) : Nat :=
  let k := 2*(q+3)*(B+B)
  let C := B+B+k+4*2^k
  (2*(q+3)*C+1)*B

def pilotLen : Nat → Nat
  | 0 => 1
  | q+1 => pilotNext q (pilotLen q)

def cutoff (k : Nat) : Nat := 2*(k*pilotLen (4*k))

private theorem improve_arithmetic {q R n err Z : Nat}
    (hzero : (q+2)*R+2*Z ≤ 2*n)
    (hgain : R ≤ err+Z)
    (herr : (q+3)*err ≤ n) : (q+3)*R ≤ 2*n := by
  have hh : (q+4)*R ≤ 2*(n+err) := by
    simp only [Nat.add_mul, Nat.mul_add] at *
    omega
  have hm := Nat.mul_le_mul_left (q+3) hh
  have hy : (q+4)*((q+3)*R) ≤ (q+4)*(2*n) := by
    nlinarith only [hm,herr]
  exact Nat.le_of_mul_le_mul_left hy (by omega : 0 < q+4)

/-- If a uniform bound is available at one block length, long enough
    windows improve that bound. All retained blocks are actual portions of
    the trajectory: no deleted segment is spliced into the run. -/
private theorem improve_explicit {q B : Nat} (hB : 0 < B) (p : Pilot (q+2) B) :
    0 < pilotNext q B ∧ Pilot (q+3) (pilotNext q B) := by
  let k := (2*(q+3))*(B+B)
  let C := B+B+k+4*2^k
  let m := 2*(q+3)*C+1
  let n := m*B
  have hm : 0 < m := by dsimp [m]; omega
  have hn : 0 < n := Nat.mul_pos hm hB
  refine ⟨hn,?_⟩
  intro s F hc hnt
  let a := #(slow s F n (B+B) k)
  let Z := B * #(flat s F B m)
  have cover := level_cover s F n (B+B) k
  have hshort := short_count (n:=n) (k:=k) hc
  have hgood := good_count (n:=n) (k:=k) hc hnt
  have hdirty := dirty_count (m:=m) (k:=k) hc hB
  have hcover : gain s F n ≤ C+a+Z := by
    unfold C a Z
    rw [Nat.mul_comm B]
    change #(dirty s F n (B+B) k) ≤ #(flat s F B m)*B at hdirty
    omega
  have hcost := weighted_block_budget hc hnt p m
  have hzero : (q+2)*gain s F n+2*Z ≤ 2*n := by
    simpa only [Z,n,Nat.mul_assoc] using hcost
  have hslow : a*k ≤ n*(B+B) := slow_count (n:=n) (k:=k) hc (by omega)
  have hsl : 2*(q+3)*a ≤ n := by
    have a' : (B+B)*(2*(q+3)*a) ≤ (B+B)*n := by
      simpa only [k,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hslow
    exact Nat.le_of_mul_le_mul_left a' (by omega : 0 < B+B)
  have hn' : 2*(q+3)*C ≤ n := by
    have he : m ≤ n := Nat.le_mul_of_pos_right m hB
    dsimp [m] at he
    omega
  have herr : (q+3)*(C+a) ≤ n := by
    rw [Nat.mul_add]
    simp only [Nat.mul_assoc] at hn' hsl
    omega
  exact improve_arithmetic hzero hcover herr

theorem pilotLen_spec (q : Nat) : 0 < pilotLen q ∧ Pilot (q+2) (pilotLen q) := by
  induction q with
  | zero =>
    refine ⟨by decide,?_⟩
    intro s F hc _
    have h := gain_le hc 1
    change 2*gain s F 1 ≤ 2*1
    omega
  | succ q ih =>
    obtain ⟨hB,h⟩ := ih
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using improve_explicit hB h

theorem frontier_at_cutoff (k : Nat) : ∀ s F n,
    Ceiling s F → ¬ Translating s → cutoff k ≤ n → k*gain s F n ≤ n := by
  let B := pilotLen (4*k)
  obtain ⟨hB,hp⟩ : 0 < B ∧ Pilot (4*k+2) B := pilotLen_spec (4*k)
  intro s F n hc hnt hn
  change 2*(k*B) ≤ n at hn
  let m := n/B
  let u := n%B
  have huu : u < B := Nat.mod_lt _ hB
  have he : n = m*B+u := by
    simpa [m,u,Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div n B).symm
  have hs := weighted_block_budget hc hnt hp m
  have hmain : 2*(k*gain s F (m*B)) ≤ m*B := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hs
    omega
  have hg := gain_add s F (m*B) u
  have ht := gain_le (roof_valid hc (m*B)) u
  have hu := Nat.mul_le_mul_left k (Nat.le_trans ht (Nat.le_of_lt huu))
  rw [he,hg,Nat.mul_add]
  omega


/-- No minimum length: complete blocks pay at the pilot rate, and only the
    final residual interval pays unit cost. A measured or sharper proven
    pilot may replace the explicit recursively constructed one. -/
theorem all_length_pilot {c B : Nat} (hp : Pilot c B) {s : State} {F : Int}
    (hc : Ceiling s F) (hnt : ¬ Translating s) (a n : Nat) :
    c*((gain s F (a+n)-gain s F a) - n%B) ≤ 2*((n/B)*B) := by
  rw [gain_add, Nat.add_sub_cancel_left]
  let w := run s a
  let A := roof s F a
  have hw : Ceiling w A := roof_valid hc a
  have hnt' : ¬ Translating w := not_translating_restart hnt a
  let m := n/B
  let u := n%B
  have he : m*B+u = n := by
    simpa [m,u,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n B
  have hg := gain_add w A (m*B) u
  rw [he] at hg
  have ht := gain_le (roof_valid hw (m*B)) u
  have hz : gain w A n-u ≤ gain w A (m*B) := by omega
  have hs := weighted_block_budget hw hnt' hp m
  exact (Nat.mul_le_mul_left _ hz).trans ((Nat.le_add_right _ _).trans hs)

theorem all_length_explicit {s : State} {F : Int} (hc : Ceiling s F)
    (hnt : ¬ Translating s) (a n q : Nat) :
    (q+2)*((gain s F (a+n)-gain s F a) - n%(pilotLen q)) ≤
      2*((n/(pilotLen q))*(pilotLen q)) :=
  all_length_pilot (pilotLen_spec q).2 hc hnt a n

/-- Historical frontier increment, not head displacement through old paint. -/
theorem window_gain {s : State} {F : Int} (hc : Ceiling s F) (hnt : ¬ Translating s)
    (a n k : Nat) (hn : cutoff k ≤ n) :
    k * (gain s F (a+n) - gain s F a) ≤ n := by
  rw [gain_add]
  simpa only [Nat.add_sub_cancel_left] using
    frontier_at_cutoff k (run s a) (roof s F a) n (roof_valid hc a)
      (not_translating_restart hnt a) hn

/-- An independently selected physical ceiling is also allowed at the restart. -/
theorem fresh_window {s : State} (hnt : ¬ Translating s) (a n k : Nat) {U : Int}
    (hc : Ceiling (run s a) U) (hn : cutoff k ≤ n) :
    k*gain (run s a) U n ≤ n :=
  frontier_at_cutoff k _ _ _ hc (not_translating_restart hnt a) hn

def rad (p : Cell) : Nat := max p.x.natAbs p.y.natAbs

theorem rad_step (s : State) : rad (step s).pos ≤ rad s.pos+1 := by
  unfold rad
  have hx := (step_x s)
  have hy := (step_x (rotate s))
  rw [← rotate_step] at hy
  simp only [rotate,Cell.spin] at hy
  omega

/-- Head and live ink lie in the closed square about the origin. -/
def Box (s : State) (r : Nat) : Prop :=
  rad s.pos ≤ r ∧ ∀ q, s.black q = true → rad q ≤ r

theorem Box.step {s : State} {r : Nat} (h : Box s r)
    (hp : rad (Langton.Velocity.step s).pos ≤ r) : Box (Langton.Velocity.step s) r := by
  refine ⟨hp,?_⟩
  intro q hq
  by_cases he : q=s.pos
  · simpa [he] using h.1
  · exact h.2 q (by simpa [Langton.Velocity.step,he] using hq)

theorem box_along {s : State} {r n : Nat} (hs : Box s r)
    (hh : ∀ i, i ≤ n → rad (run s i).pos ≤ r) : Box (run s n) r := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    exact (ih (fun i hi => hh i (by omega))).step (hh _ le_rfl)

theorem Box.rotate {s : State} {r : Nat} (h : Box s r) : Box (Langton.Velocity.rotate s) r := by
  have hr (p : Cell) : rad p.spin = rad p := by simp [rad,Cell.spin,max_comm]
  refine ⟨(hr _).trans_le h.1,?_⟩
  intro q hb
  have hq := h.2 q.unspin hb
  simpa only [← hr q.unspin,Cell.spin_unspin] using hq

theorem Box.ceiling {s : State} {r : Nat} (h : Box s r) : Ceiling s r := by
  have hh := h.1
  unfold rad at hh
  refine ⟨by omega, ?_⟩
  intro q hq
  cases hb : s.black q
  · rfl
  · have hz := h.2 q hb
    unfold rad at hz
    omega

theorem box_eventual {s : State} (hf : FiniteSeed s) : ∃ R, ∀ r ≥ R, Box s r := by
  obtain ⟨b,hb⟩ := hf
  refine ⟨max b (rad s.pos),?_⟩
  intro r hr
  refine ⟨by omega,?_⟩
  intro q hq
  have := hb q hq
  unfold rad
  omega

inductive Side | east | north | west | south

def facing (v : Side) (s : State) : State :=
  match v with
  | .east => s
  | .north => rotate s
  | .west => rotate (rotate s)
  | .south => rotate (rotate (rotate s))

theorem facing_run (v : Side) (s : State) (n : Nat) :
    facing v (run s n) = run (facing v s) n := by
  cases v <;> simp only [facing,rotate_run]

theorem facing_box (v : Side) {s : State} {r : Nat} (h : Box s r) : Box (facing v s) r := by
  cases v
  exacts [h,h.rotate,h.rotate.rotate,h.rotate.rotate.rotate]

theorem facing_nontranslator (v : Side) {s : State} (hnt : ¬ Translating s) :
    ¬ Translating (facing v s) := by
  intro ht
  cases v
  exacts [hnt ht,hnt (translating_of_rotate ht),
    hnt (translating_of_rotate (translating_of_rotate ht)),
    hnt (translating_of_rotate (translating_of_rotate (translating_of_rotate ht)))]

theorem active_side (s : State) : ∃ v, (rad s.pos : Int) = (facing v s).pos.x := by
  by_cases hxy : s.pos.y.natAbs ≤ s.pos.x.natAbs
  · rw [rad,max_eq_left hxy]
    by_cases hp : 0 ≤ s.pos.x
    · exact ⟨.east,by simp [facing,Int.natAbs_of_nonneg hp]⟩
    · refine ⟨.west,?_⟩
      change _ = -s.pos.x
      omega
  · rw [rad,max_eq_right (by omega)]
    by_cases hp : 0 ≤ s.pos.y
    · exact ⟨.north,by simp [facing,rotate,Cell.spin,Int.natAbs_of_nonneg hp]⟩
    · refine ⟨.south,?_⟩
      change _ = -s.pos.y
      omega

/-- Every intermediate fresh excursion in an arbitrary long window pays
    against that *same* window, even if its hitting subinterval is short.
    The side may differ from window to window. -/
theorem any_box_excursion {s : State} (hnt : ¬ Translating s) {a n r k : Nat}
    (hb : Box (run s a) r) (hn : cutoff k ≤ n) (i : Nat) (hi : i ≤ n) :
    k*(rad (run s (a+i)).pos - r) ≤ n := by
  obtain ⟨v,hv⟩ := active_side (run s (a+i))
  let w := facing v (run s a)
  have hc : Ceiling w r := (facing_box v hb).ceiling
  have hnw : ¬ Translating w := facing_nontranslator v (not_translating_restart hnt a)
  have hface : facing v (run s (a+i)) = run w i := by rw [run_add,facing_run]
  rw [hface] at hv
  have hr := (roof_valid hc i).1
  have hg := gain_cast w r i
  have hdi : rad (run s (a+i)).pos - r ≤ gain w r i := by omega
  exact (Nat.mul_le_mul_left k (hdi.trans (gain_mono w r hi))).trans
    (frontier_at_cutoff k _ _ _ hc hnw hn)

/-- Historical square hull, initialized around both the seed and the head. -/
def boxRoof (s : State) (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => max (boxRoof s r n) (rad (run s (n+1)).pos)

theorem boxRoof_valid {s : State} {r : Nat} (hb : Box s r) (a : Nat) :
    Box (run s a) (boxRoof s r a) := by
  induction a with
  | zero => exact hb
  | succ a ih =>
    let u := boxRoof s r (a+1)
    have hl : boxRoof s r a ≤ u := le_max_left _ _
    have hprev : Box (run s a) u := ⟨ih.1.trans hl,fun q hq => (ih.2 q hq).trans hl⟩
    exact hprev.step (le_max_right _ _)

theorem boxRoof_endpoint (s : State) (r a n : Nat) :
    boxRoof s r (a+n) = boxRoof s r a ∨
    ∃ i, i ≤ n ∧ boxRoof s r (a+n) = rad (run s (a+i)).pos := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Nat.add_succ,boxRoof]
    by_cases h : rad (run s (a+n+1)).pos ≤ boxRoof s r (a+n)
    · rw [max_eq_left h]
      rcases ih with hh|⟨i,hi,he⟩
      · exact Or.inl hh
      · exact Or.inr ⟨i,by omega,he⟩
    · rw [max_eq_right (by omega)]
      exact Or.inr ⟨n+1,le_rfl,rfl⟩

theorem historical_square_window {s : State} (hnt : ¬ Translating s) {r : Nat} (hb : Box s r)
    (a n k : Nat) (hn : cutoff k ≤ n) :
    k*(boxRoof s r (a+n)-boxRoof s r a) ≤ n := by
  rcases boxRoof_endpoint s r a n with he|⟨i,hi,he⟩
  · simp [he]
  · rw [he]
    exact any_box_excursion hnt (boxRoof_valid hb a) hn i hi

/-- Lower bound on wall time for any endpoint beyond a known live box;
    in particular it is not tied to a single preferred ray. -/
theorem box_crossing {s : State} (hnt : ¬ Translating s) {a n r d k : Nat}
    (hb : Box (run s a) r) (hout : r+d ≤ rad (run s (a+n)).pos)
    (hd : cutoff k ≤ d) : k*d ≤ n := by
  obtain ⟨v,hv⟩ := active_side (run s (a+n))
  let w := facing v (run s a)
  have hc : Ceiling w r := (facing_box v hb).ceiling
  have hnw : ¬ Translating w := facing_nontranslator v (not_translating_restart hnt a)
  have hface : facing v (run s (a+n)) = run w n := by rw [run_add,facing_run]
  rw [hface] at hv
  have hr := (roof_valid hc n).1
  have hg := gain_cast w r n
  have hdi : d ≤ gain w r n := by omega
  have hn := gain_le hc n
  exact (Nat.mul_le_mul_left k hdi).trans (frontier_at_cutoff k _ _ _ hc hnw (by omega))

def Unbounded (s : State) : Prop := ∀ r : Nat, ∃ n, r ≤ rad (run s n).pos

def tau {s : State} (hu : Unbounded s) (r : Nat) : Nat := Nat.find (hu r)

theorem tau_spec {s : State} (hu : Unbounded s) (r : Nat) :
    r ≤ rad (run s (tau hu r)).pos := Nat.find_spec (hu r)

theorem tau_min {s : State} (hu : Unbounded s) {r i : Nat} (hi : i < tau hu r) :
    rad (run s i).pos < r := Nat.lt_of_not_ge (Nat.find_min (hu r) hi)

theorem tau_mono {s : State} (hu : Unbounded s) {r t : Nat} (h : r ≤ t) :
    tau hu r ≤ tau hu t := Nat.find_min' (hu r) (h.trans (tau_spec hu t))

theorem tau_box {s : State} (hu : Unbounded s) {r : Nat} (hb : Box s r) :
    Box (run s (tau hu r)) r := by
  apply box_along hb
  intro i hi
  by_cases h : i < tau hu r
  · exact (tau_min hu h).le
  · have hi' : i = tau hu r := by omega
    cases i with
    | zero => exact hb.1
    | succ i =>
      have hprev := tau_min hu (show i < tau hu r by omega)
      have hstep := rad_step (run s i)
      rw [← run_succ] at hstep
      omega

/-- Original chronological duration from first hitting r to first hitting
    2r; total time since launch is not used in its place. -/
def annulusTime {s : State} (hu : Unbounded s) (r : Nat) := tau hu (2*r)-tau hu r

theorem doubling_bound {s : State} (hnt : ¬ Translating s) (hu : Unbounded s) {k r : Nat}
    (hs : Box s r) (hcut : cutoff k ≤ r) : k*r ≤ annulusTime hu r := by
  have hm := tau_mono hu (show r ≤ 2*r by omega)
  have he : tau hu r + annulusTime hu r = tau hu (2*r) := by unfold annulusTime; omega
  exact box_crossing hnt (tau_box hu hs) (by rw [he]; have := tau_spec hu (2*r); omega) hcut

/-- Reciprocal-free divergence of the dyadic crossing time divided by r.
    Unboundedness is explicit, not deduced from the pilot or assumed of a
    modified trajectory. -/
theorem annulus_superlinear {s : State} (hs : FiniteSeed s)
    (hnt : ¬ Translating s) (hu : Unbounded s) :
    ∀ k : Nat, ∃ R, ∀ r ≥ R, k*r ≤ annulusTime hu r := by
  obtain ⟨b,hb⟩ := box_eventual hs
  intro k
  refine ⟨max b (cutoff k),?_⟩
  intro r hr
  exact doubling_bound hnt hu (hb _ (le_of_max_le_left hr)) (le_of_max_le_right hr)

/-- A passive shift of coordinates. Neither the path nor its chronology
    changes. The old coordinate of rebased cell q is q+z. -/
def rebase (z : Cell) (s : State) : State :=
  ⟨s.pos.sub z, s.head, fun q => s.black (q.add z)⟩

private theorem sub_add_back (p z : Cell) : (p.sub z).add z = p := by
  cases p; cases z; simp [Cell.sub,Cell.add]

@[simp] theorem rebase_read (z : Cell) (s : State) : read (rebase z s) = read s := by
  simp [read,rebase,sub_add_back]

theorem rebase_step (z : Cell) (s : State) : rebase z (step s) = step (rebase z s) := by
  have hc (q : Cell) : q.add z = s.pos ↔ q = s.pos.sub z := by
    constructor
    · intro he
      have hx := congrArg Cell.x he
      have hy := congrArg Cell.y he
      cases q
      simp only [Cell.add_x,Cell.add_y] at hx hy
      simp [Cell.sub,Cell.mk.injEq]; omega
    · rintro rfl
      exact sub_add_back _ _
  have pos (p d : Cell) : (p.add d).sub z = (p.sub z).add d := by
    cases p; cases d; cases z; simp [Cell.sub,Cell.add,Cell.mk.injEq]; omega
  simp only [step,rebase,read,sub_add_back,pos,hc]

theorem rebase_run (z : Cell) (s : State) (n : Nat) :
    rebase z (run s n) = run (rebase z s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,run_succ,rebase_step,ih]

theorem rebase_finite (z : Cell) {s : State} (h : FiniteSeed s) :
    FiniteSeed (rebase z s) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B+rad z,?_⟩
  intro q hq
  have hh := hB (q.add z) hq
  simp only [Cell.add_x,Cell.add_y] at hh
  unfold rad
  omega

theorem rebase_nontranslator (z : Cell) {s : State} (hnt : ¬ Translating s) :
    ¬ Translating (rebase z s) := by
  rintro ⟨T,P,d,hP,hd,hw⟩
  apply hnt
  refine ⟨T,P,d,hP,hd,?_⟩
  intro n
  obtain ⟨hp,hh,hb⟩ := hw n
  rw [← rebase_run,← rebase_run] at hp hh hb
  refine ⟨?_,hh,by simpa only [rebase_read] using hb⟩
  have hx := congrArg Cell.x hp
  have hy := congrArg Cell.y hp
  simp only [rebase,Cell.sub,Cell.add_x,Cell.add_y] at hx hy
  cases hp1 : (run s (T+n+P)).pos
  simp only [hp1] at hx hy
  simp only [Cell.add,Cell.mk.injEq]
  omega

def launchRadius (s : State) (n : Nat) := rad ((run s n).pos.sub s.pos)

def LaunchUnbounded (s : State) : Prop := ∀ r : Nat, ∃ n, r ≤ launchRadius s n

def launchTau {s : State} (hu : LaunchUnbounded s) (r : Nat) := Nat.find (hu r)

theorem launch_doubling_strict {s : State} (hf : FiniteSeed s) (hnt : ¬ Translating s)
    (hu : LaunchUnbounded s) : ∀ C : Nat, ∃ R, ∀ r ≥ R,
      C*r < launchTau hu (2*r) - launchTau hu r := by
  let t := rebase s.pos s
  have hrad (n : Nat) : rad (run t n).pos = launchRadius s n := by
    change rad (run (rebase s.pos s) n).pos = _
    rw [← rebase_run]
    rfl
  have hub : Unbounded t := by
    intro r
    obtain ⟨n,hn⟩ := hu r
    exact ⟨n, (hrad n).symm ▸ hn⟩
  have htimes (r : Nat) : tau hub r = launchTau hu r := by
    apply Nat.find_congr'
    intro n
    rw [hrad]
  intro C
  obtain ⟨R,hR⟩ := annulus_superlinear (rebase_finite s.pos hf)
    (rebase_nontranslator s.pos hnt) hub (C+1)
  refine ⟨max R 1,?_⟩
  intro r hr
  have h := hR r (le_of_max_le_left hr)
  simp only [annulusTime,htimes,Nat.add_mul,Nat.one_mul] at h
  omega

#print axioms historical_square_window
#print axioms launch_doubling_strict
#print axioms all_length_explicit
#print axioms window_gain
#print axioms fresh_window
#print axioms box_crossing
#print axioms doubling_bound
#print axioms annulus_superlinear

end
end Langton.Velocity.Window51
