import Langton.EscapeClock
import Langton.Velocity.Vector
import Langton.Velocity.Annular51
import Langton.Velocity.RealWindow51

/-!
# Average velocity and first-passage times for the project’s ant

The window proof uses a record for cells. The rest of the project uses pairs.
We transport the results through an exact simulation of the rule and use the
unconditional square escape clock to discharge the unboundedness premise.
-/

open Filter
open scoped Topology

namespace Langton

private def asHeading : Dir → Velocity.Heading
  | .north => .north | .east => .east | .south => .south | .west => .west

private theorem asHeading_injective : Function.Injective asHeading := by
  intro x y h
  cases x <;> cases y <;> simp_all [asHeading]

def asVelocityState (c : State) : Velocity.State :=
  ⟨⟨c.pos.1, c.pos.2⟩, asHeading c.dir, fun q => c.board (q.x, q.y)⟩

theorem asVelocityState_step (c : State) :
    asVelocityState (step c) = Velocity.step (asVelocityState c) := by
  have board (q : Velocity.Cell) : (q.x,q.y) = c.pos ↔ q = ⟨c.pos.1,c.pos.2⟩ := by
    cases q
    simp [Prod.ext_iff]
  simp only [asVelocityState, step, Velocity.step, Velocity.read, Prod.mk.eta, Velocity.State.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases hd : c.dir <;> cases hb : c.board c.pos <;> rfl
  · cases hd : c.dir <;> cases hb : c.board c.pos <;> rfl
  · funext q
    simp only [board q]

theorem asVelocityState_run (c : State) (n : ℕ) :
    asVelocityState (run c n) = Velocity.run (asVelocityState c) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, asVelocityState_step, ih, Velocity.run_succ]

theorem FiniteInk.asVelocityState {c : State} (h : FiniteInk c) :
    Velocity.FiniteSeed (asVelocityState c) := by
  classical
  let size := fun p : Point => max p.1.natAbs p.2.natAbs
  refine ⟨h.toFinset.sup size, ?_⟩
  intro q hq
  have mem : (q.x,q.y) ∈ h.toFinset := h.mem_toFinset.mpr hq
  have b := Finset.le_sup (f := size) mem
  exact ⟨(le_max_left _ _).trans b, (le_max_right _ _).trans b⟩

theorem eventuallyTranslating_of_asVelocityState {c : State}
    (h : Velocity.Translating (asVelocityState c)) : EventuallyTranslating c := by
  obtain ⟨T, P, d, hp, hd, tail⟩ := h
  refine ⟨T, P, (d.x,d.y), hp, ?_, ?_⟩
  · exact fun he => hd (congrArg (fun p : Point => Velocity.Cell.mk p.1 p.2) he)
  intro j
  have hj := tail j
  rw [show T + j + P = T + (P + j) by omega, ← asVelocityState_run,
    ← asVelocityState_run, run_add c T (P + j), run_add c T j] at hj
  exact ⟨congrArg (fun p : Velocity.Cell => (p.x,p.y)) hj.1, asHeading_injective hj.2.1, hj.2.2⟩

noncomputable def meanVelocity (c : State) (n : ℕ) : ℝ × ℝ :=
  (((relPos c n).1 : ℝ) / n, ((relPos c n).2 : ℝ) / n)

private theorem meanVelocity_eq (c : State) :
    meanVelocity c = fun n =>
      (Velocity.coordVelocity false (asVelocityState c) n,
       Velocity.coordVelocity true (asVelocityState c) n) := by
  funext n
  unfold Velocity.coordVelocity
  rw [← asVelocityState_run]
  rfl

/-- The limit exists in the product topology and both coordinates are rational. -/
theorem rational_velocity (c : State) (hf : FiniteInk c) :
    ∃ vx vy : ℚ, Tendsto (meanVelocity c) atTop (𝓝 ((vx : ℝ), (vy : ℝ))) := by
  obtain ⟨vx, vy, hx, hy⟩ := Velocity.rational_velocity _ hf.asVelocityState
  rw [meanVelocity_eq]
  exact ⟨vx, vy, hx.prodMk_nhds hy⟩

/-- A translating tail fixes the limit, regardless of the launch or transient. -/
theorem meanVelocity_of_translatesFrom {c : State} {T P : ℕ} {d : Point}
    (h : TranslatesFrom (run c T) P d) :
    Tendsto (meanVelocity c) atTop (𝓝 ((d.1 : ℝ) / P, (d.2 : ℝ) / P)) := by
  have tail (n : ℕ) : (Velocity.run (asVelocityState c) (T+n+P)).pos =
      (Velocity.run (asVelocityState c) (T+n)).pos.add ⟨d.1,d.2⟩ := by
    rw [show T + n + P = T + (P + n) by omega, ← asVelocityState_run,
      ← asVelocityState_run, run_add c T (P+n), run_add c T n]
    exact congrArg (fun p : Point => Velocity.Cell.mk p.1 p.2) (h.2.2 n).1
  rw [meanVelocity_eq]
  exact (Velocity.coord_velocity_of_tail false h.1 tail).prodMk_nhds
    (Velocity.coord_velocity_of_tail true h.1 tail)

theorem meanVelocity_of_nontranslator {c : State} (hf : FiniteInk c)
    (hnt : ¬ EventuallyTranslating c) :
    Tendsto (meanVelocity c) atTop (𝓝 0) := by
  have h := Velocity.coord_velocity_of_zero hf.asVelocityState
    (fun h => hnt (eventuallyTranslating_of_asVelocityState h))
  rw [meanVelocity_eq]
  exact (h false).prodMk_nhds (h true)

open Velocity.Window51

private theorem launchRadius_eq (c : State) (n : ℕ) :
    launchRadius (asVelocityState c) n = escapeRadius c n := by
  rw [launchRadius, ← asVelocityState_run]
  rfl

private theorem launchUnbounded (c : State) : LaunchUnbounded (asVelocityState c) := by
  intro r
  obtain ⟨n, hn⟩ := escapeRadius_unbounded c r
  exact ⟨n, by rw [launchRadius_eq]; exact hn.le⟩

theorem launchTau_eq_firstRadiusTime (c : State) (r : ℕ) :
    launchTau (launchUnbounded c) r = firstRadiusTime c r := by
  apply Nat.find_congr'
  intro n
  rw [launchRadius_eq]

/-- One inner radius works for every target rate. The width cutoff is independent
of the seed and of the inner radius. All times are counted from the launch. -/
theorem firstRadiusTime_annuli_uniform {c : State} (hf : FiniteInk c)
    (hnt : ¬ EventuallyTranslating c) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ k d : ℕ, cutoff k ≤ d →
      k * d ≤ firstRadiusTime c (r+d) - firstRadiusTime c r := by
  simpa only [launchTau_eq_firstRadiusTime] using launch_annuli_uniform hf.asVelocityState
    (fun h => hnt (eventuallyTranslating_of_asVelocityState h)) (launchUnbounded c)

/-- Elapsed steps per radial unit on doubling annuli tend to positive infinity. -/
theorem firstRadiusTime_annulus_ratio_tendsto {c : State} (hf : FiniteInk c)
    (hnt : ¬ EventuallyTranslating c) :
    Tendsto (fun r : ℕ => ((firstRadiusTime c (2*r) - firstRadiusTime c r : ℕ) : ℝ) / r)
      atTop atTop := by
  have h := launch_annulus_ratio_tendsto hf.asVelocityState
    (fun h => hnt (eventuallyTranslating_of_asVelocityState h)) (launchUnbounded c)
  unfold launchAnnulusRatio at h
  simpa only [launchTau_eq_firstRadiusTime] using h

end Langton
