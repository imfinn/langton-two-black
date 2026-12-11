import Langton.Velocity.Window51
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas

open Filter

namespace Langton.Velocity.Window51

/-- Wall-clock duration of the actual launch-centered first-passage
    annulus, divided by its width; the value at zero is immaterial. -/
noncomputable def launchAnnulusRatio {s : State} (hu : LaunchUnbounded s) (r : Nat) : ℝ :=
  ((launchTau hu (2*r) - launchTau hu r : Nat) : ℝ) / (r : ℝ)

theorem launch_annulus_ratio_tendsto {s : State} (hf : FiniteSeed s)
    (hnt : ¬ Translating s) (hu : LaunchUnbounded s) :
    Tendsto (launchAnnulusRatio hu) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨R,hR⟩ := launch_doubling_strict hf hnt hu k
  refine eventually_atTop.2 ⟨max 1 R,?_⟩
  intro r hr
  have hr' : (0 : ℝ) < r := by
    exact_mod_cast (show 0 < r from by have := le_of_max_le_left hr; omega)
  have hm : (k : ℝ) * (r : ℝ) <
      ((launchTau hu (2*r) - launchTau hu r : Nat) : ℝ) := by
    exact_mod_cast hR r (le_of_max_le_right hr)
  exact hk.le.trans ((lt_div_iff₀ hr').mpr hm).le

#print axioms launch_annulus_ratio_tendsto

end Langton.Velocity.Window51
