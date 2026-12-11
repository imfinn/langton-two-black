import Langton.Velocity.Window51

namespace Langton.Velocity.Window51
noncomputable section

/-- Variable radius and variable width, not only the diagonal d=r.
    The lower bound on the inner radius depends on the seed alone.
    The width threshold depends on the rate alone. -/
theorem launch_annuli_uniform {s : State} (hf : FiniteSeed s) (hnt : ¬ Translating s)
    (hu : LaunchUnbounded s) : ∃ R : Nat, ∀ r ≥ R, ∀ k d : Nat, cutoff k ≤ d →
      k*d ≤ launchTau hu (r+d)-launchTau hu r := by
  let t := rebase s.pos s
  have hrad (n : Nat) : rad (run t n).pos = launchRadius s n := by
    change rad (run (rebase s.pos s) n).pos = _
    rw [← rebase_run]
    rfl
  have hub : Unbounded t := by
    intro r
    obtain ⟨n,hn⟩ := hu r
    exact ⟨n,(hrad n).symm ▸ hn⟩
  have htimes (r : Nat) : tau hub r = launchTau hu r := by
    apply Nat.find_congr'
    intro n
    rw [hrad]
  obtain ⟨R,hR⟩ := box_eventual (rebase_finite s.pos hf)
  refine ⟨R,?_⟩
  intro r hr k d hd
  have hm := tau_mono hub (show r ≤ r+d by omega)
  have he : tau hub r + (tau hub (r+d)-tau hub r) = tau hub (r+d) := by omega
  rw [← htimes,← htimes]
  exact box_crossing (rebase_nontranslator s.pos hnt) (tau_box hub (hR r hr))
    (by rw [he]; exact tau_spec hub (r+d)) hd

#print axioms launch_annuli_uniform

end
end Langton.Velocity.Window51
