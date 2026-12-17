import Langton.K4Label

/-! # Matching the full histories on translated half-planes

The induction remembers each earlier call. If the next true step goes
outside, the next listed call comes from the boundary data. This avoids
any assertion about the ant's behavior on the discarded side.
-/
namespace Langton.F63.B92.Replay
open K4 Finset
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)
  {w : Word} {b : Bool} {c d : ℤ} {v : Point} {M W : ℕ}

include h in
theorem match_dates (a : Dates x w b c) (f : Dates x w b d)
    (vx : 0 < v.1) {s : Point} (cols : c + east b s = d)
    (flat : normal v s = 0) (eq : a.label v M W = f.label v M W)
    (calls : ∀ (col : ℤ) (t : Finset ℤ),
      (∀ i ∈ t, (pos x (w*tick^i)).1 = col) → t.card ≤ M)
    (width : ∀ t : ℤ, (normal v (pos x (w*tick^t)) - normal v (pos x w)).natAbs ≤ W)
    (forced : ∀ n, (∀ i ≤ n, f.site i = a.site i + s) →
      (∀ i < n, f.ink i = a.ink i) → f.ink n = a.ink n) :
    ∀ n, f.site n = a.site n + s ∧ f.ink n = a.ink n := by
  have all (n : ℕ) : f.site n = a.site n + s ∧ f.dir n = a.dir n ∧ f.ink n = a.ink n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have past := fun i hi => (ih i hi).1
      suffices pair : f.site n = a.site n + s ∧ f.dir n = a.dir n by
        refine ⟨pair.1,pair.2,forced n ?_ (fun i hi => (ih i hi).2.2)⟩
        exact fun i hi => (lt_or_eq_of_le hi).elim (past i) fun e => e.symm ▸ pair.1
      cases n with
      | zero => exact a.boundary f vx cols flat eq calls width 0 a.start f.start past
      | succ n =>
        obtain ⟨site,dir,ink⟩ := ih n (Nat.lt_succ_self _)
        have dir' : hd x (w*tick^(f.time n+1)) = hd x (w*tick^(a.time n+1)) := by
          simp only [zpow_add_one,← mul_assoc,h.next]
          exact congrArg₂ turn ink dir
        have step : pos x (w*tick^(f.time n+1)) = pos x (w*tick^(a.time n+1)) + s := by
          have walk (t : ℤ) : pos x (w*tick^(t+1)) =
              pos x (w*tick^t) + vec (hd x (w*tick^(t+1))) := by
            rw [zpow_add_one,← mul_assoc,h.step_eq]
          rw [walk,walk (a.time n),dir']
          change f.site n + _ = a.site n + _ + s
          rw [site,add_right_comm]
        rcases le_or_gt c (east b (pos x (w*tick^(a.time n+1)))) with inside|outside
        · have inside' : d ≤ east b (pos x (w*tick^(f.time n+1))) := by
            rw [step,east_add,← cols]
            exact add_le_add_right inside _
          unfold Dates.site Dates.dir
          rw [a.step n inside,f.step n inside']
          exact ⟨step,dir'⟩
        · have outside' : east b (pos x (w*tick^(f.time n+1))) < d := by
            rw [step,east_add,← cols]
            exact add_lt_add_right outside _
          exact a.boundary f vx cols flat eq calls width _ (a.resume n outside) (f.resume n outside') past
  exact fun n => ⟨(all n).1,(all n).2.2⟩

end Langton.F63.B92.Replay
