import Langton.K4Dates

/-!
# Enumerating all calls to the east of a moving cut

Each role has a marked reference call and an orientation in which its two
ends tend west and east respectively. For a fixed column the eastern calls
then have a first element, and enumerating their native dates skips exactly
the excursions west of that column.
-/

namespace Langton.F63.B92.Replay
open Filter

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

private theorem enumerate {f : ℤ → ℤ} {c : ℤ}
    (ends : ∀ᶠ n : ℕ in atTop, c ≤ f n ∧ f (-(n : ℤ)) < c) :
    ∃ u : ℕ → ℤ, StrictMono u ∧ (∀ n, c ≤ f (u n)) ∧
      (∀ t : ℤ, c ≤ f t → ∃ n, u n = t) := by
  obtain ⟨N,tail⟩ := eventually_atTop.mp ends
  let p := fun n : ℕ => c ≤ f ((n : ℤ) - N)
  have inf : (setOf p).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨a+N+N+1,?_,by omega⟩
    change c ≤ f (((a+N+N+1 : ℕ) : ℤ) - N)
    rw [show ((a+N+N+1 : ℕ) : ℤ) - N = ((a+N+1 : ℕ) : ℤ) by omega]
    exact (tail _ (by omega)).1
  refine ⟨fun n => (Nat.nth p n : ℤ) - N,?_,Nat.nth_mem_of_infinite inf,?_⟩
  · intro i j ij
    have := Nat.nth_strictMono inf ij
    dsimp only
    omega
  intro t ht
  have low : -(N : ℤ) ≤ t := by
    by_contra! lt
    have out := (tail (-t).toNat (by omega)).2
    rw [show -((-t).toNat : ℤ) = t by omega] at out
    omega
  have val : ((t + N).toNat : ℤ) - N = t := by omega
  have mem : (t + N).toNat ∈ Set.range (Nat.nth p) := by
    rw [Nat.range_nth_of_infinite inf]
    show c ≤ f (((t + N).toNat : ℤ) - N)
    rwa [val]
  obtain ⟨n,eq⟩ := mem
  exact ⟨n,by dsimp only;rw [eq,val]⟩

include h

theorem east_step (w : Word) (b : Bool) (t : ℤ) :
    east b (pos x (w*tick^(t+1))) ≤ east b (pos x (w*tick^t)) + 1 := by
  rw [zpow_add,zpow_one,← mul_assoc]
  have := h.tick_dist (w*tick^t) true
  cases b <;> simp [axis,east] at * <;> omega

theorem dates_of_ends (w : Word) (b : Bool) (c : ℤ)
    (ends : ∀ᶠ n : ℕ in atTop, c ≤ east b (pos x (w*tick^n)) ∧
      east b (pos x (w*(tick^n)⁻¹)) < c) : Nonempty (Dates x w b c) := by
  let f := fun t : ℤ => east b (pos x (w*tick^t))
  obtain ⟨u,mono,inside,allIn⟩ := enumerate (f:=f) (c:=c) (by
    simpa only [f,zpow_neg,zpow_natCast] using ends)
  have boundary (n) (out : f (u n - 1) < c) : f (u n) = c := by
    have step : f (u n - 1 + 1) ≤ f (u n - 1) + 1 := h.east_step _ _ _
    rw [sub_add_cancel] at step
    have := inside n
    omega
  refine ⟨⟨u,mono,inside,allIn,boundary 0 ?_,?_,?_⟩⟩
  · by_contra! le
    obtain ⟨m,eq⟩ := allIn _ le
    have := mono.monotone (Nat.zero_le m)
    omega
  · intro n le
    obtain ⟨m,eq⟩ := allIn _ le
    have lt : n < m := mono.lt_iff_lt.mp (by omega)
    have := mono.monotone (show n+1 ≤ m by omega)
    have : u n < u (n+1) := mono (Nat.lt_succ_self n)
    omega
  · intro n outside
    change f (u n + 1) < c at outside
    refine boundary (n+1) ?_
    by_contra! le
    obtain ⟨m,eq⟩ := allIn _ le
    have lt : m < n+1 := mono.lt_iff_lt.mp (by omega)
    have := mono.monotone (show m ≤ n by omega)
    have : u n < u (n+1) := mono (Nat.lt_succ_self n)
    have inNext := inside (n+1)
    rw [show u (n+1) = u n + 1 by omega] at inNext
    omega

theorem dates_for_role (esc : Escapes x) (a : h.Role) :
    ∃ w : Word, h.role w = a ∧ ∃ b : Bool, ∀ c : ℤ, Nonempty (Dates x w b c) := by
  obtain ⟨w,d,role,marked⟩ := h.marks a
  refine ⟨w,role,?_⟩
  rcases esc w d marked true with ⟨f,g⟩|⟨f,g⟩
  · refine ⟨true,fun c => h.dates_of_ends w true c ?_⟩
    exact (f.eventually (eventually_ge_atTop c)).and (g.eventually (eventually_lt_atBot c))
  · refine ⟨false,fun c => h.dates_of_ends w false c ?_⟩
    filter_upwards [f.eventually (eventually_le_atBot (-c)),
      g.eventually (eventually_gt_atTop (-c))] with n u v
    simp only [axis,east,ite_true,Bool.false_eq_true,ite_false] at u v ⊢
    omega

end Langton.F63.B92.Replay
