import Mathlib

/-!
# B91 §3. Closed finite intervals in a locally finite role order

The order may have a first or last element. If a span admits no family
reaching past both ends, each role is in a finite interval closed under
the family relation. We use only finite degrees and strict priority
growth along proper overlapping extensions.
-/

namespace Langton.F63.B91

variable {β : Type*} [LinearOrder β] [LocallyFiniteOrder β]
  {E : β → β → Prop} {q : β → β → ℕ} {k : ℕ}

/-- At a cut x, only finitely many *targets* of crossing edges are
possible. Separate sources strictly left of l from the finite remainder. -/
private theorem finite_targets
    (degree : ∀ a, {b | E a b ∨ E b a}.Finite)
    {l r : β} (blocked : ∀ a b, E a b → a < l → b ≤ r) (x : β) :
    {b | ∃ a, E a b ∧ a ≤ x ∧ x < b}.Finite := by
  have near : (⋃ a ∈ Set.Icc l x, {b | E a b ∨ E b a}).Finite :=
    (Set.finite_Icc l x).biUnion (fun a _ => degree a)
  apply ((Set.finite_Icc x r).union near).subset
  rintro b ⟨a,e,ax,xb⟩
  rcases lt_or_ge a l with lt|ge
  · exact Or.inl ⟨xb.le,blocked a b e lt⟩
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a,⟨ge,ax⟩,Or.inl e⟩)

/-- Iterate the furthest crossing target. Each successive maximizing
edge starts strictly after the preceding cut. -/
private theorem closed_right
    (degree : ∀ a, {b | E a b ∨ E b a}.Finite)
    (rank : ∀ a b, E a b → a < b ∧ q a b < k)
    (priority : ∀ a b u v, E a b → E u v → a < u → u ≤ b → b < v → q a b < q u v)
    {l r : β} (blocked : ∀ a b, E a b → a < l → b ≤ r) (t : β) :
    ∃ x, t ≤ x ∧ ∀ a b, E a b → a ≤ x → b ≤ x := by
  by_contra! crossing
  let Best (x a b : β) := E a b ∧ a ≤ x ∧ x < b ∧
    ∀ u v, E u v → u ≤ x → v ≤ b
  have best (x : β) (tx : t ≤ x) : ∃ a b, Best x a b := by
    obtain ⟨a,b,e,ax,xb⟩ := crossing x tx
    let D := (finite_targets degree blocked x).toFinset
    have mem (v : β) : v ∈ D ↔ ∃ u, E u v ∧ u ≤ x ∧ x < v :=
      Set.Finite.mem_toFinset _
    have ne : D.Nonempty := ⟨b,(mem b).mpr ⟨a,e,ax,xb⟩⟩
    obtain ⟨u,g,ux,xv⟩ := (mem _).mp (D.max'_mem ne)
    refine ⟨u,_,g,ux,xv,?_⟩
    intro i j f ix
    rcases le_or_gt j x with jx|xj
    · exact jx.trans xv.le
    · exact D.le_max' _ ((mem j).mpr ⟨i,f,ix,xj⟩)
  have chain (n : ℕ) : ∃ x a b, t ≤ x ∧ Best x a b ∧ n ≤ q a b := by
    induction n with
    | zero =>
      obtain ⟨a,b,e⟩ := best t le_rfl
      exact ⟨t,a,b,le_rfl,e,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨x,a,b,tx,⟨e,ax,xb,last⟩,high⟩ := ih
      have tb := tx.trans xb.le
      obtain ⟨u,v,g,ub,bv,next⟩ := best b tb
      have xu : x < u := lt_of_not_ge (fun ux => not_le_of_gt bv (last u v g ux))
      exact ⟨b,u,v,tb,⟨g,ub,bv,next⟩,high.trans_lt
        (priority a b u v e g (ax.trans_lt xu) ub bv)⟩
  obtain ⟨_,a,b,_,edge,high⟩ := chain k
  exact not_le_of_gt (rank a b edge.1).2 high

/-- Applying the right endpoint construction in the dual order also
requires reversing the finite rank scale. -/
private theorem closed_left
    (degree : ∀ a, {b | E a b ∨ E b a}.Finite)
    (rank : ∀ a b, E a b → a < b ∧ q a b < k)
    (priority : ∀ a b u v, E a b → E u v → a < u → u ≤ b → b < v → q a b < q u v)
    {l r : β} (blocked : ∀ a b, E a b → a < l → b ≤ r) (t : β) :
    ∃ x, x ≤ t ∧ ∀ a b, E a b → x ≤ b → x ≤ a := by
  let F (a b : βᵒᵈ) := E (OrderDual.ofDual b) (OrderDual.ofDual a)
  let p (a b : βᵒᵈ) := k-1-q (OrderDual.ofDual b) (OrderDual.ofDual a)
  have deg : ∀ a, {b | F a b ∨ F b a}.Finite := by
    intro a
    exact (degree (OrderDual.ofDual a)).subset (fun _ h => Or.symm h)
  have rk : ∀ a b, F a b → a < b ∧ p a b < k := by
    intro a b e
    obtain ⟨lt,hi⟩ := rank _ _ e
    exact ⟨lt,by unfold p; omega⟩
  have pr : ∀ a b u v, F a b → F u v → a < u → u ≤ b → b < v → p a b < p u v := by
    intro a b u v e g au ub bv
    have := priority _ _ _ _ g e bv ub au
    have := (rank _ _ e).2
    unfold p
    omega
  have stop : ∀ a b, F a b → a < OrderDual.toDual r → b ≤ OrderDual.toDual l := by
    intro a b e ar
    change l ≤ OrderDual.ofDual b
    exact le_of_not_gt (fun bl => not_le_of_gt ar (blocked _ _ e bl))
  obtain ⟨x,hx,h⟩ := closed_right deg rk pr stop (OrderDual.toDual t)
  exact ⟨OrderDual.ofDual x,hx,fun a b e => h (OrderDual.toDual b) (OrderDual.toDual a) e⟩

theorem finite_closed
    (degree : ∀ a, {b | E a b ∨ E b a}.Finite)
    (rank : ∀ a b, E a b → a < b ∧ q a b < k)
    (priority : ∀ a b u v, E a b → E u v → a < u → u ≤ b → b < v → q a b < q u v)
    (blocked : ∃ l r, ∀ a b, E a b → a < l → b ≤ r) (t : β) :
    ∃ s : Finset β, t ∈ s ∧ ∀ a b, E a b → (a ∈ s ↔ b ∈ s) := by
  obtain ⟨_,_,block⟩ := blocked
  obtain ⟨x,hx,left⟩ := closed_left degree rank priority block t
  obtain ⟨y,hy,right⟩ := closed_right degree rank priority block t
  refine ⟨Finset.Icc x y,Finset.mem_Icc.mpr ⟨hx,hy⟩,?_⟩
  intro a b e
  have ab := (rank a b e).1.le
  rw [Finset.mem_Icc,Finset.mem_Icc]
  exact ⟨fun h => ⟨h.1.trans ab,right a b e h.2⟩,
    fun h => ⟨left a b e h.1,ab.trans h.2⟩⟩

end Langton.F63.B91
