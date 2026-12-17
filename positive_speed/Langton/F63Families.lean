import Mathlib

/-! # B91 §3. Extending families in the order of roles

An edge a → b represents a family of matched versions across chronological
roles a < b. Local finiteness and the strict overlap priority law suffice.
No uniform bound on family lengths or on degree is assumed.
-/

namespace Langton.F63

variable {E : ℤ → ℤ → Prop} {q : ℤ → ℤ → ℕ} {k : ℕ}

/-- An obstruction to straddling bounds all destinations from every left
half-line. New sources beyond l contribute only finitely many neighbors. -/
private theorem bounded_reach
    (degree : ∀ a, ∃ m : ℤ, ∀ b, E a b ∨ E b a → -m ≤ b ∧ b ≤ m)
    {l r : ℤ} (blocked : ∀ a b, E a b → a ≤ l → b ≤ r) (x : ℤ) :
    ∃ M : ℤ, ∀ a b, E a b → a ≤ x → b ≤ M := by
  choose m hm using degree
  let H := (Finset.Icc l x).sup (fun a => (m a).natAbs)
  refine ⟨max r (H : ℤ),?_⟩
  intro a b e ax
  by_cases al : a ≤ l
  · exact (blocked a b e al).trans (le_max_left _ _)
  have mem : a ∈ Finset.Icc l x := Finset.mem_Icc.mpr ⟨by omega,ax⟩
  have mh : (m a).natAbs ≤ H := Finset.le_sup (f:=fun i => (m i).natAbs) mem
  have := (hm a b (.inl e)).2
  omega

/-- A blocked span supplies a closed right endpoint at or beyond role zero.
If every cut stayed open we could move to the furthest reachable receiver.
The next maximizer must start strictly after the old cut, giving a strict
priority increase. Iterating k times contradicts the rank bound. -/
private theorem closed_right
    (degree : ∀ a, ∃ m : ℤ, ∀ b, E a b ∨ E b a → -m ≤ b ∧ b ≤ m)
    (rank : ∀ a b, E a b → a < b ∧ q a b < k)
    (priority : ∀ a b u v, E a b → E u v → a < u → u ≤ b → b < v → q a b < q u v)
    {l r : ℤ} (blocked : ∀ a b, E a b → a ≤ l → b ≤ r) :
    ∃ x : ℤ, 0 ≤ x ∧ ∀ a b, E a b → a ≤ x → b ≤ x := by
  by_contra! crossing
  let Furthest (x a b : ℤ) :=
    E a b ∧ a ≤ x ∧ x < b ∧ (∀ u v, E u v → u ≤ x → v ≤ b)
  have best (x : ℤ) (hx : 0 ≤ x) : ∃ a b, Furthest x a b := by
    obtain ⟨a,b,e,ax,xb⟩ := crossing x hx
    obtain ⟨M,hM⟩ := bounded_reach degree blocked x
    let P (v : ℤ) := ∃ u, E u v ∧ u ≤ x
    have lim : ∀ v, P v → v ≤ M := by
      rintro v ⟨u,g,ux⟩
      exact hM u v g ux
    obtain ⟨v,⟨u,g,ux⟩,reach⟩ :=
      Int.exists_greatest_of_bdd (P:=P) ⟨M,lim⟩ ⟨b,a,e,ax⟩
    exact ⟨u,v,g,ux,xb.trans_le (reach b ⟨a,e,ax⟩),fun i j f ix => reach j ⟨i,f,ix⟩⟩
  have climbs (n : ℕ) : ∃ x a b : ℤ, 0 ≤ x ∧ Furthest x a b ∧ n ≤ q a b := by
    induction n with
    | zero =>
      obtain ⟨a,b,h⟩ := best 0 le_rfl
      exact ⟨0,a,b,le_rfl,h,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨x,a,b,hx,⟨e,ax,xb,maximal⟩,high⟩ := ih
      have hb := hx.trans xb.le
      obtain ⟨u,v,nxt⟩ := best b hb
      obtain ⟨g,ub,bv,furthest⟩ := nxt
      have xu : x < u := lt_of_not_ge fun ux => not_le_of_gt bv (maximal u v g ux)
      exact ⟨b,u,v,hb,⟨g,ub,bv,furthest⟩,high.trans_lt (priority a b u v e g (ax.trans_lt xu) ub bv)⟩
  obtain ⟨_,a,b,_,h,high⟩ := climbs k
  exact not_le_of_gt (rank a b h.1).2 high

/-- Every finite list of cuts shares a straddling family. Taking the first
and last cut l,r suffices. The mirror reverses the strict priority order. -/
theorem straddling
    (degree : ∀ a, ∃ m : ℤ, ∀ b, E a b ∨ E b a → -m ≤ b ∧ b ≤ m)
    (rank : ∀ a b, E a b → a < b ∧ q a b < k)
    (priority : ∀ a b u v, E a b → E u v → a < u → u ≤ b → b < v → q a b < q u v)
    (open_interval : ∀ l r : ℤ, l ≤ r → ∃ a b, E a b ∧
      ((a < l ∧ l ≤ b ∧ b ≤ r) ∨ (l ≤ a ∧ a ≤ r ∧ r < b)))
    (l r : ℤ) : ∃ a b, E a b ∧ a ≤ l ∧ r < b := by
  by_contra! blocked
  obtain ⟨x,hx,right⟩ := closed_right degree rank priority blocked
  let F (a b : ℤ) := E (-b) (-a)
  let p (a b : ℤ) := k-1-q (-b) (-a)
  have deg : ∀ a, ∃ m : ℤ, ∀ b, F a b ∨ F b a → -m ≤ b ∧ b ≤ m := by
    intro a
    obtain ⟨m,h⟩ := degree (-a)
    refine ⟨m,?_⟩
    intro b e
    have := h (-b) e.symm
    omega
  have rk : ∀ a b, F a b → a < b ∧ p a b < k := by
    intro a b e
    have := rank (-b) (-a) e
    unfold p
    omega
  have pr : ∀ a b u v, F a b → F u v → a < u → u ≤ b → b < v → p a b < p u v := by
    intro a b u v e g au ub bv
    have lt := priority (-v) (-u) (-b) (-a) g e (by omega) (by omega) (by omega)
    have := rank (-b) (-a) e
    unfold p
    omega
  have stop : ∀ a b, F a b → a ≤ -r-1 → b ≤ -l-1 := by
    intro a b e ar
    by_contra! no
    have := blocked (-b) (-a) e (by omega)
    omega
  obtain ⟨y,hy,left⟩ := closed_right deg rk pr stop
  obtain ⟨a,b,e,ab⟩ := open_interval (-y) x (by omega)
  rcases ab with ⟨ay,yb,_⟩ | ⟨_,ax,xb⟩
  · have f : F (-b) (-a) := by simpa [F] using e
    have := left (-b) (-a) f (by omega)
    omega
  · exact not_le_of_gt xb (right a b e ax)

end Langton.F63
