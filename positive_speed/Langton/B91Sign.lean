import Langton.B91Marks
import Langton.B91Order

/-! # B91. A common choice of empty quadrant at infinity

In each marked role, opposite escape on both axes leaves one antipodal
pair of quadrants with bounded intersections. Two roles sharing contacts
at arbitrarily large absolute x cannot choose different pairs. It suffices
that each external family recur in the future of its own calendar.
-/

namespace Langton.F63.B91.Replay
open Filter
noncomputable section

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

/-- Include the antipodal quadrant so that the argument works even
if the repeated contacts all occur at negative x. -/
private def Corners (b X Y : ℤ) (p : Point) : Prop :=
  (X ≤ p.1 ∧ Y ≤ b*p.2) ∨ (p.1 ≤ -X ∧ b*p.2 ≤ -Y)

private theorem orientation (u v : ℕ → ℤ)
    (esc : (Tendsto u atTop atTop ∧ Tendsto v atTop atBot) ∨
           (Tendsto u atTop atBot ∧ Tendsto v atTop atTop)) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      ∀ B : ℤ, ∀ᶠ i in atTop, B < d*u i ∧ d*v i < -B := by
  rcases esc with ⟨f,g⟩ | ⟨f,g⟩
  · refine ⟨1,Or.inl rfl,fun B => ?_⟩
    filter_upwards [f.eventually (eventually_gt_atTop B),g.eventually (eventually_lt_atBot (-B))]
      with i hi hj
    omega
  · refine ⟨-1,Or.inr rfl,fun B => ?_⟩
    filter_upwards [f.eventually (eventually_lt_atBot (-B)),g.eventually (eventually_gt_atTop B)]
      with i hi hj
    omega

private theorem avoids (esc : Escapes x) (w : Word) (b : Bool) (mark : External x w b) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ X Y : ℤ, ∀ᶠ i : ℕ in atTop,
      ¬ Corners d X Y (pos x (w*tick^i)) ∧ ¬ Corners d X Y (pos x (w*(tick^i)⁻¹)) := by
  obtain ⟨p,hp,hor⟩ := orientation _ _ (esc w b mark true)
  obtain ⟨q,hq,ver⟩ := orientation _ _ (esc w b mark false)
  refine ⟨-(p*q),by rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> decide,?_⟩
  intro X Y
  filter_upwards [hor X.natAbs,ver Y.natAbs] with i u v
  simp only [axis,ite_true,Bool.false_eq_true,ite_false] at u v
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    simp only [Corners,one_mul,neg_mul,neg_neg] <;> omega

variable (h : Replay A x)

private def BoundedCorners (r : h.Role) (b : ℤ) : Prop :=
  ∀ X Y : ℤ, ∃ H : ℤ, ∀ i, h.role i = r → Corners b X Y (pos x i) →
    ((pos x i).1.natAbs : ℤ) + (pos x i).2.natAbs ≤ H

private theorem role_sign (esc : Escapes x) (r : h.Role)
    (mark : ∃ w b, h.role w = r ∧ External x w b) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ h.BoundedCorners r d := by
  obtain ⟨w,b,rfl,ext⟩ := mark
  obtain ⟨d,hd,clear⟩ := avoids esc w b ext
  refine ⟨d,hd,?_⟩
  intro X Y
  obtain ⟨N,outside⟩ := eventually_atTop.mp (clear X Y)
  let window := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let size (z : ℤ) := (pos x (w*tick^z)).1.natAbs + (pos x (w*tick^z)).2.natAbs
  refine ⟨↑(window.sup size),?_⟩
  intro i eq hit
  obtain ⟨z,e⟩ := h.role_pos w i eq.symm
  rw [e] at hit ⊢
  have mem : z ∈ window := by
    apply Finset.mem_Icc.mpr
    by_contra no
    obtain ⟨p,q⟩ := outside z.natAbs (by omega)
    rcases show z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ) by omega with a|a
    · rw [a,zpow_natCast] at hit
      exact p hit
    · rw [a,zpow_neg,zpow_natCast] at hit
      exact q hit
  have le := Finset.le_sup (f:=size) mem
  change (pos x (w*tick^z)).1.natAbs + (pos x (w*tick^z)).2.natAbs ≤ _ at le
  omega

/-- A shared contact arbitrarily far in either horizontal direction fixes
the same choice of sign on both incident roles. -/
private theorem sync (esc : Escapes x) (d : h.Role → ℤ)
    (sign : ∀ r, d r = 1 ∨ d r = -1) (bd : ∀ r, h.BoundedCorners r (d r))
    (repeatEdge : ∀ w, h.role w ≠ h.role (w*star) → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star))
    (w : Word) : d (h.role (w*star)) = d (h.role w) := by
  by_cases same : h.role w = h.role (w*star)
  · rw [same]
  obtain ⟨b,ext⟩ : ∃ b, External x w b := by
    rcases lt_or_gt_of_ne same with lt|gt
    · exact ⟨false,(h.less _ _).mp lt⟩
    · exact ⟨true,(h.less _ _).mp gt⟩
  obtain ⟨L,left⟩ := bd (h.role w) 0 0
  obtain ⟨M,right⟩ := bd (h.role (w*star)) 0 0
  obtain ⟨p,sgn,far⟩ := orientation _ _ (esc w b ext true)
  obtain ⟨N,big⟩ := eventually_atTop.mp (far (max L M))
  obtain ⟨i,le,link⟩ := repeatEdge w same N
  let u := w*tick^i
  have away : max L M < ((pos x u).1.natAbs : ℤ) := by
    have step : max L M < p*(pos x u).1 := (big i le).1
    rcases sgn with rfl|rfl <;> omega
  have a := left u (h.nrole w i)
  have b := right (u*star) link
  rw [h.mate_pos] at b
  apply Classical.byContradiction
  intro ne
  have opposite : d (h.role (w*star)) = -d (h.role w) := by
    have := sign (h.role w)
    have := sign (h.role (w*star))
    omega
  have choice : Corners (d (h.role w)) 0 0 (pos x u) ∨
      Corners (d (h.role (w*star))) 0 0 (pos x u) := by
    unfold Corners
    rw [opposite,neg_mul]
    omega
  rcases choice with q|q
  · have := a q
    omega
  · have := b q
    omega

/-- Every role has only bounded height in the same family of quadrants.
This needs recurrence of each actual incident family only on one side. -/
theorem common_sign (esc : Escapes x) (marks : ∀ r : h.Role, ∃ w b, h.role w = r ∧ External x w b)
    (repeatEdge : ∀ w, h.role w ≠ h.role (w*star) → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star)) :
    ∃ b : ℤ, (b = 1 ∨ b = -1) ∧ ∀ (r : h.Role) (X Y : ℤ), ∃ H : ℤ, ∀ i,
      h.role i = r → X ≤ (pos x i).1 → Y ≤ b*(pos x i).2 →
      (pos x i).1 + b*(pos x i).2 ≤ H := by
  choose d sign bd using fun r => h.role_sign esc r (marks r)
  have stable (v : Word) : ∀ u, d (h.role (u*v)) = d (h.role u) := by
    induction v using FreeGroup.induction_on with
    | C1 => simp
    | Cp b =>
      intro u
      cases b
      · simpa [tick] using congrArg d (h.nrole u 1)
      · exact h.sync esc d sign bd repeatEdge u
    | Ci b ih =>
      intro u
      have saved := ih (u*(FreeGroup.of b)⁻¹)
      change d (h.role (u*(FreeGroup.of b)⁻¹*FreeGroup.of b)) = _ at saved
      rw [inv_mul_cancel_right] at saved
      exact saved.symm
    | Cm v w a b =>
      intro u
      rw [← mul_assoc,b,a]
  refine ⟨d (h.role 1),sign _,?_⟩
  intro r X Y
  obtain ⟨u,rfl⟩ := h.surj r
  have eq : d (h.role u) = d (h.role 1) := by simpa using stable u 1
  rw [← eq]
  obtain ⟨H,lim⟩ := bd (h.role u) X Y
  refine ⟨H,?_⟩
  intro i same px py
  have bound := lim i same (Or.inl ⟨px,py⟩)
  rcases sign (h.role u) with e|e <;> rw [e] <;> omega

end
end Langton.F63.B91.Replay
