import Langton.F63Roles
import Langton.F63Families
import Langton.F63Recurrence

/-! # B91 §§3–4. A recurrent cut width contradicts the local turn rule

This is also the obstruction to finite cut width in B92 §2. It uses one
matched graph for both returns. No equality of spatial registrations of
different samples is assumed. The common version supplies a reference.
-/

namespace Langton.F63.Roles
variable {α : Type*} {k : ℕ} (g : Roles α k)

theorem shared (s t : ℤ) : ∃ i, g.across s i ∧ g.across t i := by
  have deg (u : ℤ) : ∃ m : ℤ, ∀ v, g.family u v ∨ g.family v u → -m ≤ v ∧ v ≤ m := by
    obtain ⟨m,h⟩ := g.degree u
    refine ⟨m,?_⟩
    intro v e
    rcases e with ⟨_,i,p,q⟩|⟨_,i,p,q⟩
    · rw [← q]
      exact h i p
    · have b := h (g.mate i) q
      rwa [g.paired i,p] at b
  have small : ∀ u v, g.family u v → u < v ∧ g.rank u v < k := by
    rintro _ _ ⟨lt,i,rfl,rfl⟩
    exact ⟨lt,g.small i lt⟩
  have grow : ∀ a b u v, g.family a b → g.family u v → a < u → u ≤ b → b < v →
      g.rank a b < g.rank u v := by
    rintro _ _ _ _ ⟨_,i,rfl,rfl⟩ ⟨_,j,rfl,rfl⟩
    exact g.priority i j
  obtain ⟨_,_,⟨_,i,rfl,rfl⟩,lo,hi⟩ :=
    straddling deg small grow g.open_interval (min s t) (max s t)
  exact ⟨i,⟨by omega,by omega⟩,by omega,by omega⟩

theorem no_bilateral_width (B : ℕ) (origin : ℤ)
    (returns : ∀ n : ℕ, (∃ i : ℕ, n ≤ i ∧ g.Width (origin+i) B) ∧
      (∃ j : ℕ, n ≤ j ∧ g.Width (origin-j) B)) : False := by
  obtain ⟨u₀,_,ref⟩ := (returns 0).1
  obtain ⟨p,_,hp⟩ := g.shared (origin+u₀) (origin+u₀)
  haveI : Nonempty α := ⟨p⟩
  have cap (t : ℤ) (good : g.Width t B) (i) (hit : g.across t i) :
      g.z i ≤ g.z p + 2*B := by
    obtain ⟨l,hl,hl'⟩ := g.shared t (origin+u₀)
    have := good i l hit hl
    have := ref l p hl' hp
    omega
  apply g.toCalls.no_global_bound g.ha g.hb
  refine ⟨g.z p + 2*B,?_⟩
  intro i
  obtain ⟨⟨u,hu,wu⟩,⟨v,hv,wv⟩⟩ := returns ((g.role i - origin).natAbs+1)
  let low := origin - v
  let high := origin + u
  obtain ⟨A,lim⟩ := g.bounded (low+1) high
  have bd : ∃ H : ℤ, ∀ j ∈ g.band (low+1) high, g.z j ≤ H :=
    ⟨A,fun j m => by have := lim j m;omega⟩
  refine g.toCalls.bound_above g.ha g.hb (g.closed _ _) bd ?_ i
    ⟨by unfold low;omega,by unfold high;omega⟩
  intro j hj no
  obtain ⟨l,r⟩ := hj
  change ¬ (low+1 ≤ g.role (g.mate j) ∧ g.role (g.mate j) ≤ high) at no
  rcases le_or_gt (g.role (g.mate j)) high with h|h
  · have b := cap low wv (g.mate j) ⟨by omega,by rw [g.paired];omega⟩
    rw [z,g.mate_pos] at b
    exact b
  · exact cap high wu j ⟨r,h⟩

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Cut widths along the orbit of a representative. These are bounds in a
single component. Measurability is required only for the width observable. -/
def Registers (S : X ≃ᵐ X) (w : X → ℕ) (x : X) :=
  ∀ i : ℕ, g.Width i (w (S^[i] x)) ∧ g.Width (-(i : ℤ)) (w (S.symm^[i] x))

theorem exclude_stationary (k : ℕ) (S : X ≃ᵐ X) {w : X → ℕ} (hw : Measurable w)
    (pres : MeasurePreserving S μ μ) :
    ∀ᵐ x ∂μ, ¬ ∃ g : Roles α k, g.Registers S w x := by
  filter_upwards [recurrent_level S hw pres] with x ret
  rintro ⟨g,reg⟩
  apply g.no_bilateral_width (w x) 0
  intro n
  obtain ⟨⟨i,hi,f⟩,⟨j,hj,b⟩⟩ := ret n
  simp only [zero_add,zero_sub]
  exact ⟨⟨i,hi,f ▸ (reg i).1⟩,⟨j,hj,b ▸ (reg j).2⟩⟩

end Langton.F63.Roles
