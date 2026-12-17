import Langton.F63Bilateral
import Langton.F63Contacts

/-! # B91 §4 and B92 §2 after formation of a stationary role graph

The observable is only the yes/no test "width ≤ n at cut t". This avoids
measurable choices of origins for the different components. It also
excludes finite width on a positive-measure subset, even if there is no
common width bound. The hypotheses describe a stationary law. Constructing
that law from arbitrary finite observations is a separate problem.
-/

namespace Langton.F63.Roles
open MeasureTheory

variable {X α : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k D : ℕ} (G : X → Roles α k) (S : X ≃ᵐ X)

/-- A one-step change of representative shifts the cut order by one.
The transverse origin may change by an arbitrary additive constant. -/
def Shift := ∀ x t n, (G (S x)).Width t n ↔ (G x).Width (t+1) n

theorem forward (hs : Shift G S) (x : X) (t : ℤ) (n i : ℕ) :
    (G (S^[i] x)).Width t n ↔ (G x).Width (t+i) n := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',hs]
    exact (ih (t+1)).trans (by rw [show t+1+↑i = t+↑(i+1) by omega])

theorem backward (hs : Shift G S) (x : X) (t : ℤ) (n i : ℕ) :
    (G (S.symm^[i] x)).Width t n ↔ (G x).Width (t-i) n := by
  have inv (x : X) (t : ℤ) : (G (S.symm x)).Width t n ↔ (G x).Width (t-1) n := by
    simpa using (hs (S.symm x) (t-1) n).symm
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',inv]
    exact (ih (t-1)).trans (by rw [show t-1-↑i = t-↑(i+1) by omega])

/-- Almost surely every cut has unbounded transverse width. -/
theorem unbounded_width (pres : MeasurePreserving S μ μ) (hs : Shift G S)
    (tests : ∀ t n, MeasurableSet {x | (G x).Width t n}) :
    ∀ᵐ x ∂μ, ∀ t n, ¬ (G x).Width t n := by
  classical
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro n
  let h : X → ℕ := fun x => if (G x).Width t n then 1 else 0
  have meas : Measurable h := Measurable.ite (tests t n) measurable_const measurable_const
  filter_upwards [recurrent_level S meas pres] with x ret
  intro w
  have yes (y : X) (eq : h y = h x) : (G y).Width t n := by
    by_contra neg
    simp [h,neg,w] at eq
  apply (G x).no_bilateral_width n t
  intro m
  obtain ⟨⟨i,hi,a⟩,⟨j,hj,b⟩⟩ := ret m
  exact ⟨⟨i,hi,(forward G S hs x t n i).mp (yes _ a)⟩,
    ⟨j,hj,(backward G S hs x t n j).mp (yes _ b)⟩⟩

def Represented (g : Roles α k) := ∀ x : ℤ, ∃ (s : State) (T : ℕ) (f : ℕ → α),
  LinePaint.separates x s.pos.1 (run s T).pos.1 ∧ ColumnTrace g.toCalls g.role 0 x s T f

theorem represented_contacts {g : Roles α k} (h : g.Represented) : g.Contacts := by
  intro x
  obtain ⟨s,T,f,cross,tr⟩ := h x
  exact external_column g.toCalls g.role x g.paired cross f tr

/-- Complete B91 contradiction once the indicated stationary data exist. -/
theorem no_stationary_counterexample [NeZero μ]
    (pres : MeasurePreserving S μ μ) (hs : Shift G S)
    (tests : ∀ t n, MeasurableSet {x | (G x).Width t n})
    (rep : ∀ᵐ x ∂μ, (G x).Represented) (near : ∀ᵐ x ∂μ, (G x).Near D) : False := by
  obtain ⟨x,⟨u,h⟩,e⟩ := (((unbounded_width G S pres hs tests).and rep).and near).exists
  obtain ⟨n,bd⟩ := (G x).finite_width (represented_contacts h) e 0
  exact u 0 n bd

end Langton.F63.Roles
