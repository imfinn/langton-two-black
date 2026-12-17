import Langton.F63Observable
import Langton.F63LineCharge
import Langton.F63Stationary

/-! # The exact outstanding bridge for B91

This file separates the sequence of bad finite recordings from the
stationary matched-role model. The transfer between them is an explicit
hypothesis. No passage to a stationary limit is claimed here.
-/

namespace Langton.F63
open MeasureTheory Finset

/-- A two-element aligned chain is exactly the strict pair test. -/
theorem line_pair {S : Finset V} {D L : ℕ} :
    LineNest S 2 D L ↔ ∃ I ∈ S, ∃ J ∈ S, NestPair D L I J := by
  constructor
  · rintro ⟨f,_,_,m,p⟩
    exact ⟨_,(m 0).1,_,(m 1).1,p 0 1 (by decide)⟩
  · rintro ⟨I,i,J,j,p⟩
    have saved := p
    obtain ⟨eq,_,l,m,r⟩ := p
    have same : ∃ col, axis col I.site = axis col J.site := by
      rcases eq with e|e
      · exact ⟨true,e⟩
      · exact ⟨false,e⟩
    obtain ⟨col,h⟩ := same
    refine ⟨![I,J],col,axis col I.site,?_,?_⟩
    · intro a
      fin_cases a
      · exact ⟨i,rfl,show I.w+L ≤ I.r by omega⟩
      · exact ⟨j,h.symm,m⟩
    · intro a b ab
      have ea : a = 0 := Fin.ext (by omega)
      have eb : b = 1 := Fin.ext (by omega)
      subst a
      subst b
      exact saved

namespace B91

/-- A residual ledger after deletion. All calls still use original dates. -/
structure Recording (R k D L : ℕ) where
  c : State
  T : ℕ
  S : Finset V
  ρ : V → ℕ
  sound : Sound c T S
  full : ∀ I ∈ S, Full T I
  ranked : Ranked S R k ρ
  free : ¬ LineNest S 2 D L
  cap_at : ∀ t col z, (lineAt S t col z).card ≤ cap R k 2 D L

variable {R k D L : ℕ} {α : Type*}

def Sparse (A : ℕ → Recording R k D L) :=
  ∀ n, n * ((holes (A n).S (A n).T).card + 1) < (A n).T

theorem sequence_iff :
    ¬ Residual R k 2 D L ↔ ∃ A : ℕ → Recording R k D L, Sparse A := by
  constructor
  · intro no
    unfold Residual at no
    push_neg at no
    choose c T S ρ s f r h b lt using no
    exact ⟨fun n => ⟨c n,T n,S n,ρ n,s n,f n,r n,h n,b n⟩,lt⟩
  · rintro ⟨A,a⟩ ⟨C,est⟩
    let u := A C
    exact not_le_of_gt (a C) (est u.c u.T u.S u.ρ u.sound u.full u.ranked u.free u.cap_at)

/-- Finite comparisons needed for just two actual versions in one sample.
    Every order gap between distinct roles can be required as large as L. -/
def Realizes (A : ℕ → Recording R k D L) (g : Roles α k) :=
  ∀ i j, g.role i < g.role j → g.role j < g.role (g.mate j) →
    g.role (g.mate j) < g.role (g.mate i) →
    ∃ n, ∃ I ∈ (A n).S, ∃ J ∈ (A n).S, I.site - J.site = g.pos i - g.pos j ∧
      I.w + L ≤ J.w ∧ J.w + L ≤ J.r ∧ J.r + L ≤ I.r

theorem inherits_near {A : ℕ → Recording R k D L} {g : Roles α k}
    (h : Realizes A g) : g.Near D := by
  intro i j p ne q x
  have use (u) (eq : g.pos u = g.pos j) (a : g.role i < g.role u)
      (b : g.role u < g.role (g.mate u)) (c : g.role (g.mate u) < g.role (g.mate i)) :
      ((g.pos i).2 - (g.pos j).2).natAbs ≤ D := by
    obtain ⟨n,I,s,J,t,v,times⟩ := h i u a b c
    rw [eq] at v
    have vx := congrArg Prod.fst v
    have vy := congrArg Prod.snd v
    simp only [Prod.fst_sub,Prod.snd_sub] at vx vy
    by_contra! far
    exact (A n).free (line_pair.mpr ⟨I,s,J,t,Or.inl (by omega),
      by unfold sep;omega,times⟩)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact use j rfl (by omega) lt (by omega)
  · exact use (g.mate j) (g.mate_pos _) (by omega) (by rw [g.paired];exact gt)
      (by rw [g.paired];omega)

/-- The stationary data still needed from a sparse sequence. The model
    can be indexed by natural numbers on its countable call component.
    Only the cut width tests need to be observable. -/
def Transfer (R k D L : ℕ) : Prop :=
  ∀ A : ℕ → Recording R k D L, Sparse A →
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (S : X ≃ᵐ X) (G : X → Roles ℕ k),
      MeasurePreserving S μ μ ∧ Roles.Shift G S ∧
      (∀ t n, MeasurableSet {x | (G x).Width t n}) ∧
      (∀ᵐ x ∂μ, (G x).Represented) ∧ (∀ᵐ x ∂μ, Realizes A (G x))

theorem estimate_of_transfer (hk : 0 < k) (hl : 0 < L) (h : Transfer R k D L) :
    LineEstimate R k 2 D L := by
  apply (reduce_lines hk (by decide : 0 < 2) hl).mpr
  by_contra no
  obtain ⟨A,sp⟩ := sequence_iff.mp no
  obtain ⟨X,m,μ,prob,S,G,p,s,t,rep,realizes⟩ := h A sp
  exact Roles.no_stationary_counterexample G S p s t rep
    (realizes.mono fun _ v => inherits_near v)

/-- Linear form for *genuine* observed versions, with no additive constant
    once the recording is sufficiently long. Conditional on Transfer. -/
theorem linear_of_transfer (hk : 0 < k) (hl : 0 < L) (h : Transfer R k D L) :
    ∃ C T₀ : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V), T₀ ≤ T →
      (∀ I ∈ S, Genuine c T I) →
      ∃ P Q, Packing S R k P ∧ NestPacking S 2 D L Q ∧
        T ≤ C * ((holes S T).card + P.card + Q.card) := by
  obtain ⟨C,est⟩ := estimate_of_transfer hk hl h
  refine ⟨2*C+1,2*C+1,by omega,?_⟩
  intro c T S lt g
  obtain ⟨P,Q,p,q,le⟩ := est c T S (fun I i => (genuine_iff.mp (g I i)).1)
    (fun I i => (genuine_iff.mp (g I i)).2)
  refine ⟨P,Q,p,q,?_⟩
  rw [show (holes S T).card + 1 + P.card + Q.card =
    (holes S T).card + P.card + Q.card + 1 by omega,Nat.mul_succ] at le
  rw [add_mul,mul_assoc,one_mul]
  omega

end B91
end Langton.F63
