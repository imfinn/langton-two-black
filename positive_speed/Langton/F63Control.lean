import Langton.F63TrafficExterior

/-!
# C72 §5. Finite width controls for two rows

The seed is black at (0,1) and the interior bottom sites. We check
the ordinary orbit, including its first exit. For each prefix, we
exclude long paths among *all* completed versions, simultaneously for
every spatial threshold. The finite checks below concern specified
widths only. They do not establish the asymptotic width coefficient.
-/

namespace Langton.F63.Traffic.Control
open Finset

def seed (d : ℕ) : State :=
  ⟨fun p => decide (p = (0,1) ∨ (0 < p.1 ∧ p.1 < d ∧ p.2 = 0)),(0,1),.south⟩

theorem finite (d : ℕ) : FiniteInk (seed d) := by
  let E : Finset Point := insert (0,1) ((range d).image (fun x : ℕ => ((x:ℤ),0)))
  apply (finite_toSet E).subset
  intro p hp
  change (seed d).board p = true at hp
  simp only [seed,decide_eq_true_eq] at hp
  rcases hp with rfl|⟨l,r,b⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.mpr
      ⟨p.1.toNat,mem_range.mpr (by omega),Prod.ext (by dsimp;omega) b.symm⟩)

/-- Endpoint pairs use the same one-based dates as versions in F63Trace. -/
private structure Certificate (d : ℕ) (A : List (ℕ × ℕ)) : Prop where
  inside : ∀ i : Fin (6*d), InRect 0 0 (d+1) (run (seed d) i).pos
  exit : (run (seed d) (6*d)).pos = ((d:ℤ),2) ∧ (run (seed d) (6*d)).dir = .north
  cover : ∀ w r : Fin (6*d), w.val < r.val → read (seed d) w = false →
    read (seed d) r = true → (run (seed d) w).pos = (run (seed d) r).pos →
      (w.val+1,r.val+1) ∈ A
  rank : ∀ I ∈ A, ∀ J ∈ A, I.1 < J.1 → I.2 < J.2 → I.2 ≤ 4*d ∧ 4*d < J.2

set_option maxHeartbeats 2000000 in
private theorem three : Certificate 3 [(5,9),(2,10),(11,15),(8,16),(6,18)] := by
  constructor
  · unfold InRect; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxHeartbeats 2000000 in
private theorem five : Certificate 5
    [(9,13),(6,14),(5,17),(2,18),(19,23),(16,24),(15,27),(12,28),(10,30)] := by
  constructor
  · unfold InRect; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

variable {d : ℕ} {A : List (ℕ × ℕ)}

/-- The single visit includes all calls right up to the northward exit.
Paths are forbidden on actual completed pairs, even without a cutoff. -/
structure Check (d : ℕ) : Prop where
  ink : FiniteInk (seed d)
  visits_all : ∀ T, 0 < T → T ≤ 6*d →
    visits (seed d) T 0 0 (d+1) = range T ∧ runCount (visits (seed d) T 0 0 (d+1)) T = 1
  exit : (run (seed d) (6*d)).pos = ((d:ℤ),2) ∧ (run (seed d) (6*d)).dir = .north
  short : ∀ R f, ¬ CompletedPath (seed d) (4*d) R 1 f
  long : ∀ R f, ¬ CompletedPath (seed d) (6*d) R 2 f

private theorem listed (h : Certificate d A) {T : ℕ} (le : T ≤ 6*d)
    {I : V} (g : Genuine (seed d) T I) : (I.w,I.r) ∈ A ∧ I.r ≤ T := by
  obtain ⟨w,r,a,b,lt,fin,pos,white,pos',black,_⟩ := g
  rw [a,b]
  exact ⟨h.cover ⟨w,by omega⟩ ⟨r,by omega⟩ lt white black (pos.trans pos'.symm),fin⟩

private theorem checked (h : Certificate d A) : Check d := by
  classical
  refine ⟨finite d,?_,h.exit,?_,?_⟩
  · intro T ht le
    have eq : visits (seed d) T 0 0 (d+1) = range T := by
      apply filter_true_of_mem
      intro t ht
      exact h.inside ⟨t,(mem_range.mp ht).trans_le le⟩
    have one : ((range T).filter (fun t => t ∈ range T ∧ (t = 0 ∨ t-1 ∉ range T))) = {0} := by
      ext t
      simp only [mem_filter,mem_range,mem_singleton]
      omega
    rw [eq,runCount,one]
    simp
  · intro R f path
    obtain ⟨a,_⟩ := listed h (by omega) (path.1 0 (by decide))
    obtain ⟨b,fin⟩ := listed h (by omega) (path.1 1 (by decide))
    have edge := path.2 0 (by decide)
    exact not_le_of_gt (h.rank _ a _ b edge.1 edge.2.2.1).2 fin
  · intro R f path
    have a := (listed h le_rfl (path.1 0 (by decide))).1
    have b := (listed h le_rfl (path.1 1 (by decide))).1
    have c := (listed h le_rfl (path.1 2 (by decide))).1
    have x := path.2 0 (by decide)
    have z := path.2 1 (by decide)
    exact not_le_of_gt (h.rank _ a _ b x.1 x.2.2.1).2 (h.rank _ b _ c z.1 z.2.2.1).1

theorem width_four : Check 3 := checked three
theorem width_six : Check 5 := checked five

end Langton.F63.Traffic.Control
