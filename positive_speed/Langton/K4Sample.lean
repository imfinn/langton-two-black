import Langton.K4Weighted
import Langton.K4Two

/-! # Two ranks, including disconnected samples

The recording stays on its original calendar. Only the law of the root is
changed. A retained date pays once if it lacks either a mate or its true
successor. No transition across a deleted gap is used. -/
namespace Langton.F63.B92
open Filter Finset MeasureTheory K4
open scoped ENNReal Topology
noncomputable section
open Classical

structure Slice (R k D L : ℕ) where
  a : Recording R k D L
  s : Finset ℕ
  sub : s ⊆ range a.T
  cover : ∀ t < a.T, Has a.S t → t ∈ s

namespace Slice
variable {R k D L : ℕ} (b : Slice R k D L)

def bad := b.s.filter fun t => ¬Has b.a.S t ∨ t+1 ∉ b.s
def pick (i : Fin b.s.card) : Fin b.a.T :=
  ⟨b.s.orderEmbOfFin rfl i,mem_range.mp (b.sub (b.s.orderEmbOfFin_mem rfl i))⟩
def sample (i : Fin b.s.card) : Film := b.a.root (b.pick i)

theorem inj : Function.Injective b.pick :=
  fun _ _ e => (b.s.orderEmbOfFin rfl).injective (congrArg Fin.val e)

theorem mem (i) : (b.pick i).val ∈ b.s := b.s.orderEmbOfFin_mem rfl i

theorem onto (t : Fin b.a.T) (m : t.val ∈ b.s) : ∃ i, b.pick i = t := by
  have e : univ.image (Fin.val ∘ b.pick) = b.s := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => b.mem i)) ?_
    rw [card_image_of_injective _ (Fin.val_injective.comp b.inj),card_univ,Fintype.card_fin]
  obtain ⟨i,_,a⟩ := mem_image.mp (e.symm ▸ m : t.val ∈ univ.image (Fin.val ∘ b.pick))
  exact ⟨i,Fin.ext a⟩

theorem good (i) (e : (b.pick i).val ∉ b.bad) :
    Has b.a.S (b.pick i) ∧ (b.pick i).val+1 ∈ b.s := by
  simpa [bad,b.mem i] using e

theorem count_move (w : Word) (hw : w=tick ∨ w=star) (U : Set Film) :
    (hits b.sample (rebase w ⁻¹' U)).card ≤ (hits b.sample U).card + b.bad.card := by
  let I := hits b.sample (rebase w ⁻¹' U)
  let p := fun i => (b.pick i).val ∉ b.bad
  change I.card ≤ _
  rw [← filter_card_add_filter_neg_card_eq_card (s:=I) p]
  refine Nat.add_le_add ?_ (card_le_card_of_injOn (fun i => (b.pick i).val)
    (fun _ hi => not_not.mp (mem_filter.mp hi).2) (Fin.val_injective.comp b.inj).injOn)
  have f := (b.a.move w).injective.comp b.inj
  rw [← card_image_of_injective _ f,← card_image_of_injective (hits b.sample U) b.inj]
  apply card_le_card
  refine image_subset_iff.mpr fun i hi => ?_
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  obtain ⟨has,nxt⟩ := b.good i e
  have m : (b.a.move w (b.pick i)).val ∈ b.s := by
    rcases hw with rfl|rfl
    · rwa [Recording.move_tick,Recording.rotate_val _ (mem_range.mp (b.sub nxt))]
    · rw [Recording.move_star]
      exact b.cover _ (Fin.isLt _) (b.a.partner_spec _ has).1
  obtain ⟨j,eq⟩ := b.onto _ m
  refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
  rw [sample,eq,Recording.action]
  exact (mem_filter.mp hi).2

theorem defects : (hits b.sample (bitEvent .defect)).card ≤ b.bad.card := by
  refine card_le_card_of_injOn (fun i => (b.pick i).val) ?_
    (Fin.val_injective.comp b.inj).injOn
  intro i hi
  by_contra hn
  obtain ⟨has,nxt⟩ := b.good i hn
  have ht := mem_range.mp (b.sub nxt)
  have m := (mem_filter.mp hi).2
  simp [bitEvent,sample,Recording.root,Recording.asks,has,not_le.mpr ht] at m

theorem heavy (col : Bool) (N : ℕ) :
    (hits b.sample (bitEvent (.heavy col N))).card*N ≤ (2*cap R k 2 D L)*b.s.card := by
  have sub : b.a.dates ⊆ b.s := fun t ht => b.cover t
    (mem_range.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2
  apply le_trans _ ((b.a.selected_heavy_count col N).trans
    (Nat.mul_le_mul_left _ (card_le_card sub)))
  exact Nat.mul_le_mul_right N (card_le_card_of_injOn b.pick
    (fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) b.inj.injOn)

variable {S : ℕ → Slice R k D L} {μ : Measure Film} {φ : ℕ → ℕ}

def thin (S : ℕ → Slice R k D L) := ∀ n, n*((S n).bad.card+1) < (S n).s.card

theorem invariant [IsProbabilityMeasure μ] (sp : thin S) (mono : StrictMono φ)
    (lim : ∀ U, IsClopen U → Tendsto (fun j => freq (S (φ j)).sample U) atTop (𝓝 (μ U)))
    (w : Word) : MeasurePreserving (shift w) μ μ := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    have e : ⇑(shift 1) = id := funext fun x => rebase_one x
    rw [e]
    exact MeasurePreserving.id μ
  | Cp a =>
    refine almost_invariant (T:=fun n => (S n).s.card) (r:=fun n => (S n).sample) (f:=rebase (FreeGroup.of a)) mono lim (rebase_cont _) ?_
    exact fun n U => ⟨_,sp n,((S n).count_move _ (by cases a; exact .inl rfl; exact .inr rfl) U).trans
      (Nat.add_le_add_left (Nat.le_succ _) _)⟩
  | Ci a ih => exact MeasurePreserving.symm _ ih
  | Cm u v a b =>
    have e : ⇑(shift (u*v)) = shift v ∘ shift u := funext (rebase_mul u v)
    rw [e]
    exact b.comp a

private theorem mass (sp : thin S) (mono : StrictMono φ)
    (lim : ∀ U, IsClopen U → Tendsto (fun j => freq (S (φ j)).sample U) atTop (𝓝 (μ U)))
    (u : Test) {N K : ℕ}
    (count : ∀ᶠ n in atTop,
      (hits (S n).sample (bitEvent u)).card*N ≤ K*(S n).s.card) :
    μ (bitEvent u) * N ≤ (K : ℝ≥0∞) := by
  refine le_of_tendsto (ENNReal.Tendsto.mul_const (lim _ (bit_clopen u))
    (Or.inr (ENNReal.natCast_ne_top N))) ?_
  filter_upwards [mono.tendsto_atTop.eventually count] with j hj
  have pos := (Nat.zero_le _).trans_lt (sp (φ j))
  change ((hits (S (φ j)).sample (bitEvent u)).card : ℝ≥0∞)/(S (φ j)).s.card * N ≤ _
  rw [← ENNReal.mul_div_right_comm]
  apply (ENNReal.div_le_iff (by exact_mod_cast pos.ne') (ENNReal.natCast_ne_top _)).mpr
  exact_mod_cast hj

private theorem regular (sp : thin S) (mono : StrictMono φ)
    (lim : ∀ U, IsClopen U → Tendsto (fun j => freq (S (φ j)).sample U) atTop (𝓝 (μ U)))
    (pres : ∀ w, MeasurePreserving (shift w) μ μ) :
    ∀ᵐ x ∂μ, ∀ w, x (w,.defect) = false ∧ ∀ col, ∃ N, x (w,.heavy col N) = false := by
  have nil : μ (bitEvent .defect) = 0 := by
    refine nonpos_iff_eq_zero.mp (squeeze_nat (K:=1) ?_)
    intro N
    rw [zero_mul,zero_add]
    apply mass sp mono lim
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [one_mul,mul_comm]
    exact (Nat.mul_le_mul hn ((S n).defects.trans (Nat.le_succ _))).trans (sp n).le
  have clean := measure_zero_iff_ae_nmem.mp nil
  have bounds : ∀ᵐ x ∂μ, ∀ col, ∃ N, x (1,.heavy col N) = false := by
    apply ae_all_iff.mpr
    intro col
    have small : μ (⋂ N : ℕ, bitEvent (.heavy col N)) = 0 := by
      refine nonpos_iff_eq_zero.mp (squeeze_nat (K:=2*cap R k 2 D L) ?_)
      intro N
      rw [zero_mul,zero_add]
      exact (mul_le_mul_right' (measure_mono (μ:=μ)
        (Set.iInter_subset (fun m => bitEvent (.heavy col m)) N)) (N : ℝ≥0∞)).trans
        (mass sp mono lim _ (Eventually.of_forall fun n => (S n).heavy col N))
    filter_upwards [measure_zero_iff_ae_nmem.mp small] with x hx
    by_contra! all
    apply hx
    exact Set.mem_iInter.mpr (fun i => by simpa [bitEvent] using all i)
  apply ae_all_iff.mpr
  intro w
  filter_upwards [(pres w).quasiMeasurePreserving.ae (clean.and bounds)] with x h
  simpa [bitEvent,shift,rebase] using h

theorem impossible (S : ℕ → Slice R 2 D L) (sp : thin S) : False := by
  obtain ⟨μ,φ,prob,mono,lim⟩ := B91.clopen_limit (T:=fun n => (S n).s.card)
    (fun n => (Nat.zero_le _).trans_lt (sp n)) (fun n => (S n).sample)
  letI : IsProbabilityMeasure μ := prob
  have pres := invariant sp mono lim
  let A := fun n => (S n).a
  have rep : ∀ᵐ x ∂μ, Nonempty (Replay A x) := by
    filter_upwards [B91.ae_arbitrarily_late (T:=fun n => (S n).s.card) (r:=fun n => (S n).sample) mono lim,regular (S:=S) sp mono lim pres] with x hx g
    refine ⟨(replay_of_support (A:=A) ?_ g).choose⟩
    intro U op mem N
    obtain ⟨n,ge,i,hi⟩ := hx U op mem N
    exact ⟨n,ge,(S n).pick i,hi⟩
  have limited : ∀ᵐ x ∂μ, ColumnCap x (cap R 2 2 D L) := rep.mono fun _ h => h.some.columnCap
  obtain ⟨x,⟨h⟩,esc,recurs⟩ := (rep.and ((ae_escapes pres rep limited).and (ae_recurs pres))).exists
  letI : LocallyFiniteOrder h.Role := LocallyFiniteOrder.ofFiniteIcc (h.finite_intervals esc)
  exact h.two_impossible (h.priority esc recurs) esc recurs
end Slice

theorem broken_bound (R D L : ℕ) :
    ∃ C : ℕ, ∀ (B : Recording R 2 D L) (s : Finset ℕ), s ⊆ range B.T →
      (∀ t < B.T, Has B.S t → t ∈ s) →
      s.card ≤ C * ((s.filter (fun t => ¬Has B.S t ∨ t+1 ∉ s)).card + 1) := by
  by_contra! bad
  choose A s sub cover sp using bad
  exact Slice.impossible (fun n => ⟨A n,s n,sub n,cover n⟩) sp

end
end Langton.F63.B92
