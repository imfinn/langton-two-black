import Langton.B92Outer

/-!
# Restricting the four-rank replay to selected native dates

Transfer an entire finite sample of calls to one recording. Retain versions
incident to its interior and keep all original dates. Calls on its boundary
may be unpaired or missing their successor. No synthetic successor is used.
The resulting sample admits two ranks at a possibly larger threshold.
-/

namespace Langton.F63.B92
open Filter Finset
open scoped Classical

variable {R D L R' : ℕ}

namespace Recording

/-- Both lifetimes must exceed the spatial threshold for a crossing,
since each contains an endpoint of the other. -/
theorem long_crossing (a : Recording R 4 D L) {I J : V}
    (hi : I ∈ a.S) (hj : J ∈ a.S) (q : Arrow R' I J) :
    I.w+R' < I.r ∧ J.w+R' < J.r := by
  obtain ⟨w,r,iw,ir,_,_,pw,_,pr,_,_⟩ := genuine (a.sound I hi) (a.full I hi)
  obtain ⟨t,u,jt,ju,_,_,pt,_,_⟩ := genuine (a.sound J hj) (a.full J hj)
  obtain ⟨wt,tr,ru,d⟩ := q
  change R' < Langton.F63.sup I.site J.site at d
  have f := sup_run a.c w t (by omega)
  have s := sup_run a.c t r (by omega)
  rw [pw,pt,sup_symm] at f
  rw [pr,pt] at s
  omega

/-- After relabeling, only the middle ranks can participate in any arrow. -/
theorem reduced_ranks (a : Recording R 4 D L) (hr : R ≤ R') {S : Finset V}
    (sub : S ⊆ a.S)
    (ok : ∀ I ∈ S, a.ρ I = 1 ∨ a.ρ I = 2 ∨ I.r ≤ I.w + R') :
    Ranked S R' 2 (fun I => min 1 (a.ρ I - 1)) := by
  refine ⟨fun _ _ => (min_le_left _ _).trans_lt (by decide),?_⟩
  intro I hi J hj q
  have old : Arrow R I J := ⟨q.1,q.2.1,q.2.2.1,hr.trans_lt q.2.2.2⟩
  have ord := a.ranked.2 _ (sub hi) _ (sub hj) old
  have long := a.long_crossing (sub hi) (sub hj) q
  have okI := ok _ hi
  have okJ := ok _ hj
  dsimp only
  omega

end Recording

namespace Replay

variable {A : ℕ → Recording R 4 D L} {x : Film} (h : Replay A x)

/-- All finite samples of pairwise distinct replay calls are eventually
realized injectively on a common native recording. -/
theorem distinct_dates (O : Finset Word)
    (sep : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → h.Before a b ∨ h.Before b a) :
    ∀ᶠ i in atTop, Set.InjOn (h.time i) (O : Set Word) := by
  have test (a : Word) (ha : a ∈ O) (b : Word) (hb : b ∈ O) :
      ∀ᶠ i in atTop, h.time i a = h.time i b → a = b := by
    by_cases eq : a = b
    · exact Eventually.of_forall (fun _ _ => eq)
    rcases sep a ha b hb eq with e|e
    · exact e.mono fun _ lt eq => (lt.ne eq).elim
    · exact e.mono fun _ lt eq => (lt.ne eq.symm).elim
  filter_upwards [(eventually_all_finset O).mpr fun a ha =>
    (eventually_all_finset O).mpr fun b hb => test a ha b hb] with i hi
  exact fun a ha b hb => hi a ha b hb

/-- Produce one native recording and a subset of original dates with at
most one lost mate or forward step per shell call. Closure of the interior
under either move is required only up to equality of actual calls. -/
theorem restrict_two (hr : R ≤ R') (O I : Finset Word) (sub : I ⊆ O)
    (sep : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → h.Before a b ∨ h.Before b a)
    (closed : ∀ w ∈ I,
      (∃ v ∈ O, ∀ᶠ i in atTop, h.time i (w*star) = h.time i v) ∧
      (∃ v ∈ O, ∀ᶠ i in atTop, h.time i (w*tick) = h.time i v))
    (ok : ∀ w ∈ I, ∀ j, x (w,.rank j) = true → j = 1 ∨ j = 2 ∨
      (∃ z : ℤ, z.natAbs ≤ R' ∧ ∀ᶠ i in atTop,
        (h.time i (w*star) : ℤ) = h.time i w + z)) :
    ∃ B : Recording R' 2 0 (cap R 4 2 D L), ∃ s : Finset ℕ,
      s ⊆ range B.T ∧ (∀ t < B.T, Has B.S t → t ∈ s) ∧ s.card = O.card ∧
      (s.filter (fun t => ¬ Has B.S t ∨ t+1 ∉ s)).card ≤ O.card-I.card := by
  have test (w : Word) (hw : w ∈ I) : ∀ᶠ i in atTop,
      h.vert i w ∈ (A (h.n i)).S ∧
      ((A (h.n i)).ρ (h.vert i w) = 1 ∨ (A (h.n i)).ρ (h.vert i w) = 2 ∨
        (h.vert i w).r ≤ (h.vert i w).w + R') ∧
      EndAt (h.vert i w) (h.time i w) ∧
      (∀ t, EndAt (h.vert i w) t → t ∈ O.image (h.time i)) ∧
      h.time i w + 1 ∈ O.image (h.time i) := by
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := closed w hw
    obtain ⟨j,_,rank⟩ := h.rank_exists w
    have rr : ∀ᶠ i in atTop, j = 1 ∨ j = 2 ∨ (h.vert i w).r ≤ (h.vert i w).w + R' := by
      rcases ok w hw j rank with e|e|⟨z,b,t⟩
      · exact Eventually.of_forall (fun _ => .inl e)
      · exact Eventually.of_forall (fun _ => .inr (.inl e))
      filter_upwards [h.endpoints w,t] with i a eq
      exact .inr (.inr (by omega))
    filter_upwards [eu,ev,h.tick_time w,h.at_vertex w,h.rank w rank,rr,h.endpoints w]
      with i ueq veq tt a rk r ends
    refine ⟨a.1,by rw [rk];exact r,by unfold EndAt;omega,?_,
      mem_image.mpr ⟨v,hv,veq.symm.trans tt⟩⟩
    intro t ht
    unfold EndAt at ht
    rcases show h.time i w = t ∨ h.time i u = t by omega with e|e
    · exact mem_image.mpr ⟨w,sub hw,e⟩
    · exact mem_image.mpr ⟨u,hu,e⟩
  obtain ⟨i,inj,good⟩ := ((h.distinct_dates O sep).and ((eventually_all_finset I).mpr test)).exists
  let a := A (h.n i)
  let S := I.image (h.vert i)
  let s := O.image (h.time i)
  have subset : S ⊆ a.S := by
    intro J m
    obtain ⟨w,hw,rfl⟩ := mem_image.mp m
    exact (good w hw).1
  have rank : Ranked S R' 2 (fun J => min 1 (a.ρ J - 1)) := by
    apply a.reduced_ranks hr subset
    intro J m
    obtain ⟨w,hw,rfl⟩ := mem_image.mp m
    exact (good w hw).2.1
  have lines : ∀ t col z, (lineAt S t col z).card ≤ cap R' 2 2 0 (cap R 4 2 D L) := by
    intro t col z
    have incl : lineAt S t col z ⊆ lineAt a.S t col z := by
      intro J m
      obtain ⟨m1,m2⟩ := mem_lineAt.mp m
      exact mem_lineAt.mpr ⟨subset m1,m2⟩
    exact (card_le_card incl).trans ((a.cap_at t col z).trans (Nat.le_add_right _ _))
  let B : Recording R' 2 0 (cap R 4 2 D L) :=
    ⟨a.c,a.T,S,_,fun _ m => a.sound _ (subset m),fun _ m => a.full _ (subset m),rank,lines⟩
  have card : s.card = O.card := card_image_of_injOn inj
  refine ⟨B,s,?_,?_,card,?_⟩
  · intro t mt
    obtain ⟨w,_,rfl⟩ := mem_image.mp mt
    exact mem_range.mpr (h.idx i w).isLt
  · intro t _ ht
    obtain ⟨J,m,e⟩ := ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (show J ∈ S from m)
    exact (good w hw).2.2.2.1 t e
  · have incl : I.image (h.time i) ⊆ s := image_subset_image sub
    have shell : (s.filter (fun t => ¬ Has B.S t ∨ t+1 ∉ s)) ⊆ s \ I.image (h.time i) := by
      intro t ht
      obtain ⟨mt,bad⟩ := mem_filter.mp ht
      refine mem_sdiff.mpr ⟨mt,?_⟩
      intro u
      obtain ⟨w,hw,rfl⟩ := mem_image.mp u
      rcases bad with no|no
      · exact no ⟨_,mem_image_of_mem (h.vert i) hw,(good w hw).2.2.1⟩
      · exact no (good w hw).2.2.2.2
    have ci : (I.image (h.time i)).card = I.card := card_image_of_injOn (inj.mono sub)
    exact (card_le_card shell).trans_eq (by rw [card_sdiff incl,card,ci])

end Replay
end Langton.F63.B92
