import Langton.DelayedTurnWidth

/-! Diameter bounds for diagonal confinement, with the initial head square included. -/

namespace Langton

/-- The initial black squares together with the ant's starting square. -/
def seedSites (c : State) : Set Point := insert c.pos {p : Point | c.board p = true}

/-- Chebyshev distance on the square lattice. -/
def gridDistance (p q : Point) : ℕ := max (p.1 - q.1).natAbs (p.2 - q.2).natAbs

def SeedDiameterLE (c : State) (D : ℕ) : Prop :=
  ∀ p ∈ seedSites c, ∀ q ∈ seedSites c, gridDistance p q ≤ D

private theorem seedSites_finite (c : State) (hfin : FiniteInk c) : (seedSites c).Finite :=
  Set.Finite.insert c.pos hfin

/-- The greatest distance between two initial sites, including the starting square. -/
noncomputable def seedDiameter (c : State) (hfin : FiniteInk c) : ℕ :=
  let sites := (seedSites_finite c hfin).toFinset
  (sites ×ˢ sites).sup fun pq => gridDistance pq.1 pq.2

theorem seedDiameterLE_iff (c : State) (hfin : FiniteInk c) (D : ℕ) :
    SeedDiameterLE c D ↔ seedDiameter c hfin ≤ D := by
  let sites := (seedSites_finite c hfin).toFinset
  have mem (p : Point) : p ∈ sites ↔ p ∈ seedSites c := Set.Finite.mem_toFinset _
  change SeedDiameterLE c D ↔ (sites ×ˢ sites).sup _ ≤ D
  constructor
  · intro diam
    apply Finset.sup_le
    rintro ⟨p, q⟩ hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    exact diam p ((mem p).mp hp) q ((mem q).mp hq)
  · intro bound p hp q hq
    have pair : (p, q) ∈ sites ×ˢ sites := Finset.mem_product.mpr
      ⟨(mem p).mpr hp, (mem q).mpr hq⟩
    exact (Finset.le_sup (f := fun pq => gridDistance pq.1 pq.2) pair).trans bound

/-- Use lattice coordinates relative to the given origin. -/
def rebase (c : State) (origin : Point) : State :=
  ⟨fun q => c.board (origin + q), c.pos - origin, c.dir⟩

theorem run_rebase_pos (c : State) (origin : Point) (t : ℕ) :
    (run (rebase c origin) t).pos = (run c t).pos - origin := by
  have trace := forever_prefix_in_region c (rebase c origin) (fun _ => True) rfl
    (fun z _ => by
      change c.board (c.pos + z) = c.board (origin + (c.pos - origin + z))
      congr 1
      abel) (fun _ => trivial) t
  have pos := (trace.1 t le_rfl).1
  change (run c t).pos - c.pos = (run (rebase c origin) t).pos - (c.pos - origin) at pos
  calc
    (run (rebase c origin) t).pos =
        ((run (rebase c origin) t).pos - (c.pos - origin)) + (c.pos - origin) := by abel
    _ = (run c t).pos - origin := by rw [← pos]; abel

private theorem fitsProjection_rebase_iff (π : Point →+ ℤ) (c : State) (origin : Point) (w : ℕ) :
    (∃ s : ℤ, ∀ t, (π (run (rebase c origin) t).pos - s).natAbs ≤ w) ↔
      (∃ s : ℤ, ∀ t, (π (run c t).pos - s).natAbs ≤ w) := by
  have levels (s : ℤ) (t : ℕ) : π (run (rebase c origin) t).pos - s =
      π (run c t).pos - (s + π origin) := by
    rw [run_rebase_pos, map_sub]
    ring
  constructor
  · rintro ⟨s, bound⟩
    exact ⟨s + π origin, fun t => by rw [← levels]; exact bound t⟩
  · rintro ⟨s, bound⟩
    refine ⟨s - π origin, fun t => ?_⟩
    rw [levels, sub_add_cancel]
    exact bound t

theorem fitsDiagonalStrip_rebase_iff (c : State) (origin : Point) (w : ℕ) :
    FitsDiagonalStrip (rebase c origin) w ↔ FitsDiagonalStrip c w :=
  or_congr (fitsProjection_rebase_iff diagonalHom c origin w)
    (fitsProjection_rebase_iff (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) c origin w)

theorem fitsDiagonalStrip_mono {c : State} {v w : ℕ} (h : v ≤ w) :
    FitsDiagonalStrip c v → FitsDiagonalStrip c w := by
  rintro (⟨s, bound⟩ | ⟨s, bound⟩)
  · exact Or.inl ⟨s, fun t => (bound t).trans h⟩
  · exact Or.inr ⟨s, fun t => (bound t).trans h⟩

private def seedBox (D : ℕ) : Finset Point :=
  Finset.Icc (0 : ℤ) D ×ˢ Finset.Icc (0 : ℤ) D

private theorem mem_seedBox {D : ℕ} {p : Point} :
    p ∈ seedBox D ↔ (0 ≤ p.1 ∧ p.1 ≤ (D : ℤ)) ∧ (0 ≤ p.2 ∧ p.2 ≤ (D : ℤ)) := by
  simp only [seedBox, Finset.mem_product, Finset.mem_Icc]

/-- A label consists of a head square, heading and set of black squares. -/
abbrev SeedLabel := Point × (Dir × Finset Point)

/-- All seed labels in a square of side `D+1`, including the head square. -/
def seedLabels (D : ℕ) : Finset SeedLabel :=
  seedBox D ×ˢ ((Finset.univ : Finset Dir) ×ˢ (seedBox D).powerset)

def seedOfLabel (a : SeedLabel) : State := ⟨fun q => decide (q ∈ a.2.2), a.1, a.2.1⟩

theorem card_seedLabels (D : ℕ) :
    (seedLabels D).card = 4 * (D + 1)^2 * 2^((D + 1)^2) := by
  have interval : (Finset.Icc (0 : ℤ) (D : ℤ)).card = D + 1 := by
    rw [Int.card_Icc]
    omega
  have box : (seedBox D).card = (D + 1)^2 := by
    rw [seedBox, Finset.card_product, interval, pow_two]
  have dirs : (Finset.univ : Finset Dir).card = 4 := by decide
  simp only [seedLabels, Finset.card_product, Finset.card_powerset, box, dirs]
  ac_rfl

private theorem seedLabels_mono : Monotone seedLabels := by
  intro D E h a ha
  have box : seedBox D ⊆ seedBox E := by
    intro p hp
    obtain ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ := mem_seedBox.mp hp
    exact mem_seedBox.mpr ⟨⟨hx₀, hx₁.trans (Int.ofNat_le.mpr h)⟩,
      ⟨hy₀, hy₁.trans (Int.ofNat_le.mpr h)⟩⟩
  obtain ⟨pos, dirPaint⟩ := Finset.mem_product.mp ha
  obtain ⟨dir, paint⟩ := Finset.mem_product.mp dirPaint
  exact Finset.mem_product.mpr ⟨box pos, Finset.mem_product.mpr
    ⟨dir, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp paint).trans box)⟩⟩

theorem seedOfLabel_finite (a : SeedLabel) : FiniteInk (seedOfLabel a) := by
  apply a.2.2.finite_toSet.subset
  intro p hp
  exact of_decide_eq_true hp

theorem seedOfLabel_diameter {D : ℕ} {a : SeedLabel} (ha : a ∈ seedLabels D) :
    SeedDiameterLE (seedOfLabel a) D := by
  obtain ⟨pos, dirPaint⟩ := Finset.mem_product.mp ha
  have paint := Finset.mem_powerset.mp (Finset.mem_product.mp dirPaint).2
  have sites (p : Point) (hp : p ∈ seedSites (seedOfLabel a)) : p ∈ seedBox D := by
    rcases Set.mem_insert_iff.mp hp with same | black
    · change p = a.1 at same
      exact same ▸ pos
    · exact paint (of_decide_eq_true black)
  intro p hp q hq
  obtain ⟨⟨px₀, px₁⟩, ⟨py₀, py₁⟩⟩ := mem_seedBox.mp (sites p hp)
  obtain ⟨⟨qx₀, qx₁⟩, ⟨qy₀, qy₁⟩⟩ := mem_seedBox.mp (sites q hq)
  exact max_le ((natAbs_le_iff_bounds _ _).mpr ⟨by omega, by omega⟩)
    ((natAbs_le_iff_bounds _ _).mpr ⟨by omega, by omega⟩)

private theorem rebase_into_seedLabels (c : State) (hfin : FiniteInk c) (D : ℕ)
    (diam : SeedDiameterLE c D) :
    ∃ origin, ∃ a ∈ seedLabels D, rebase c origin = seedOfLabel a := by
  let sites := (seedSites_finite c hfin).toFinset
  have mem (p : Point) : p ∈ sites ↔ p ∈ seedSites c := Set.Finite.mem_toFinset _
  have head : c.pos ∈ seedSites c := Set.mem_insert _ _
  let xs := sites.image Prod.fst
  let ys := sites.image Prod.snd
  have xsNonempty : xs.Nonempty := ⟨c.pos.1, Finset.mem_image_of_mem _ ((mem c.pos).mpr head)⟩
  have ysNonempty : ys.Nonempty := ⟨c.pos.2, Finset.mem_image_of_mem _ ((mem c.pos).mpr head)⟩
  let xmin := xs.min' xsNonempty
  let ymin := ys.min' ysNonempty
  let origin : Point := (xmin, ymin)
  obtain ⟨px, hpx, xeq⟩ := Finset.mem_image.mp (Finset.min'_mem xs xsNonempty)
  obtain ⟨py, hpy, yeq⟩ := Finset.mem_image.mp (Finset.min'_mem ys ysNonempty)
  have inBox (p : Point) (hp : p ∈ seedSites c) : p - origin ∈ seedBox D := by
    refine mem_seedBox.mpr ?_
    change (0 ≤ p.1 - xmin ∧ p.1 - xmin ≤ (D : ℤ)) ∧
      (0 ≤ p.2 - ymin ∧ p.2 - ymin ≤ (D : ℤ))
    have xlow : xmin ≤ p.1 := Finset.min'_le xs _ (Finset.mem_image_of_mem _ ((mem p).mpr hp))
    have ylow : ymin ≤ p.2 := Finset.min'_le ys _ (Finset.mem_image_of_mem _ ((mem p).mpr hp))
    have xhigh := ((natAbs_le_iff_bounds _ _).mp
      ((le_max_left _ _).trans (diam p hp px ((mem px).mp hpx)))).2
    have yhigh := ((natAbs_le_iff_bounds _ _).mp
      ((le_max_right _ _).trans (diam p hp py ((mem py).mp hpy)))).2
    change px.1 = xmin at xeq
    change py.2 = ymin at yeq
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  let paint := (seedBox D).filter fun q => c.board (origin + q) = true
  let a : SeedLabel := (c.pos - origin, c.dir, paint)
  refine ⟨origin, a, ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨inBox c.pos head, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩⟩
  · change State.mk _ (c.pos - origin) c.dir = State.mk _ (c.pos - origin) c.dir
    congr 1
    funext q
    apply Bool.eq_iff_iff.mpr
    change c.board (origin + q) = true ↔ decide (q ∈ paint) = true
    rw [decide_eq_true_eq, Finset.mem_filter]
    refine ⟨fun black => ⟨?_, black⟩, And.right⟩
    have hp := inBox (origin + q) (Set.mem_insert_of_mem _ black)
    rwa [add_sub_cancel_left] at hp

private def stripLevel (sum : Bool) (p : Point) : ℤ :=
  if sum then diagonal p else p.1 - p.2

private def stripChoices (c : State) (w : ℕ) : Finset (Bool × ℤ) :=
  (Finset.univ : Finset Bool).biUnion fun sum =>
    (Finset.Icc (stripLevel sum c.pos - w) (stripLevel sum c.pos + w)).image
      fun s => (sum, s)

private theorem mem_stripChoices (c : State) (w : ℕ) (sum : Bool) (s : ℤ) :
    (sum, s) ∈ stripChoices c w ↔ (stripLevel sum c.pos - s).natAbs ≤ w := by
  simp only [stripChoices, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Prod.mk.injEq, Finset.mem_Icc, natAbs_le_iff_bounds]
  constructor
  · rintro ⟨b, z, hz, rfl, rfl⟩
    omega
  · intro h
    exact ⟨sum, s, ⟨by omega, by omega⟩, rfl, rfl⟩

private theorem fitsDiagonalStrip_iff_stripChoice (c : State) (w : ℕ) :
    FitsDiagonalStrip c w ↔ ∃ a ∈ stripChoices c w,
      ∀ t, (stripLevel a.1 (run c t).pos - a.2).natAbs ≤ w := by
  constructor
  · rintro (⟨s, h⟩ | ⟨s, h⟩)
    · exact ⟨(true, s), (mem_stripChoices _ _ _ _).mpr (h 0), h⟩
    · exact ⟨(false, s), (mem_stripChoices _ _ _ _).mpr (h 0), h⟩
  · rintro ⟨⟨b, s⟩, _, h⟩
    cases b
    · exact Or.inr ⟨s, h⟩
    · exact Or.inl ⟨s, h⟩

/-- Check for a strip containing every head position through time `n`, inclusive. -/
def checkStripPrefix (c : State) (w n : ℕ) : Bool :=
  decide (∃ a : ↥(stripChoices c w), ∀ t : Fin (n+1),
    (stripLevel a.val.1 (run c t.val).pos - a.val.2).natAbs ≤ w)

theorem checkStripPrefix_eq_true_iff (c : State) (w n : ℕ) :
    checkStripPrefix c w n = true ↔
      (∃ s : ℤ, ∀ t ≤ n, (diagonal (run c t).pos - s).natAbs ≤ w) ∨
        (∃ s : ℤ, ∀ t ≤ n, ((run c t).pos.1 - (run c t).pos.2 - s).natAbs ≤ w) := by
  constructor
  · intro ok
    obtain ⟨⟨⟨b, s⟩, _⟩, inside⟩ := of_decide_eq_true ok
    cases b
    · exact Or.inr ⟨s, fun t ht => inside ⟨t, Nat.lt_succ_of_le ht⟩⟩
    · exact Or.inl ⟨s, fun t ht => inside ⟨t, Nat.lt_succ_of_le ht⟩⟩
  · rintro (⟨s, inside⟩ | ⟨s, inside⟩)
    · exact decide_eq_true ⟨⟨(true, s), (mem_stripChoices _ _ _ _).mpr (inside 0 (Nat.zero_le n))⟩,
        fun t => inside t.val (Nat.le_of_lt_succ t.isLt)⟩
    · exact decide_eq_true ⟨⟨(false, s), (mem_stripChoices _ _ _ _).mpr (inside 0 (Nat.zero_le n))⟩,
        fun t => inside t.val (Nat.le_of_lt_succ t.isLt)⟩

theorem checkStripPrefix_iff (c : State) (w : ℕ) :
    (∀ n, checkStripPrefix c w n = true) ↔ FitsDiagonalStrip c w := by
  rw [fitsDiagonalStrip_iff_stripChoice]
  constructor
  · intro checks
    by_contra noChoice
    have bad (a : Bool × ℤ) : ∃ t, a ∉ stripChoices c w ∨
        ¬ (stripLevel a.1 (run c t).pos - a.2).natAbs ≤ w := by
      by_cases ha : a ∈ stripChoices c w
      · by_contra! good
        exact noChoice ⟨a, ha, fun t => (good t).2⟩
      · exact ⟨0, Or.inl ha⟩
    choose failAt fails using bad
    let n := (stripChoices c w).sup failAt
    obtain ⟨⟨a, ha⟩, good⟩ := of_decide_eq_true (checks n)
    have hf : failAt a < n+1 := Nat.lt_succ_of_le (Finset.le_sup (f := failAt) ha)
    exact (fails a).elim (fun no => no ha) (fun no => no (good ⟨_, hf⟩))
  · rintro ⟨a, ha, h⟩ n
    exact decide_eq_true ⟨⟨a, ha⟩, fun t => h t.val⟩

/-- Check every seed of diameter at most `D` through time `n`, with a common width `w`. -/
def checkDiameterStripPrefix (D w n : ℕ) : Bool :=
  decide (∀ a ∈ seedLabels D, checkStripPrefix (seedOfLabel a) w n = true)

/-- Any proposed width for a fixed diameter, if false, fails at a finite horizon. -/
theorem checkDiameterStripPrefix_iff (D w : ℕ) :
    (∀ n, checkDiameterStripPrefix D w n = true) ↔
      (∀ c, FiniteInk c → SeedDiameterLE c D → FitsDiagonalStrip c w) := by
  constructor
  · intro checks c hfin diam
    obtain ⟨origin, a, ha, h⟩ := rebase_into_seedLabels c hfin D diam
    apply (fitsDiagonalStrip_rebase_iff c origin w).mp
    rw [h]
    exact (checkStripPrefix_iff _ _).mp (fun n => of_decide_eq_true (checks n) a ha)
  · intro bound n
    exact decide_eq_true fun a ha => (checkStripPrefix_iff _ _).mpr
      (bound _ (seedOfLabel_finite a) (seedOfLabel_diameter ha)) n

open Classical in
/-- The least half-width if a strip exists, with zero used for an orbit that never fits. -/
private noncomputable def widthIfExists (c : State) : ℕ :=
  if h : ∃ w, FitsDiagonalStrip c w then Nat.find h else 0

private theorem fits_widthIfExists (c : State) (h : ∃ w, FitsDiagonalStrip c w) :
    FitsDiagonalStrip c (widthIfExists c) := by
  classical
  unfold widthIfExists
  rw [dif_pos h]
  exact Nat.find_spec h

private theorem widthIfExists_le {c : State} {w : ℕ} (h : FitsDiagonalStrip c w) :
    widthIfExists c ≤ w := by
  classical
  have existsWidth := Exists.intro w h
  unfold widthIfExists
  rw [dif_pos existsWidth]
  exact Nat.find_min' existsWidth h

/-- The worst least half-width among confining seeds of diameter at most `D`.
This definition uses classical choice on infinite-orbit propositions. -/
noncomputable def diameterWidthBound (D : ℕ) : ℕ :=
  (seedLabels D).sup fun a => widthIfExists (seedOfLabel a)

theorem diameterWidthBound_mono : Monotone diameterWidthBound := by
  intro D E h
  exact Finset.sup_mono (seedLabels_mono h)

/-- A single width works for every already-confined seed of diameter at most `D`. -/
theorem fits_at_diameterWidthBound_of_confined (c : State) (hfin : FiniteInk c) (D : ℕ)
    (diam : SeedDiameterLE c D) (confined : ∃ w, FitsDiagonalStrip c w) :
    FitsDiagonalStrip c (diameterWidthBound D) := by
  obtain ⟨origin, a, ha, rebase_eq⟩ := rebase_into_seedLabels c hfin D diam
  have fits (w : ℕ) : FitsDiagonalStrip (seedOfLabel a) w ↔ FitsDiagonalStrip c w := by
    rw [← rebase_eq, fitsDiagonalStrip_rebase_iff]
  obtain ⟨w, hw⟩ := confined
  have minFits := fits_widthIfExists (seedOfLabel a) ⟨w, (fits w).mpr hw⟩
  apply (fits _).mp
  exact fitsDiagonalStrip_mono (Finset.le_sup (f := fun b => widthIfExists (seedOfLabel b)) ha)
    minFits

theorem diameterWidthBound_le_iff_labels (D W : ℕ) :
    diameterWidthBound D ≤ W ↔ ∀ a ∈ seedLabels D,
      (∃ w, FitsDiagonalStrip (seedOfLabel a) w) → FitsDiagonalStrip (seedOfLabel a) W := by
  constructor
  · intro bound a ha confined
    exact fitsDiagonalStrip_mono bound
      (fits_at_diameterWidthBound_of_confined _ (seedOfLabel_finite a) D (seedOfLabel_diameter ha) confined)
  · intro bound
    classical
    apply Finset.sup_le
    intro a ha
    by_cases confined : ∃ w, FitsDiagonalStrip (seedOfLabel a) w
    · exact widthIfExists_le (bound a ha confined)
    · rw [widthIfExists, dif_neg confined]
      exact Nat.zero_le W

/-- A bound on all confining seeds of diameter at most `D` must be at least `diameterWidthBound D`. -/
theorem diameterWidthBound_is_least (D W : ℕ)
    (bound : ∀ c, FiniteInk c → SeedDiameterLE c D →
      (∃ w, FitsDiagonalStrip c w) → FitsDiagonalStrip c W) :
    diameterWidthBound D ≤ W :=
  (diameterWidthBound_le_iff_labels D W).mpr fun a ha =>
    bound (seedOfLabel a) (seedOfLabel_finite a) (seedOfLabel_diameter ha)

/-- Bounding width by diameter adds no existence assumption beyond confinement of each seed. -/
theorem exists_monotone_diameter_bound_iff_all_finite_seeds_confined :
    (∃ F : ℕ → ℕ, Monotone F ∧ ∀ c, FiniteInk c → ∀ D, SeedDiameterLE c D →
      FitsDiagonalStrip c (F D)) ↔
      (∀ c, FiniteInk c → ∃ w, FitsDiagonalStrip c w) := by
  constructor
  · rintro ⟨F, _, bound⟩ c hfin
    refine ⟨F (seedDiameter c hfin), bound c hfin _ ?_⟩
    exact (seedDiameterLE_iff c hfin _).mpr le_rfl
  · intro confined
    exact ⟨diameterWidthBound, diameterWidthBound_mono,
      fun c hfin D diam => fits_at_diameterWidthBound_of_confined c hfin D diam (confined c hfin)⟩

theorem exists_seedDiameter_bound_iff_all_finite_seeds_confined :
    (∃ F : ℕ → ℕ, ∀ c (hfin : FiniteInk c), FitsDiagonalStrip c (F (seedDiameter c hfin))) ↔
      (∀ c, FiniteInk c → ∃ w, FitsDiagonalStrip c w) := by
  constructor
  · rintro ⟨F, bound⟩ c hfin
    exact ⟨F (seedDiameter c hfin), bound c hfin⟩
  · intro confined
    obtain ⟨F, _, bound⟩ := exists_monotone_diameter_bound_iff_all_finite_seeds_confined.mpr confined
    exact ⟨F, fun c hfin => bound c hfin _ ((seedDiameterLE_iff c hfin _).mpr le_rfl)⟩

theorem exists_diagonal_strip_iff_diagonal_translation (c : State) (hfin : FiniteInk c) :
    (∃ w, FitsDiagonalStrip c w) ↔
      ∃ T P : ℕ, ∃ D : Point, TranslatesFrom (run c T) P D ∧ (D.1 + D.2 = 0 ∨ D.1 - D.2 = 0) := by
  rw [← eitherDiagonalStripSaving_iff_diagonal_translation c hfin,
    eitherDiagonalStripSaving_iff_bounded_diagonal c hfin]
  constructor
  · rintro ⟨w, ⟨s, h⟩ | ⟨s, h⟩⟩
    · refine Or.inl ⟨w + s.natAbs, fun t => ?_⟩
      simpa only [diagonal, sub_add_cancel] using
        (Int.natAbs_add_le (diagonal (run c t).pos - s) s).trans (Nat.add_le_add_right (h t) _)
    · refine Or.inr ⟨w + s.natAbs, fun t => ?_⟩
      simpa only [sub_add_cancel] using
        (Int.natAbs_add_le ((run c t).pos.1 - (run c t).pos.2 - s) s).trans
          (Nat.add_le_add_right (h t) _)
  · rintro (⟨w, h⟩ | ⟨w, h⟩)
    · exact ⟨w, Or.inl ⟨0, fun t => by simpa only [diagonal, sub_zero] using h t⟩⟩
    · exact ⟨w, Or.inr ⟨0, fun t => by simpa only [sub_zero] using h t⟩⟩

theorem exists_seedDiameter_bound_iff_all_finite_seeds_diagonally_translate :
    (∃ F : ℕ → ℕ, ∀ c (hfin : FiniteInk c), FitsDiagonalStrip c (F (seedDiameter c hfin))) ↔
      ∀ c, FiniteInk c →
        ∃ T P : ℕ, ∃ D : Point, TranslatesFrom (run c T) P D ∧ (D.1 + D.2 = 0 ∨ D.1 - D.2 = 0) := by
  rw [exists_seedDiameter_bound_iff_all_finite_seeds_confined]
  exact ⟨fun confined c hfin => (exists_diagonal_strip_iff_diagonal_translation c hfin).mp (confined c hfin),
    fun translates c hfin => (exists_diagonal_strip_iff_diagonal_translation c hfin).mpr (translates c hfin)⟩

private theorem delayedBlackCell_coordinates (j : ℕ) :
    delayedBlackCell j = (2*(j : ℤ)+2, 2*(j : ℤ)) := by
  change (j • (2 : ℤ) + 2, j • (2 : ℤ) + 0) = _
  simp only [nsmul_eq_mul, add_zero, mul_comm (j : ℤ)]

theorem delayedTurnSeed_finite (j : ℕ) : FiniteInk (delayedTurnSeed j) := by
  obtain ⟨cells, _, membership⟩ := delayedTurnSeed_support j
  exact cells.finite_toSet.subset (fun p hp => (membership p).mp hp)

private theorem delayedTurnSeed_sites_bounds (j : ℕ) (hj : 2 ≤ j) {p : Point}
    (hp : p ∈ seedSites (delayedTurnSeed j)) :
    -3 ≤ p.1 ∧ p.1 ≤ 2*(j : ℤ)+2 ∧ -4 ≤ p.2 ∧ p.2 ≤ 2*(j : ℤ) := by
  rcases Set.mem_insert_iff.mp hp with start | black
  · change p = (0, 0) at start
    subst p
    change (-3 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 2*(j : ℤ)+2 ∧ (-4 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 2*(j : ℤ)
    omega
  · change (if p = delayedBlackCell j then true else crossingHighwaySeed.board p) = true at black
    by_cases eq : p = delayedBlackCell j
    · rw [eq, delayedBlackCell_coordinates]
      change (-3 : ℤ) ≤ 2*(j : ℤ)+2 ∧ 2*(j : ℤ)+2 ≤ 2*(j : ℤ)+2 ∧
        (-4 : ℤ) ≤ 2*(j : ℤ) ∧ 2*(j : ℤ) ≤ 2*(j : ℤ)
      omega
    · rw [if_neg eq] at black
      obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := crossingHighwaySeed_ink_bounds black
      exact ⟨hx₀, by omega, hy₀, by omega⟩

theorem delayedTurnSeed_diameter (j : ℕ) (hj : 2 ≤ j) :
    seedDiameter (delayedTurnSeed j) (delayedTurnSeed_finite j) = 2*j+5 := by
  apply le_antisymm
  · apply (seedDiameterLE_iff _ _ _).mp
    intro p hp q hq
    obtain ⟨px₀, px₁, py₀, py₁⟩ := delayedTurnSeed_sites_bounds j hj hp
    obtain ⟨qx₀, qx₁, qy₀, qy₁⟩ := delayedTurnSeed_sites_bounds j hj hq
    exact max_le ((natAbs_le_iff_bounds _ _).mpr ⟨by omega, by omega⟩)
      ((natAbs_le_iff_bounds _ _).mpr ⟨by omega, by omega⟩)
  · let p := delayedBlackCell j
    let q : Point := (-3, -3)
    have blackP : (delayedTurnSeed j).board p = true := by simp [p, delayedTurnSeed, plantBlack]
    have baseBlack : crossingHighwaySeed.board q = true := by decide
    have blackQ : (delayedTurnSeed j).board q = true := by
      simp [delayedTurnSeed, plantBlack, baseBlack]
    have diam := (seedDiameterLE_iff (delayedTurnSeed j) (delayedTurnSeed_finite j) _).mpr le_rfl
    have distance := diam p (Set.mem_insert_of_mem _ blackP) q (Set.mem_insert_of_mem _ blackQ)
    have xBound := (le_max_left _ _).trans distance
    have xDistance := ((natAbs_le_iff_bounds _ _).mp xBound).2
    change (delayedBlackCell j).1 - (-3 : ℤ) ≤
      (seedDiameter (delayedTurnSeed j) (delayedTurnSeed_finite j) : ℤ) at xDistance
    rw [delayedBlackCell_coordinates] at xDistance
    change 2*(j : ℤ)+2-(-3 : ℤ) ≤
      (seedDiameter (delayedTurnSeed j) (delayedTurnSeed_finite j) : ℤ) at xDistance
    omega

theorem diameterWidthBound_delayedTurn_lower (k : ℕ) :
    2*(k+2)+9 ≤ diameterWidthBound (2*(k+2)+5) := by
  let j := k+2
  have finite := delayedTurnSeed_finite j
  have diam : SeedDiameterLE (delayedTurnSeed j) (2*j+5) :=
    (seedDiameterLE_iff _ finite _).mpr (delayedTurnSeed_diameter j (by dsimp [j]; omega)).le
  have fits := fits_at_diameterWidthBound_of_confined _ finite _ diam
    (delayedTurnSeed_fits_diagonal_strip k)
  exact (delayedTurn_strip_width_iff k _).mp fits

/-- Every bound for confining seeds of diameter at most `D` grows at least as `D+3`. -/
theorem diameterWidthBound_lower (D : ℕ) (hD : 9 ≤ D) : D+3 ≤ diameterWidthBound D := by
  let k := (D-9)/2
  have hle : 2*(k+2)+5 ≤ D := by dsimp [k]; omega
  have near : D+3 ≤ 2*(k+2)+9 := by dsimp [k]; omega
  exact near.trans ((diameterWidthBound_delayedTurn_lower k).trans (diameterWidthBound_mono hle))

theorem diameter_bound_function_lower {F : ℕ → ℕ} (hF : Monotone F)
    (bound : ∀ c (hfin : FiniteInk c), (∃ w, FitsDiagonalStrip c w) →
      FitsDiagonalStrip c (F (seedDiameter c hfin))) (D : ℕ) (hD : 9 ≤ D) : D+3 ≤ F D := by
  apply (diameterWidthBound_lower D hD).trans
  apply diameterWidthBound_is_least
  intro c hfin diam confined
  have le := (seedDiameterLE_iff c hfin D).mp diam
  exact fitsDiagonalStrip_mono (hF le) (bound c hfin confined)

end Langton
