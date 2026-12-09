import Langton.WaveAssembly
import Langton.MarkersWave

/-!
A rigid stencil of three black cells can be translated farther from the
origin to gain an arbitrarily long episode of the 2752-word. The ant
always starts at the origin facing north, and after the episode reaches
the standard highway. All time indices refer to reads before the flip.
-/

namespace Langton

open Wave

def threeSites (j : ℕ) : Finset Point :=
  {(-399 - 20*(j : ℤ), -372 - 20*(j : ℤ)),
   (-600 - 20*(j : ℤ), -579 - 20*(j : ℤ)),
   (-200 - 20*(j : ℤ), -217 - 20*(j : ℤ))}

theorem threeSites_card (j : ℕ) : (threeSites j).card = 3 := by
  simp [threeSites]

def threeSeed (j : ℕ) : State :=
  ⟨fun p => decide (p ∈ threeSites j), (0,0), .north⟩

theorem threeSeed_finite (j : ℕ) : FiniteInk (threeSeed j) := by
  simp [FiniteInk, threeSeed]

theorem threeSites_location {j p} (h : p ∈ threeSites j) :
    p.1 + p.2 < -240 ∧ box j p := by
  simp only [threeSites, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp [box] <;> omega

namespace Wave

private theorem seed_base : paint seedMap = (threeSeed 0).board := by
  funext p
  simp [paint, seedMap, Std.HashMap.getElem?_insert, threeSeed, threeSites]
  split_ifs <;> simp_all
  exact ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption)⟩

private theorem seed_shift (j : ℕ) :
    shift delta (threeSeed j).board = (threeSeed (j+1)).board := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [shift, threeSeed, threeSites, delta, Prod.ext_iff]
  omega

private theorem seed_splice (j : ℕ) (c : ℤ) (hc : -240 ≤ c) :
    splice c (paint ∅) (threeSeed j).board = (threeSeed j).board := by
  funext p
  unfold splice
  split
  · rfl
  · next hp =>
    have hm : p ∉ threeSites j := fun h => hp (lt_of_lt_of_le (threeSites_location h).1 hc)
    simp [threeSeed, paint, hm]

def west (p : Point) : Prop := p.1+p.2 < -200

/-- Insert one more blank strip in front of a translated terminal chamber. -/
private theorem layer {j x y out terminal} {L : Point → Prop}
    (loc : ∀ p, L p → (west p ∧ box j p) ∧ p.1 + p.2 < -240)
    (left : Script L out (threeSeed j).board (gate.shift delta) x y
      (rest.map (Head.shift delta)) [terminal])
    (future : Promise (fun p => terminalRegion p) out terminal) :
    ∃ u, Script (fun p => west p ∧ box j p) u (threeSeed j).board gate
      (4160+x) (2752+y) rest [terminal] ∧ Promise west u terminal := by
  obtain ⟨r, hr⟩ := slab_script
  have right : ∀ p, strip p → (west p ∧ box j p) ∧ ¬p.1+p.2 < -240 := by
    intro p hp
    simp [west, strip, box] at *
    omega
  have assembly := compose right loc hr left rfl
  rw [seed_splice j (-240) (by decide)] at assembly
  refine ⟨_, assembly, future.glue ?_ r⟩
  intro p hp
  simp [terminalRegion, west] at *
  omega

def endPos (j : ℕ) : Point := (-186-20*(j : ℤ), -208-20*(j : ℤ))

private theorem familyLeft (j : ℕ) :
    ∃ u terminal, Script (fun p => west p ∧ box j p) u (threeSeed j).board gate
      (122159 + 4160*j) (12896 + 2752*j) rest [terminal] ∧ Promise west u terminal ∧
      terminal.pos = endPos j := by
  induction j with
  | zero =>
    obtain ⟨out, l, f⟩ := end_script
    rw [seed_base] at l
    obtain ⟨u, a, b⟩ := layer (j := 0) (L := fun p => far p) (by
      intro p hp
      simp [far, west] at *
      exact ⟨⟨by omega, hp.2⟩, hp.1⟩) l f
    exact ⟨u, stopHead, a, b, by decide⟩
  | succ j ih =>
    obtain ⟨out, h, l, f, hp⟩ := ih
    have hloc : ∀ p, west p ∧ box j p →
        (west (p+delta) ∧ box (j+1) (p+delta)) ∧ (p+delta).1 + (p+delta).2 < -240 := by
      intro p hp
      simp [west, delta, box] at *
      omega
    have hfar : ∀ p, west p → terminalRegion (p+delta) := by
      intro p hp
      simp [west, terminalRegion, delta] at *
      omega
    have moved := l.translate (D' := fun p => (west p ∧ box (j+1) p) ∧ p.1+p.2 < -240)
      delta hloc
    rw [seed_shift, List.map_singleton] at moved
    obtain ⟨u, a, b⟩ := layer (fun _ h => h) moved (f.translate delta hfar)
    rw [show 122159 + 4160*(j+1) = 4160+(122159+4160*j) by omega,
        show 12896 + 2752*(j+1) = 2752+(12896+2752*j) by omega]
    refine ⟨u, _, a, b, ?_⟩
    simp [Head.shift, hp, endPos, delta, Prod.ext_iff]
    omega

theorem closed (j : ℕ) :
    ∃ u terminal, Script (box j) u (threeSeed j).board zeroHead
      (167037 + 4160*j) (22603 + 2752*j) [] [terminal] ∧
      Promise (fun _ => True) u terminal ∧ terminal.pos = endPos j := by
  obtain ⟨r, hr⟩ := start_script
  obtain ⟨l, terminal, hl, f, hp⟩ := familyLeft j
  have right : ∀ p, east p → box j p ∧ ¬p.1+p.2 < -200 := by
    intro p hp
    simp [east, box] at *
    omega
  have assembly := compose right (fun _ h => ⟨h.2, h.1⟩) hr hl rfl
  rw [seed_splice j (-200) (by decide),
    show 44878+(122159+4160*j) = 167037+4160*j by omega,
    show 9707+(12896+2752*j) = 22603+2752*j by omega] at assembly
  exact ⟨_, _, assembly, f.glue (fun _ hp => ⟨trivial, hp⟩) r, hp⟩

end Wave

/-- The whole 2752-bit episode and a later *permanent* standard highway. -/
theorem threeBlack_wave (j : ℕ) :
    (∀ i < 22603 + 2752*j, read (threeSeed j) (167037 + 4160*j + i) = waveBit i) ∧
      Highway (run (threeSeed j) (229376 + 6912*j)) := by
  obtain ⟨u, h, script, f, _⟩ := closed j
  constructor
  · intro i hi
    have hw := (script.realize rfl rfl).2 i hi
    change read (threeSeed j) _ = waveBit (0+i) at hw
    rwa [zero_add] at hw
  · rw [show 229376+6912*j = (167037+4160*j + (22603+2752*j)) + 39736 by omega, run_add]
    have hs := script.exit_state rfl rfl
    change run (threeSeed j) _ = _ at hs
    rw [hs]
    exact (f (v := 0) ⟨by simp [Head.state], rfl, by simp [Head.state]⟩).2

/-- The interval is maximal in both directions in this phase of the
wave. The reads just outside it disagree with the cyclic continuation. -/
theorem threeBlack_maximal (j : ℕ) :
    read (threeSeed j) (167037+4160*j-1) ≠ waveBit 2751 ∧
    (∀ i < 22603+2752*j, read (threeSeed j) (167037+4160*j+i) = waveBit i) ∧
    read (threeSeed j) (189640+6912*j) ≠ waveBit (22603+2752*j) := by
  obtain ⟨u, h, script, f, _⟩ := closed j
  have before := (script.before rfl rfl rfl (by omega)).2 (by omega)
  change read (threeSeed j) _ = true at before
  refine ⟨?_, (threeBlack_wave j).1, ?_⟩
  · rw [before]
    decide +kernel
  · have hs := script.exit_state rfl rfl
    change run (threeSeed j) _ = _ at hs
    rw [show 167037+4160*j+(22603+2752*j) = 189640+6912*j by omega] at hs
    have hb : read (h.state u) 0 = true :=
      (f (v := 0) ⟨by simp [Head.state], rfl, by simp [Head.state]⟩).1
    have after : read (threeSeed j) (189640+6912*j) = true := by
      unfold read
      rw [hs]
      exact hb
    rw [after, waveBit, show (22603+2752*j)%2752 = 587 by omega]
    decide +kernel

theorem threeBlack_hasWave (j : ℕ) :
    HasWave (threeSeed j) (167037+4160*j) (j+8) := by
  intro i hi
  exact (threeBlack_wave j).1 i (by omega)

/-- All the moves through the episode occur in the same finite square. -/
theorem threeBlack_stays (j : ℕ) :
    ∀ i < 189640 + 6912*j, box j (run (threeSeed j) i).pos := by
  obtain ⟨_, _, script, _⟩ := closed j
  intro i hi
  exact script.stay rfl rfl i (by omega)

/-- A first exit exists because the standard highway escapes to the east. -/
private theorem exit_exists (j : ℕ) : ∃ t, ¬box j (run (threeSeed j) t).pos := by
  let s := run (threeSeed j) (229376+6912*j)
  have tr : TranslatesFrom s 104 drift := (threeBlack_wave j).2.1
  have xpos (k : ℕ) : (run s (104*k)).pos.1 = s.pos.1 + 2*(k : ℤ) := by
    induction k with
    | zero => simp [run]
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, (tr.2.2 _).1]
      simp [drift, ih]
      omega
  let k := s.pos.1.natAbs + 40
  refine ⟨229376+6912*j + 104*k, ?_⟩
  rw [run_add]
  change ¬box j (run s (104*k)).pos
  intro h
  have hx := h.2.1
  rw [xpos] at hx
  dsimp [k] at hx
  omega

/-- First exit from a (677 + 20j)-by-(677 + 20j) square, measured in steps.
The slope of this lower bound is 1728/5. -/
theorem threeBlack_exit_bound (j : ℕ) :
    ∃ t, (∀ i < t, box j (run (threeSeed j) i).pos) ∧
      ¬box j (run (threeSeed j) t).pos ∧
      189640 + 6912*j ≤ t ∧ 1728*(677+20*j) ≤ 5*t + 221656 := by
  let t := Nat.find (exit_exists j)
  have ht : ¬box j (run (threeSeed j) t).pos := Nat.find_spec (exit_exists j)
  have lower : 189640+6912*j ≤ t := by
    by_contra! h
    exact ht (threeBlack_stays j t h)
  exact ⟨t, fun i hi => not_not.mp (Nat.find_min (exit_exists j) hi), ht, lower, by omega⟩

/-- One and the same three-cell seed contains all 36 minimal markers at
least as many times as requested, before settling onto the standard highway. -/
theorem threeBlack_all_markers (n : ℕ) :
    ∃ (s : State) (S : Finset Point) (t : ℕ),
      s.pos = (0,0) ∧ s.dir = .north ∧ S.card = 3 ∧
      (∀ p, s.board p = decide (p ∈ S)) ∧ Highway (run s t) ∧
      ∀ m ∈ Markers.dictionary,
        n ≤ ((Finset.range t).filter (fun i => Markers.window (read s) i m.length = m)).card := by
  refine ⟨threeSeed n, threeSites n, 229376+6912*n, rfl, rfl, threeSites_card n, fun _ => rfl,
    (threeBlack_wave n).2, ?_⟩
  intro m hm
  have hw := Markers.marker_multiplicity (threeBlack_hasWave n) m hm
  refine le_trans (le_trans (show n ≤ n+8 by omega) hw) (Finset.card_le_card ?_)
  exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))

end Langton
