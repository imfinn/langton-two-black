import Langton.DiscoveryDeficit

/-!
# Physical discoveries in a translating tail

Count sites first encountered in each complete period after restarting
at the onset of translation. Translation injects each new set into the
preceding one. The eventual count has a strict drift-dependent bound.
-/

namespace Langton.Discovery
open Deficit

private theorem sites_mono (c : State) : Monotone (sites c) := by
  intro m n h
  unfold sites
  apply Finset.image_mono
  exact Finset.range_mono h

/-- Manhattan displacement controls the same signed discovery deficit.
The head at n is included in the diameter estimate despite not being read yet. -/
theorem discovery_displacement (c : State) (h : FiniteInk c) (n : ℕ) :
    |(relPos c n).1| + |(relPos c n).2| ≤
      2 * ((n : ℤ) - 2 * (sites c n).card) + 169 * h.toFinset.card + 231 := by
  have hp : head c n ∈ sites c (n+1) :=
    Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
  have hq : c.pos ∈ sites c (n+1) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hs := Finset.card_le_card (sites_mono c (by omega : n ≤ n+1))
  have hd (f : Normal) : level f (relPos c n) ≤
      2 * ((n : ℤ) - 2 * (sites c n).card) + 169 * h.toFinset.card + 231 := by
    have ht := diagonal_span prices_checked c h (n+1) f hp hq
    change level f (head c n - c.pos) ≤ _
    rw [level_sub]
    unfold width gap at ht
    omega
  have he := hd (false,false)
  have hw := hd (true,true)
  have hn := hd (false,true)
  have hso := hd (true,false)
  simp only [level, Bool.false_eq_true, ↓reduceIte] at he hw hn hso
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

def newSites (c : State) (P m : ℕ) : Finset Point :=
  sites c ((m+1)*P) \ sites c (m*P)

theorem translator_newSites_antitone {c : State} {P : ℕ} {D : Point}
    (ht : TranslatesFrom c P D) : Antitone (fun m => (newSites c P m).card) := by
  apply antitone_nat_of_succ_le
  intro m
  refine Finset.card_le_card_of_injOn (fun z : Point => z-D) ?_
    (fun x _ y _ he => sub_left_injective he)
  intro z hz
  obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hp
  have hlow : (m+1)*P ≤ i := by
    apply le_of_not_gt
    intro hh
    exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hh, he⟩)
  have hi' := Finset.mem_range.mp hi
  rw [Nat.succ_mul] at hi' hlow
  have hx : head c (i-P) = z-D := by
    apply eq_sub_iff_add_eq.mpr
    have h : head c (P+(i-P)) = head c (i-P) + D := (ht.2.2 _).1
    rw [Nat.add_sub_cancel' (by omega : P ≤ i)] at h
    exact h.symm.trans he
  apply Finset.mem_sdiff.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨i-P, Finset.mem_range.mpr (by omega), hx⟩
  · intro hmem
    obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hmem
    have hlt := Finset.mem_range.mp hj
    apply hn
    refine Finset.mem_image.mpr ⟨P+j, Finset.mem_range.mpr (by rw [Nat.succ_mul]; omega), ?_⟩
    exact ((ht.2.2 j).1).trans (eq_sub_iff_add_eq.mp hjz)

private theorem across_periods {c : State} {P : ℕ} {D : Point}
    (ht : TranslatesFrom c P D) (m : ℕ) :
    (relPos c (m*P)).1 = m * D.1 ∧ (relPos c (m*P)).2 = m * D.2 := by
  induction m with
  | zero => simp [relPos, run]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    unfold relPos at *
    rw [(ht.2.2 _).1]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Nat.cast_succ, add_mul,
      one_mul] at ih ⊢
    omega

private theorem period_lower {c : State} {P r : ℕ}
    (hr : ∀ m, r ≤ (newSites c P m).card) (m : ℕ) :
    m*r ≤ (sites c (m*P)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh : (newSites c P m).card + (sites c (m*P)).card = (sites c ((m+1)*P)).card :=
      Finset.card_sdiff_add_card_eq_card (sites_mono c (by rw [Nat.succ_mul]; omega))
    rw [Nat.succ_mul]
    have := hr m
    omega

theorem translator_discovery_bound {c : State} {P : ℕ} {D : Point}
    (h : FiniteInk c) (ht : TranslatesFrom c P D) :
    ∃ r M : ℕ, (∀ m ≥ M, (newSites c P m).card = r) ∧
      |D.1| + |D.2| ≤ 2 * ((P : ℤ) - 2 * r) ∧ 2*r < P := by
  classical
  have hex : ∃ r, ∃ m, (newSites c P m).card = r := ⟨_, 0, rfl⟩
  let r := Nat.find hex
  obtain ⟨M, hM⟩ := Nat.find_spec hex
  have hr (m : ℕ) : r ≤ (newSites c P m).card := Nat.find_min' hex ⟨m, rfl⟩
  have hconst (m : ℕ) (hm : m ≥ M) : (newSites c P m).card = r :=
    le_antisymm ((translator_newSites_antitone ht hm).trans hM.le) (hr m)
  have hbound : |D.1| + |D.2| ≤ 2 * ((P : ℤ) - 2 * r) := by
    let m := 169 * h.toFinset.card + 232
    have hdisp := discovery_displacement c h (m*P)
    obtain ⟨hx, hy⟩ := across_periods ht m
    rw [hx, hy, abs_mul, abs_mul, Nat.abs_cast, Nat.cast_mul] at hdisp
    have hlo : (m : ℤ)*r ≤ (sites c (m*P)).card := by exact_mod_cast period_lower hr m
    have hk : (m : ℤ) = 169 * h.toFinset.card + 232 := by unfold m; push_cast; rfl
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left
      (by omega : 2 * ((P : ℤ) - 2*r) + 1 ≤ |D.1|+|D.2|) (Int.natCast_nonneg m)
    linarith
  refine ⟨r, M, hconst, hbound, ?_⟩
  have hn : 0 < |D.1| + |D.2| := by
    by_contra! he
    apply ht.2.1
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
      rw [abs_eq_max_neg, abs_eq_max_neg] at he <;> omega
  omega


private theorem finite_restart (c : State) (h : FiniteInk c) (t : ℕ) : FiniteInk (run c t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    apply (ih.insert (run c t).pos).subset
    intro z hz
    by_cases he : z = (run c t).pos
    · subst z; exact Set.mem_insert _ _
    · right
      change (run c t).board z = true
      change (run c (t+1)).board z = true at hz
      simpa only [run, step, if_neg he] using hz

private theorem sites_restart (c : State) (t n : ℕ) :
    sites c (t+n) = sites c t ∪ sites (run c t) n := by
  ext z
  simp only [sites, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩
    by_cases hh : i < t
    · exact .inl ⟨i, hh, he⟩
    · refine .inr ⟨i-t, by omega, ?_⟩
      unfold head at *
      rw [← run_add, Nat.add_sub_cancel' (by omega : t ≤ i), he]
  · rintro (⟨i, hi, he⟩|⟨i, hi, he⟩)
    · exact ⟨i, by omega, he⟩
    · refine ⟨t+i, by omega, ?_⟩
      unfold head at *
      rw [run_add, he]

/-- New sites in period m, excluding all previous reads even before the tail. -/
def newSitesAfter (c : State) (t P m : ℕ) : Finset Point :=
  sites c (t+(m+1)*P) \ sites c (t+m*P)

private theorem prefix_stops_mattering (c : State) (t P : ℕ) :
    ∃ M, ∀ m ≥ M, newSitesAfter c t P m = newSites (run c t) P m := by
  classical
  let rest (m : ℕ) := sites c t \ sites (run c t) (m*P)
  have hex : ∃ k, ∃ m, (rest m).card = k := ⟨_, 0, rfl⟩
  obtain ⟨M, hM⟩ := Nat.find_spec hex
  refine ⟨M, ?_⟩
  intro m hm
  have hsub : rest (m+1) ⊆ rest M := by
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨hz₁, fun he => hz₂
      (sites_mono _ (Nat.mul_le_mul_right P (by omega : M ≤ m+1)) he)⟩
  have heq : rest (m+1) = rest M :=
    Finset.eq_of_subset_of_card_le hsub (hM.le.trans (Nat.find_min' hex ⟨m+1, rfl⟩))
  ext z
  simp only [newSitesAfter, newSites, sites_restart, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · tauto
  · rintro ⟨h₁,h₂⟩
    refine ⟨.inr h₁, ?_⟩
    rintro (h₃|h₃)
    · have hz : z ∈ rest M := Finset.mem_sdiff.mpr
        ⟨h₃, fun he => h₂ (sites_mono _ (Nat.mul_le_mul_right P hm) he)⟩
      rw [← heq] at hz
      exact (Finset.mem_sdiff.mp hz).2 h₁
    · exact h₂ h₃

/-- The actual mature per-period discovery bound from any translating
onset, retaining the entire finite seed history in the freshness test. -/
theorem tail_discovery_bound {c : State} {t P : ℕ} {D : Point}
    (h : FiniteInk c) (ht : TranslatesFrom (run c t) P D) :
    ∃ r M : ℕ, (∀ m ≥ M, (newSitesAfter c t P m).card = r) ∧
      |D.1| + |D.2| ≤ 2 * ((P : ℤ) - 2 * r) ∧ 2*r < P := by
  obtain ⟨r, M, hm, hb⟩ := translator_discovery_bound (finite_restart c h t) ht
  obtain ⟨N, hn⟩ := prefix_stops_mattering c t P
  refine ⟨r, max M N, ?_, hb⟩
  intro m hmn
  rw [hn m (by omega)]
  exact hm m (by omega)

end Langton.Discovery
