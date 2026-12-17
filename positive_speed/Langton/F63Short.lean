import Langton.F63Lines

/-!
# Length of the short-version residue in the F63 argument

A direct replacement for the appeal to A71 in the last step of §3 of
`chronology/langton-dec16f63.md`. For every prefix of a run covered by
versions of length at most b, a site with changed paint is either read
within the first b steps or read within the last b steps. This bounds
the displacement using the line charges of `Langton.F63Lines`. Ke's
square exit bound then bounds the length. No restriction on paint outside
the visited sites is needed, even finiteness.
-/

namespace Langton.F63

open Finset

/-- A sufficient local property at one call. The witnesses need not be
in the interval being estimated. The first or last visit argument below
does not even require the witnesses to be adjacent visits. -/
def ShortCall (c : State) (b t : ℕ) : Prop :=
  (read c t = false → ∃ j, t < j ∧ j ≤ t+b ∧ (run c j).pos = (run c t).pos) ∧
  (read c t = true → ∃ i, i < t ∧ t ≤ i+b ∧ (run c i).pos = (run c t).pos)

private theorem unchanged (c : State) (p : Point) {u v : ℕ} (huv : u ≤ v)
    (h : ∀ i, u ≤ i → i < v → (run c i).pos ≠ p) :
    (run c v).board p = (run c u).board p := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v huv ih =>
    have ne := (h v huv (by omega)).symm
    have eq := ih (fun i hu hv => h i hu (by omega))
    simpa [run,step,ne] using eq

/-- Read dates in the two margins of a prefix. -/
def marginDates (u v b : ℕ) : Finset ℕ :=
  Ico u (u+b) ∪ Ico (v-b) v

theorem margin_card (u v b : ℕ) : (marginDates u v b).card ≤ 2*b := by
  apply (card_union_le _ _).trans
  rw [Nat.card_Ico, Nat.card_Ico]
  omega

/-- An initially black site with different final paint has its first
visit near the left end. A newly black site has its last visit near the
right end. The two arguments refer to the actual trajectory. -/
theorem changes_in_margins (c : State) (u v b : ℕ) (huv : u ≤ v)
    (h : ∀ t, u ≤ t → t < v → ShortCall c b t) (p : Point)
    (hd : (run c v).board p ≠ (run c u).board p) :
    p ∈ (marginDates u v b).image (fun i => (run c i).pos) := by
  let S := (Ico u v).filter (fun t => (run c t).pos = p)
  have mem (t : ℕ) : t ∈ S ↔ u ≤ t ∧ t < v ∧ (run c t).pos = p := by
    simp only [S, mem_filter, mem_Ico, and_assoc]
  have hn : S.Nonempty := by
    by_contra empty
    exact hd (unchanged c p huv (fun i hi ht he =>
      empty ⟨i,(mem i).mpr ⟨hi,ht,he⟩⟩))
  cases hs : (run c u).board p with
  | true =>
    let t := S.min' hn
    obtain ⟨hu,hv,hp⟩ := (mem t).mp (min'_mem S hn)
    have first (j : ℕ) (hj : u ≤ j) (he : (run c j).pos = p) : t ≤ j := by
      by_cases hlt : j < v
      · exact min'_le S j ((mem j).mpr ⟨hj,hlt,he⟩)
      · omega
    have hc := unchanged c p hu (fun j hju hj he => not_lt_of_ge (first j hju he) hj)
    have black : read c t = true := by rw [read,hp,hc,hs]
    obtain ⟨i,hi,hit,he⟩ := (h t hu hv).2 black
    have old : i < u := by
      apply lt_of_not_ge
      intro le
      exact not_lt_of_ge (first i le (he.trans hp)) hi
    exact mem_image.mpr ⟨t,mem_union.mpr (.inl (mem_Ico.mpr ⟨hu,by omega⟩)),hp⟩
  | false =>
    let t := S.max' hn
    obtain ⟨hu,hv,hp⟩ := (mem t).mp (max'_mem S hn)
    have last (j : ℕ) (hj : j < v) (he : (run c j).pos = p) : j ≤ t := by
      by_cases hge : u ≤ j
      · exact le_max' S j ((mem j).mpr ⟨hge,hj,he⟩)
      · omega
    have hc := unchanged c p (show t+1 ≤ v by omega)
      (fun j ht hj he => by have := last j hj he; omega)
    have white : read c t = false := by
      cases hr : read c t with
      | false => rfl
      | true =>
        have e : (run c t).board p = true := by simpa [read,hp] using hr
        exfalso
        apply hd
        rw [hs,hc]
        simp [run,step,hp,e]
    obtain ⟨j,hj,htj,he⟩ := (h t hu hv).1 white
    have late : v ≤ j := by
      apply le_of_not_gt
      intro lt
      exact not_lt_of_ge (last j lt (he.trans hp)) hj
    exact mem_image.mpr ⟨t,mem_union.mpr (.inr (mem_Ico.mpr ⟨by omega,hv⟩)),hp⟩

/-- Confinement for every prefix, using the cost of net changes. -/
theorem short_radius (c : State) (u n b : ℕ)
    (h : ∀ t, u ≤ t → t < u+n → ShortCall c b t) :
    escapeRadius (run c u) n ≤ b+1 := by
  let V := (marginDates u (u+n) b).image (fun i => (run c i).pos)
  have bound : V.card ≤ 2*b := card_image_le.trans (margin_card _ _ _)
  have cost := LinePaint.displacement_cost (run c u) n V (by
    rw [← run_add]
    exact changes_in_margins c u (u+n) b (by omega) h)
  omega

def shortLimit (b : ℕ) : ℕ := squareEscapeTimeBound (b+1)

/-- Every contiguous interval of calls belonging to short versions has
uniformly bounded length, including when the versions straddle the interval. -/
theorem short_run (c : State) (u v b : ℕ) (huv : u ≤ v)
    (h : ∀ t, u ≤ t → t < v →
      ((read c t = false → ∃ j, t < j ∧ j ≤ t+b ∧ (run c j).pos = (run c t).pos) ∧
       (read c t = true → ∃ i, i < t ∧ t ≤ i+b ∧ (run c i).pos = (run c t).pos))) :
    v-u ≤ shortLimit b := by
  obtain ⟨n,hn,ex⟩ := exits_square_by (run c u) (b+1)
  have lt : v < u+n := by
    by_contra! le
    exact not_le_of_gt ex (short_radius c u n b (fun t htu htn => h t htu (htn.trans_le le)))
  unfold shortLimit
  omega

end Langton.F63
