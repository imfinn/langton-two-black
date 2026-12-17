import Langton.F63TileFacts

/-! C72 §3. Grouping the whole traversals into uninterrupted lists

Assign a start to its tile until the first interruption on that tile.
After that, use the most recent earlier interruption on the tile as
the group label. Enumerate the labels without duplicates, and sort the
finite fiber of each label by the start date. A gap between consecutive
starts in one fiber cannot contain a visit to the same tile.
-/

namespace Langton.F63.Traffic
open Finset

private def earlier (E : Finset ℕ) (tile : ℕ → ℕ) (s : ℕ) :=
  E.filter (fun e => tile e = tile s ∧ e < s)

private def label (E : Finset ℕ) (tile : ℕ → ℕ) (s : ℕ) : ℕ ⊕ ℕ :=
  if h : (earlier E tile s).Nonempty then Sum.inr ((earlier E tile s).max' h)
  else Sum.inl (tile s)

variable {E S : Finset ℕ} {tile : ℕ → ℕ} {s v : ℕ}

private theorem label_tile (E : Finset ℕ) (tile : ℕ → ℕ) (s : ℕ) :
    Sum.elim id tile (label E tile s) = tile s := by
  unfold label
  split
  · rename_i h
    exact (mem_filter.mp (max'_mem (earlier E tile s) h)).2.1
  · rfl

private theorem label_count {N : ℕ} (E : Finset ℕ) (hs : ∀ s ∈ S, tile s < N) :
    (S.image (label E tile)).card ≤ N + E.card := by
  have sub : S.image (label E tile) ⊆ (range N).disjSum E := by
    intro a ha
    obtain ⟨s,ms,rfl⟩ := mem_image.mp ha
    unfold label
    split
    · rename_i h
      exact inr_mem_disjSum.mpr (mem_filter.mp (max'_mem (earlier E tile s) h)).1
    · exact inl_mem_disjSum.mpr (mem_range.mpr (hs s ms))
  simpa using card_le_card sub

private theorem no_event (eq : label E tile s = label E tile v)
    {e : ℕ} (he : e ∈ E) (ht : tile e = tile s) (l : s ≤ e) (r : e < v) : False := by
  have te : tile s = tile v := by rw [← label_tile E tile s,eq,label_tile]
  have h : e ∈ earlier E tile v := mem_filter.mpr ⟨he,ht.trans te,r⟩
  unfold label at eq
  rw [dif_pos (show (earlier E tile v).Nonempty from ⟨e,h⟩)] at eq
  split at eq
  · rename_i hs
    have lt := (mem_filter.mp (max'_mem (earlier E tile s) hs)).2.2
    have le := le_max' (earlier E tile v) e h
    have := Sum.inr.inj eq
    omega
  · exact nomatch eq

private theorem intermediate (eq : label E tile s = label E tile v)
    {u : ℕ} (ht : tile u = tile s) (l : s ≤ u) (r : u < v) :
    label E tile u = label E tile s := by
  have prev : earlier E tile u = earlier E tile s := by
    ext e
    simp only [earlier,mem_filter,ht]
    constructor
    · rintro ⟨me,te,lt⟩
      exact ⟨me,te,lt_of_not_ge (fun ge => no_event eq me te ge (lt.trans r))⟩
    · rintro ⟨me,te,lt⟩
      exact ⟨me,te,lt.trans_le l⟩
  simp only [label,prev,ht]

private def nthDate (D : Finset ℕ) (t : ℕ) : ℕ :=
  if h : t < D.card then D.orderEmbOfFin rfl ⟨t,h⟩ else 0

private theorem nth_mem {D : Finset ℕ} {t : ℕ} (ht : t < D.card) : nthDate D t ∈ D := by
  rw [nthDate,dif_pos ht]
  exact orderEmbOfFin_mem _ _ _

private theorem nth_mono {D : Finset ℕ} {i j : ℕ} (hi : i < D.card) (hj : j < D.card) :
    nthDate D i < nthDate D j ↔ i < j := by
  rw [nthDate,dif_pos hi,nthDate,dif_pos hj]
  exact (D.orderEmbOfFin rfl).lt_iff_lt

private theorem nth_surj {D : Finset ℕ} {s : ℕ} (hs : s ∈ D) :
    ∃ t < D.card, nthDate D t = s := by
  have mem : s ∈ Set.range (D.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hs
  obtain ⟨i,rfl⟩ := mem
  exact ⟨i.val,i.isLt,by rw [nthDate,dif_pos i.isLt]⟩

private theorem nth_consec {D : Finset ℕ} {t u : ℕ} (ht : t+1 < D.card) (hu : u ∈ D)
    (l : nthDate D t < u) (r : u < nthDate D (t+1)) : False := by
  obtain ⟨i,hi,rfl⟩ := nth_surj hu
  have a := (nth_mono (show t < D.card by omega) hi).mp l
  have b := (nth_mono hi ht).mp r
  omega

private theorem nth_unique {D : Finset ℕ} {i j : ℕ} (hi : i < D.card) (hj : j < D.card)
    (eq : nthDate D i = nthDate D j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (((nth_mono hi hj).mpr h).ne.elim eq).elim
  · exact h
  · exact (((nth_mono hj hi).mpr h).ne.elim eq.symm).elim

variable {c : State} {x y : ℤ} {W n T : ℕ} {U : Finset ℕ}

/-- Any visit in a gap either belongs to a whole traversal, which would
insert a new date in the sorted fiber, or is paid by an interruption,
which would change the label. -/
private theorem untouched (p : Pieces c x y W n 0 T S E U)
    {i u : ℕ} (hs : s ∈ S) (hv : v ∈ S)
    (same : label E (tileAt c x n) s = label E (tileAt c x n) v)
    (consec : ∀ w ∈ S, label E (tileAt c x n) w = label E (tileAt c x n) s →
      s < w → w < v → False)
    (key : tileAt c x n s = i) (l : s + 2*n ≤ u) (r : u < v) :
    ¬ (x + ↑(i*n) ≤ (run c u).pos.1 ∧ (run c u).pos.1 < x + ↑(i*n) + n ∧
      ((run c u).pos.2 = y ∨ (run c u).pos.2 = y+1)) := by
  rintro ⟨lo,hi,row⟩
  have tu := (tile_of_range lo hi).trans key.symm
  have fi : i < W/n := key ▸ (p.valid s hs).2.2.1
  have lim := (Nat.mul_le_mul_right n fi).trans (Nat.div_mul_le_self W n)
  rw [Nat.succ_mul] at lim
  have rect : InRect x y W (run c u).pos := ⟨by omega,by omega,row⟩
  have := (p.valid v hv).2.1
  rcases p.cover u (Nat.zero_le _) (by omega) rect with ⟨w,mw,a,b⟩|extra
  · have tw := ((p.valid w mw).2.2.tile a b).symm.trans tu
    have sw : s < w := by omega
    exact consec w mw (intermediate same tw sw.le (a.trans_lt r)) sw (a.trans_lt r)
  · obtain ⟨e,he,le,te,free⟩ := p.paid u extra
    have := free s hs
    exact no_event same he (te.trans tu) (by omega) (le.trans_lt r)

/-- Number the labels by the consecutive integers below their cardinality.
The value of this function outside that range is never used. -/
private noncomputable def keyAt (L : Finset (ℕ ⊕ ℕ)) (a : ℕ) :=
  if h : a < L.card then (L.equivFin.symm ⟨a,h⟩).val else Sum.inl 0

private theorem key_mem {L : Finset (ℕ ⊕ ℕ)} {a : ℕ} (ha : a < L.card) : keyAt L a ∈ L := by
  rw [keyAt,dif_pos ha]
  exact Subtype.property _

private theorem key_inj {L : Finset (ℕ ⊕ ℕ)} {a b : ℕ}
    (ha : a < L.card) (hb : b < L.card) (e : keyAt L a = keyAt L b) : a = b := by
  rw [keyAt,dif_pos ha,keyAt,dif_pos hb] at e
  exact congrArg Fin.val (L.equivFin.symm.injective (Subtype.ext e))

private theorem key_surj {L : Finset (ℕ ⊕ ℕ)} {i : ℕ ⊕ ℕ} (hi : i ∈ L) :
    ∃ a < L.card, keyAt L a = i := by
  let a := L.equivFin ⟨i,hi⟩
  exact ⟨a.val,a.isLt,by rw [keyAt,dif_pos a.isLt]; simp [a]⟩

/-- C72 §3. Every supplied whole traversal occurs in an uninterrupted
list, with at most one list per full tile plus one per interruption. -/
theorem group (p : Pieces c x y W n 0 T S E U) (hn : 2 ≤ n) :
    ∃ G, ∃ d : Traversals G n c T y, G ≤ W/n + E.card ∧
      (∀ s ∈ S, ∃ a < G, ∃ t < d.g a, d.start a t = s) ∧
      ∀ a < G, ∃ i < W/n, d.left a = x + ↑(i*n) := by
  classical
  let tile := tileAt c x n
  let L := S.image (label E tile)
  let D (a : ℕ) := S.filter (fun u => label E tile u = keyAt L a)
  let idx (a : ℕ) := Sum.elim id tile (keyAt L a)
  let start (a : ℕ) := nthDate (D a)
  let left (a : ℕ) := x + (↑(idx a*n) : ℤ)
  have small (s : ℕ) (hs : s ∈ S) : tile s < W/n := (p.valid s hs).2.2.1
  have atTile (a s : ℕ) (e : label E tile s = keyAt L a) : tile s = idx a := by
    unfold idx
    rw [← e,label_tile]
  have mem (a t : ℕ) (ht : t < (D a).card) :
      start a t ∈ S ∧ label E tile (start a t) = keyAt L a := mem_filter.mp (nth_mem ht)
  have ex (s : ℕ) : ∃ east : Bool, s ∈ S →
      (∀ j < n, Column c (slotDate n s east j) (x + ↑(tile s * n) + j) y) ∧
      (vec (run c (slotDate n s east 0)).dir).1 = (if east then 1 else -1) := by
    by_cases hs : s ∈ S
    · obtain ⟨e,b⟩ := (p.valid s hs).2.2.2
      exact ⟨e,fun _ => b⟩
    · exact ⟨false,fun m => (hs m).elim⟩
  choose dir phys using ex
  have space (a t : ℕ) (_ha : a < L.card) (ht : t+1 < (D a).card) :
      start a t + 2*n ≤ start a (t+1) := by
    have u : t < (D a).card := by omega
    exact p.space _ (mem a t u).1 _ (mem a (t+1) ht).1 ((nth_mono u ht).mpr (by omega))
  have gap (a t u : ℕ) (_ha : a < L.card) (ht : t+1 < (D a).card)
      (l : start a t + 2*n ≤ u) (r : u < start a (t+1)) :
      ¬ (left a ≤ (run c u).pos.1 ∧ (run c u).pos.1 < left a + n ∧
        ((run c u).pos.2 = y ∨ (run c u).pos.2 = y+1)) := by
    obtain ⟨ms,es⟩ := mem a t (by omega)
    obtain ⟨mv,ev⟩ := mem a (t+1) ht
    apply untouched p ms mv (es.trans ev.symm) _ (atTile a _ es) l r
    intro w mw ew
    exact nth_consec ht (mem_filter.mpr ⟨mw,ew.trans es⟩)
  have sep (a t b u v : ℕ) (ha : a < L.card) (ht : t < (D a).card)
      (hb : b < L.card) (hu : u < (D b).card)
      (l : start a t ≤ v) (r : v < start a t + 2*n)
      (l' : start b u ≤ v) (r' : v < start b u + 2*n) :
      a = b ∧ t = u := by
    obtain ⟨ma,ea⟩ := mem a t ht
    obtain ⟨mb,eb⟩ := mem b u hu
    have eq : start a t = start b u := by
      rcases lt_trichotomy (start a t) (start b u) with h|h|h
      · have := p.space _ ma _ mb h
        omega
      · exact h
      · have := p.space _ mb _ ma h
        omega
    rw [eq] at ea
    obtain rfl := key_inj ha hb (ea.symm.trans eb)
    exact ⟨rfl,nth_unique ht hu eq⟩
  have pair (a t j : ℕ) (_ha : a < L.card) (ht : t < (D a).card) (hj : j < n) :
      Column c (slotDate n (start a t) (dir (start a t)) j) (left a + j) y := by
    obtain ⟨m,e⟩ := mem a t ht
    have h := (phys _ m).1 j hj
    rw [atTile a _ e] at h
    exact h
  let d : Traversals L.card n c T y :=
    ⟨fun a => (D a).card,start,fun a t => dir (start a t),left,by omega,space,
      fun a t _ ht => (p.valid _ (mem a t ht).1).2.1,pair,
      fun a t _ ht => (phys _ (mem a t ht).1).2,gap,sep⟩
  refine ⟨L.card,d,label_count E small,?_,?_⟩
  · intro s hs
    obtain ⟨a,ha,e⟩ := key_surj (show label E tile s ∈ L from mem_image_of_mem _ hs)
    obtain ⟨t,ht,et⟩ := nth_surj (show s ∈ D a from mem_filter.mpr ⟨hs,e.symm⟩)
    exact ⟨a,ha,t,ht,et⟩
  · intro a ha
    obtain ⟨s,hs,e⟩ := mem_image.mp (key_mem (L:=L) ha)
    exact ⟨idx a,by rw [← atTile a s e]; exact small s hs,rfl⟩

end Langton.F63.Traffic
