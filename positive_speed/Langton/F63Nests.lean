import Langton.F63Trace

/-!
# Line occupancy after deletion of packed paths and nests

Finite local lemma of B91 §2 and B92 §2 from the December 16 archive.
The same residue class modulo max R D + 1 enforces both spatial margins.
In an equal-rank class, simultaneous versions must then be strictly nested.
Thinning to every L-th writer spaces the erasers as well as the writers.

Only fully observed versions are used. Time coordinates in V are shifted
by one, preserving all differences. This is the finite cut estimate, not
the asymptotic packing alternative.
-/

namespace Langton.F63
open Finset

/-- Coordinate held fixed on a line. True chooses a column. -/
def axis (col : Bool) (p : Point) : ℤ := if col then p.1 else p.2

def sep (p q : Point) : ℕ := max (p.1-q.1).natAbs (p.2-q.2).natAbs

/-- The three time margins of B91. The first version encloses the second. -/
def NestPair (D L : ℕ) (I J : V) : Prop :=
  (I.site.1 = J.site.1 ∨ I.site.2 = J.site.2) ∧ D < sep I.site J.site ∧
  I.w + L ≤ J.w ∧ J.w + L ≤ J.r ∧ J.r + L ≤ I.r

/-- B92 pattern A with h versions, indexed from the outermost inwards.
Under 0 < L the pairwise inequalities force all versions to be distinct. -/
def LineNest (S : Finset V) (h D L : ℕ) : Prop :=
  ∃ (f : Fin h → V) (col : Bool) (z : ℤ),
    (∀ i, f i ∈ S ∧ axis col (f i).site = z ∧ (f i).w + L ≤ (f i).r) ∧
    ∀ i j, i < j → NestPair D L (f i) (f j)

def lineAt (S : Finset V) (t : ℕ) (col : Bool) (z : ℤ) : Finset V :=
  (active S t).filter (fun I => axis col I.site = z)

theorem mem_lineAt {I : V} {S : Finset V} {t : ℕ} {col : Bool} {z : ℤ} :
    I ∈ lineAt S t col z ↔ I ∈ S ∧ Live I t ∧ axis col I.site = z := by
  simp only [lineAt, active, Live, mem_filter, and_assoc]

private theorem fixed_axis {p q : Point} {col : Bool} (e : axis col p = axis col q) :
    p.1 = q.1 ∨ p.2 = q.2 := by
  cases col
  · exact Or.inr e
  · exact Or.inl e

private theorem residue_far (p q : Point) (col : Bool) (m : ℕ)
    (fixed : axis col p = axis col q) (diff : p ≠ q)
    (eq : (axis (!col) p % ((m:ℤ)+1)).toNat = (axis (!col) q % ((m:ℤ)+1)).toNat) :
    m < sep p q := by
  have pos : 0 < (m:ℤ)+1 := by omega
  have congr : Int.ModEq ((m:ℤ)+1) (axis (!col) q) (axis (!col) p) := by
    have := Int.emod_nonneg (axis (!col) p) pos.ne'
    have := Int.emod_nonneg (axis (!col) q) pos.ne'
    unfold Int.ModEq
    omega
  have z : axis (!col) p - axis (!col) q ≠ 0 := by
    intro e
    apply diff
    cases col
    · exact Prod.ext (sub_eq_zero.mp e) fixed
    · exact Prod.ext fixed (sub_eq_zero.mp e)
  have := Int.natAbs_le_of_dvd_ne_zero (Int.modEq_iff_dvd.mp congr) z
  cases col <;> simp only [axis,Bool.not_true,Bool.not_false,ite_false,ite_true,sep,
    Bool.false_eq_true] at * <;> omega

variable {c : State} {T : ℕ} {S : Finset V} {I J : V}

private theorem writers_distinct (hs : Sound c T S) (full : ∀ I ∈ S, Full T I)
    (hi : I ∈ S) (hj : J ∈ S) (e : I.w = J.w) : I = J := by
  have hiw := (full I hi).1
  have hir := (full I hi).2
  have hil := (hs I hi).order
  exact end_unique (t:=I.w-1) (hs I hi) (hs J hj) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega))

private theorem erasers_distinct (hs : Sound c T S) (full : ∀ I ∈ S, Full T I)
    (hi : I ∈ S) (hj : J ∈ S) (e : I.r = J.r) : I = J := by
  have hir := (full I hi).2
  have hil := (hs I hi).order
  exact end_unique (t:=I.r-1) (hs I hi) (hs J hj) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega))

private theorem margins {n : ℕ} (f : Fin n → V)
    (inc : StrictMono fun i => (f i).w) (dec : StrictAnti fun i => (f i).r)
    (i j : Fin n) (e : i ≤ j) :
    (f i).w + (j.val-i.val) ≤ (f j).w ∧ (f j).r + (j.val-i.val) ≤ (f i).r := by
  suffices gaps : ∀ m (b : i.val+m < n),
      (f i).w + m ≤ (f ⟨i.val+m,b⟩).w ∧ (f ⟨i.val+m,b⟩).r + m ≤ (f i).r by
    have eq : (⟨i.val+(j.val-i.val), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
    have r := gaps (j.val-i.val) (by omega)
    rw [eq] at r
    exact r
  intro m
  induction m with
  | zero => intro b; simp
  | succ m ih =>
    intro b
    have a : i.val+m < n := by omega
    have lt : (⟨i.val+m,a⟩ : Fin n) < ⟨i.val+(m+1),b⟩ := Nat.lt_succ_self _
    have w := inc lt
    have r := dec lt
    have := ih a
    dsimp only at w r
    omega

/-- All members of a single class have different writers and oppositely
ordered erasers. Thinning their ordered list preserves every time gap. -/
private theorem thin {U : Finset V} {h D L : ℕ} {col : Bool} {z : ℤ}
    (hL : 0 < L)
    (all : ∀ I ∈ U, I ∈ S ∧ axis col I.site = z ∧ I.w+L ≤ I.r)
    (inj : ∀ I ∈ U, ∀ J ∈ U, I.w = J.w → I = J)
    (anti : ∀ I ∈ U, ∀ J ∈ U, I.w < J.w → J.r < I.r ∧ D < sep I.site J.site)
    (many : L*(h-1) < U.card) : LineNest S h D L := by
  let W := U.image V.w
  have n : W.card = U.card :=
    card_image_iff.mpr (fun I hi J hj => inj I hi J hj)
  let w := W.orderEmbOfFin n
  have each (i : Fin U.card) : ∃ I ∈ U, I.w = w i :=
    mem_image.mp (W.orderEmbOfFin_mem n i)
  choose f mem eq using each
  have inc : StrictMono fun i => (f i).w := by
    intro i j lt
    dsimp only
    rw [eq,eq]
    exact w.strictMono lt
  have dec : StrictAnti fun i => (f i).r :=
    fun i j lt => (anti _ (mem i) _ (mem j) (inc lt)).1
  let select (i : Fin h) : Fin U.card :=
    ⟨L*i.val, lt_of_le_of_lt (Nat.mul_le_mul_left L (show i.val ≤ h-1 by omega)) many⟩
  refine ⟨fun i => f (select i),col,z,fun i => all _ (mem (select i)),?_⟩
  intro i j lt
  have gap : (select i).val + L ≤ (select j).val := by
    dsimp [select]
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  have ord : select i < select j := Fin.lt_def.mpr (by omega)
  obtain ⟨a,b⟩ := margins f inc dec _ _ ord.le
  have far := (anti _ (mem (select i)) _ (mem (select j)) (inc ord)).2
  obtain ⟨_,x,_⟩ := all _ (mem (select i))
  obtain ⟨_,y,long⟩ := all _ (mem (select j))
  exact ⟨fixed_axis (x.trans y.symm),far,by dsimp only; omega,long,by dsimp only; omega⟩


variable {R k D L h : ℕ} {rank : V → ℕ}

/-- B92 §2 finite line bound, using a single modulus to impose both
distance tests. The hypothesis excludes only pattern A on S. -/
theorem line_occupancy (hs : Sound c T S) (full : ∀ I ∈ S, Full T I)
    (hr : Ranked S R k rank) (hL : 0 < L) (none : ¬ LineNest S h D L)
    (t : ℕ) (col : Bool) (z : ℤ) :
    (lineAt S t col z).card ≤ L + k*(max R D+1)*(L*(h-1)) := by
  let Q := lineAt S t col z
  let W := Q.filter (fun I => I.w+L ≤ I.r)
  let F := Q.filter (fun I => ¬ I.w+L ≤ I.r)
  have part : W.card + F.card = Q.card :=
    filter_card_add_filter_neg_card_eq_card (s:=Q) (fun I => I.w+L ≤ I.r)
  have small : F.card ≤ L := by
    have room : F.card ≤ (Ico (t-L) t).card := by
      apply card_le_card_of_injOn (fun I => I.w-1)
      · intro I hi
        obtain ⟨hq,short⟩ := mem_filter.mp hi
        obtain ⟨hi,⟨left,right⟩,_⟩ := mem_lineAt.mp hq
        have pos := (full I hi).1
        exact mem_Ico.mpr (by omega)
      · intro I hi J hj e
        have si := (mem_lineAt.mp (mem_filter.mp hi).1).1
        have sj := (mem_lineAt.mp (mem_filter.mp hj).1).1
        have a := (full I si).1
        have b := (full J sj).1
        exact writers_distinct hs full si sj (by dsimp only at e; omega)
    rw [Nat.card_Ico] at room
    omega
  let m := max R D
  let label (I : V) := (rank I, (axis (!col) I.site % ((m:ℤ)+1)).toNat)
  let colors := range k ×ˢ range (m+1)
  have maps : ∀ I ∈ W, label I ∈ colors := by
    intro I hi
    have si := (mem_lineAt.mp (mem_filter.mp hi).1).1
    refine mem_product.mpr ⟨mem_range.mpr (hr.1 I si),mem_range.mpr ?_⟩
    have := Int.emod_lt_of_pos (axis (!col) I.site) (show 0 < ((m:ℤ)+1) by omega)
    dsimp [label]
    omega
  have bound : W.card ≤ colors.card * (L*(h-1)) := by
    apply le_of_not_gt
    intro bad
    obtain ⟨y,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps bad
    let U := W.filter (fun I => label I = y)
    have details (I : V) (hi : I ∈ U) :
        I ∈ S ∧ Live I t ∧ axis col I.site = z ∧ I.w + L ≤ I.r ∧ label I = y := by
      obtain ⟨hw,he⟩ := mem_filter.mp hi
      obtain ⟨hq,hl⟩ := mem_filter.mp hw
      obtain ⟨s,l,a⟩ := mem_lineAt.mp hq
      exact ⟨s,l,a,hl,he⟩
    apply none
    apply thin (U:=U) (col:=col) (z:=z) hL _ _ _ many
    · intro I hi
      obtain ⟨s,_,a,l,_⟩ := details I hi
      exact ⟨s,a,l⟩
    · intro I hi J hj
      exact writers_distinct hs full (details I hi).1 (details J hj).1
    · intro I hi J hj lt
      obtain ⟨si,li,ai,_,yi⟩ := details I hi
      obtain ⟨sj,lj,aj,_,yj⟩ := details J hj
      have diff : I ≠ J := by intro h; rw [h] at lt; omega
      have pos : I.site ≠ J.site := fun e =>
        diff (live_unique (hs I si) (hs J sj) li lj e)
      have far := residue_far I.site J.site col m (ai.trans aj.symm) pos
        (congrArg Prod.snd (yi.trans yj.symm))
      have er : I.r ≠ J.r := fun e => diff (erasers_distinct hs full si sj e)
      have eq : rank I = rank J := congrArg Prod.fst (yi.trans yj.symm)
      unfold m at far
      refine ⟨?_,by omega⟩
      apply lt_of_not_ge
      intro le
      have edge : Arrow R I J :=
        ⟨lt,lt_of_le_of_lt lj.1 li.2,by omega,lt_of_le_of_lt (le_max_left _ _) far⟩
      exact (hr.2 I si J sj edge).ne eq
  have size : colors.card = k*(max R D+1) := by simp [colors,m]
  rw [size] at bound
  change Q.card ≤ _
  omega

/-- B91 §2, excluding just one pair with all three temporal margins. -/
theorem pair_occupancy (hs : Sound c T S) (full : ∀ I ∈ S, Full T I)
    (hr : Ranked S R k rank) (hL : 0 < L)
    (none : ∀ I ∈ S, ∀ J ∈ S, ¬ NestPair D L I J)
    (t : ℕ) (col : Bool) (z : ℤ) :
    (lineAt S t col z).card ≤ L + k*(max R D+1)*L := by
  have avoid : ¬ LineNest S 2 D L := by
    rintro ⟨f,_,_,mem,nest⟩
    exact none _ (mem 0).1 _ (mem 1).1 (nest 0 1 (by decide))
  simpa using line_occupancy hs full hr hL avoid t col z

end Langton.F63
