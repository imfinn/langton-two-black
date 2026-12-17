import Langton.F63TrafficData

/-!
# C72 §3. Genuine versions from uninterrupted whole traversals

All dates in the traversal assumptions are ordinary call dates. The
endpoint inequalities for versions use the shifted dates of F63Trace.
Within a tile two consecutive traversals of the list are separated by
an arbitrary gap, during which that tile alone must be untouched.
-/

namespace Langton.F63.Traffic
open Finset

variable {G n : ℕ}

/-- A site of the n-column tile associated to list a. -/
def OnTile (d : Lists G n) (y : ℤ) (a : ℕ) (p : Point) : Prop :=
  d.left a ≤ p.1 ∧ p.1 < d.left a + n ∧ (p.2 = y ∨ p.2 = y+1)

/-- At least one White and both rows in either order suffice. -/
structure Column (c : State) (u : ℕ) (x y : ℤ) : Prop where
  sites : ((run c u).pos = (x,y) ∧ (run c (u+1)).pos = (x,y+1)) ∨
    ((run c u).pos = (x,y+1) ∧ (run c (u+1)).pos = (x,y))
  white : read c u = false ∨ read c (u+1) = false

/-- Actual trace hypotheses, with no requirements on the board at entry
or exit. A call may belong to only one of the listed traversals. -/
structure Clean (d : Lists G n) (c : State) (T : ℕ) (y : ℤ) : Prop where
  limit : ∀ a t, a < G → t < d.g a → d.start a t + 2*n ≤ T
  pair : ∀ a t j, a < G → t < d.g a → j < n →
    Column c (d.slot a t j - 1) (d.left a + j) y
  gap : ∀ a t u, a < G → t+1 < d.g a →
    d.start a t + 2*n ≤ u → u < d.start a (t+1) → ¬ OnTile d y a (run c u).pos
  separate : ∀ a t b s u, a < G → t < d.g a → b < G → s < d.g b →
    d.start a t ≤ u → u < d.start a t + 2*n →
    d.start b s ≤ u → u < d.start b s + 2*n → a = b ∧ t = s

variable {d : Lists G n} {c : State} {T a t j : ℕ} {x y : ℤ}

private theorem Column.at_site {u w : ℕ} (h : Column c u x y)
    (h₁ : u ≤ w) (h₂ : w ≤ u+1) :
    (run c w).pos.1 = x ∧ ((run c w).pos.2 = y ∨ (run c w).pos.2 = y+1) := by
  rcases show w = u ∨ w = u+1 by omega with rfl|rfl <;>
    rcases h.sites with ⟨e,f⟩|⟨e,f⟩ <;> simp [e,f]

private theorem Column.hit {u : ℕ} {p : Point} (h : Column c u x y)
    (hx : p.1 = x) (hy : p.2 = y ∨ p.2 = y+1) :
    ∃ w, u ≤ w ∧ w ≤ u+1 ∧ (run c w).pos = p := by
  have pos : p = (x,y) ∨ p = (x,y+1) :=
    hy.imp (Prod.ext hx) (Prod.ext hx)
  rcases h.sites with ⟨e,f⟩|⟨e,f⟩ <;> rcases pos with rfl|rfl
  · exact ⟨u,le_rfl,by omega,e⟩
  · exact ⟨u+1,by omega,le_rfl,f⟩
  · exact ⟨u+1,by omega,le_rfl,f⟩
  · exact ⟨u,le_rfl,by omega,e⟩

private theorem Column.no_repeat {u w r : ℕ} (h : Column c u x y)
    (hw : u ≤ w) (hr : r ≤ u+1) (lt : w < r) :
    (run c w).pos ≠ (run c r).pos := by
  obtain rfl : w = u := by omega
  obtain rfl : r = w+1 := by omega
  rcases h.sites with ⟨e,f⟩|⟨e,f⟩ <;> simp [e,f]

private theorem slot_inside (d : Lists G n) (a t j : ℕ) (hj : j < n) :
    d.start a t + 1 ≤ d.slot a t j ∧ d.slot a t j + 1 ≤ d.start a t + 2*n := by
  unfold Lists.slot
  split <;> omega

/-- No call outside the designated slot in a traversal has column j. -/
private theorem Clean.only_slot (h : Clean d c T y) (ha : a < G) (ht : t < d.g a)
    {u : ℕ} (l : d.start a t ≤ u) (r : u < d.start a t + 2*n)
    (col : (run c u).pos.1 = d.left a + j) :
    d.slot a t j - 1 ≤ u ∧ u ≤ d.slot a t j := by
  let p := (u - d.start a t) / 2
  let i := if d.east a t then p else n-1-p
  have hi : i < n := by unfold i p; split <;> omega
  have which : d.slot a t i - 1 ≤ u ∧ u ≤ d.slot a t i := by
    unfold Lists.slot i p
    cases d.east a t <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega
  have eq := ((h.pair a t i ha ht hi).at_site (w:=u) which.1 (by omega)).1
  have match_j : j = i := by omega
  rw [match_j]
  exact which


/-- A White write in the earlier slot is paid at the very next read
of its site, which lies in the corresponding slot of the later traversal. -/
theorem Clean.versionAt (h : Clean d c T y)
    (ha : a < G) (ht : t+1 < d.g a) (hj : j < n) :
    ∃ I, Valid c T I ∧ Full T I ∧ OnTile d y a I.site ∧
      I.site.1 = d.left a + j ∧
      (d.slot a t j ≤ I.w ∧ I.w ≤ d.slot a t j + 1) ∧
      (d.slot a (t+1) j ≤ I.r ∧ I.r ≤ d.slot a (t+1) j + 1) := by
  have left := h.pair a t j ha (by omega) hj
  have right := h.pair a (t+1) j ha ht hj
  have prev := slot_inside d a t j hj
  have next := slot_inside d a (t+1) j hj
  have gap := d.space a t ha ht
  have fin := h.limit a (t+1) ha ht
  obtain ⟨w,wl,wu,color⟩ : ∃ w, d.slot a t j - 1 ≤ w ∧ w ≤ d.slot a t j ∧
      read c w = false := by
    rcases left.white with hw|hw
    · exact ⟨_,le_rfl,by omega,hw⟩
    · exact ⟨_,by omega,by omega,hw⟩
  have wt : w < T := by omega
  obtain ⟨I,vi,endi⟩ := covered c wt
  obtain ⟨pos,write,_⟩ := atCall vi wt endi
  have wc := write color
  obtain ⟨xpos,ypos⟩ := left.at_site wl (by omega)
  rw [pos] at xpos ypos
  have tile : OnTile d y a I.site := ⟨by omega,by omega,ypos⟩
  obtain ⟨r,rl,ru,hit⟩ := right.hit xpos ypos
  have upper : I.r ≤ r+1 := le_of_not_gt (fun bad => vi.unused r (by omega) bad hit)
  have before : I.r ≤ T := by omega
  have ord := vi.order
  have lower : d.slot a (t+1) j ≤ I.r := by
    by_contra! early
    let u := I.r-1
    have shift : I.r = u+1 := by unfold u; omega
    have paint := (vi.eraser u shift (by omega)).1
    have col : (run c u).pos.1 = d.left a + j := by rw [paint,xpos]
    by_cases first : u < d.start a t + 2*n
    · have only := h.only_slot ha (t:=t) (by omega) (by omega) first col
      exact left.no_repeat wl (r:=u) (by omega) (by omega) (pos.trans paint.symm)
    by_cases later : d.start a (t+1) ≤ u
    · have := h.only_slot ha ht later (by omega) col
      omega
    · exact h.gap a t u ha ht (by omega) (by omega) (paint.symm ▸ tile)
  exact ⟨I,vi,⟨by omega,before⟩,tile,xpos,⟨by omega,by omega⟩,lower,by omega⟩


/-- Produce a jointly injective choice of real completed versions for all
list boundaries and columns. Two adjacent boundaries may share a traversal. -/
theorem Clean.versions {S : Finset V} (hc : Clean d c T y)
    (cover : ∀ I, Valid c T I → Full T I → (∃ a < G, OnTile d y a I.site) → I ∈ S) :
    Nonempty (Versions d S) := by
  have ex (a t j : ℕ) : ∃ I : V, a < G → t+1 < d.g a → j < n →
      I ∈ S ∧ I.site.1 = d.left a + j ∧
      (d.slot a t j ≤ I.w ∧ I.w ≤ d.slot a t j + 1) ∧
      (d.slot a (t+1) j ≤ I.r ∧ I.r ≤ d.slot a (t+1) j + 1) := by
    by_cases yes : a < G ∧ t+1 < d.g a ∧ j < n
    · obtain ⟨I,vi,fi,tile,col,write,erase⟩ := hc.versionAt yes.1 yes.2.1 yes.2.2
      exact ⟨I,fun _ _ _ => ⟨cover I vi fi ⟨a,yes.1,tile⟩,col,write,erase⟩⟩
    · exact ⟨⟨(0,0),0,0⟩,fun ha ht hj => (yes ⟨ha,ht,hj⟩).elim⟩
  choose v spec using ex
  refine ⟨⟨v,fun a t j ha ht hj => (spec a t j ha ht hj).1,
    fun a t j ha ht hj => (spec a t j ha ht hj).2.1,
    fun a t j ha ht hj => (spec a t j ha ht hj).2.2.1,
    fun a t j ha ht hj => (spec a t j ha ht hj).2.2.2,?_⟩⟩
  intro a t j b s i ha ht hj hb hs hi e
  obtain ⟨_,x,w,_⟩ := spec a t j ha ht hj
  obtain ⟨_,x',w',_⟩ := spec b s i hb hs hi
  have := slot_inside d a t j hj
  have := slot_inside d b s i hi
  rw [e] at x w
  obtain ⟨ea,et⟩ := hc.separate a t b s ((v b s i).w-1) ha (by omega) hb
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [ea] at x
  exact ⟨ea,et,by omega⟩

/-- The finite ledger restricted exactly to full versions in the supplied
tiles exists, without any hypothesis of ledger completeness. -/
theorem Clean.tileLedger (hc : Clean d c T y) :
    ∃ S : Finset V,
      (∀ I, I ∈ S ↔ Valid c T I ∧ Full T I ∧ ∃ a < G, OnTile d y a I.site) ∧
      Nonempty (Versions d S) := by
  classical
  obtain ⟨A,sound,all⟩ := ledger c T
  let S := A.filter (fun I => Full T I ∧ ∃ a < G, OnTile d y a I.site)
  have cover (I : V) (vi : Valid c T I) (fi : Full T I)
      (tile : ∃ a < G, OnTile d y a I.site) : I ∈ S := by
    obtain ⟨w,r,we,_,lt,fin,_⟩ := genuine vi fi
    obtain ⟨J,hj,hit⟩ := all w (by omega)
    have eq := end_unique vi (sound J hj) (by omega) (Or.inl we) hit
    exact mem_filter.mpr ⟨eq.symm ▸ hj,fi,tile⟩
  refine ⟨S,?_,hc.versions cover⟩
  intro I
  exact ⟨fun hi => ⟨sound I (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩,
    fun h => cover I h.1 h.2.1 h.2.2⟩

end Langton.F63.Traffic
