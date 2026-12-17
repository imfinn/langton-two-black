import Langton.K4Site
import Langton.K4Bound

/-! # Recovering colors and terminal masks in an oriented half-plane

The first read of a site sees the opening field. Every subsequent read
sees the previous write, even when a role leaves and reenters the half-plane
between those dates. Only the visited part of the field is used.
-/
namespace Langton.F63.B92.Replay
open Finset Filter
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)
  {w : Word} {b : Bool} {c d : ℤ}

/-- Successive visits in a role have opposite colors. Transport the board
bit through the finite gap in the original recordings. -/
private theorem next_ink {i j : ℤ} (lt : i < j)
    (e : pos x (w*tick^i) = pos x (w*tick^j))
    (none : ∀ t, i < t → t < j → pos x (w*tick^t) ≠ pos x (w*tick^i))
    (h : Replay A x) :
    x (w*tick^j,.black) = !(x (w*tick^i,.black)) := by
  let u := w*tick^i
  have carry (t : ℤ) (l : i < t) (r : t ≤ j) : ∀ᶠ k in atTop,
      (h.state k (w*tick^t)).board (h.state k u).pos = !(x (u,.black)) := by
    induction t using Int.inductionOn' (b:=i+1) with
    | H0 =>
      rw [zpow_add_one,← mul_assoc]
      filter_upwards [h.tick_time u,h.color u] with k s a
      change (h.state k (u*tick)).board (h.state k u).pos = _
      unfold state
      rw [s,← a]; simp [run,step,read]
    | Hs y hy ih =>
      have step : w*tick^(y+1) = w*tick^y*tick := by rw [zpow_add_one,mul_assoc]
      rw [step]
      filter_upwards [ih (by omega) (by omega), h.tick_time (w*tick^y),
        h.position (w*tick^y),h.position u] with k c s a b
      have ne : (h.state k u).pos ≠ (h.state k (w*tick^y)).pos := by
        rw [a,b]
        exact fun eq => none y (by omega) (by omega) (add_right_cancel eq.symm)
      unfold state
      rw [s]
      exact (if_neg ne).trans c
    | Hp y hy ih => omega
  obtain ⟨k,p,a,b,c⟩ := ((carry j lt le_rfl).and ((h.position u).and
    ((h.position (w*tick^j)).and (h.color (w*tick^j))))).exists
  rw [← c]
  change (h.state k (w*tick^j)).board (h.state k (w*tick^j)).pos = _
  change pos x u = _ at e
  rw [b,← e,← a]
  exact p

private theorem first_ink (a : Dates x w b c) (n : ℕ)
    (first : ∀ j < n, a.site j ≠ a.site n) :
    h.entry (h.role w) (a.site n) ↔ a.ink n = true := by
  have e := h.entry_color (w*tick^(a.time n))
  rw [h.zrole] at e
  apply e
  intro t lt same
  rw [mul_assoc,← zpow_add] at same
  obtain ⟨j,f⟩ := a.allIn (a.time n + t) (by rw [same]; exact a.inside n)
  exact first j (a.strict.lt_iff_lt.mp (by omega)) (by unfold Dates.site; rw [f,same])

private theorem later_ink (a : Dates x w b c) {m n : ℕ} (lt : m < n) (e : a.site m = a.site n)
    (gap : ∀ j, m < j → j < n → a.site j ≠ a.site n)
    (h : Replay A x) : a.ink n = !a.ink m := by
  apply next_ink (a.strict lt) e _ h
  intro t l r eq
  obtain ⟨j,f⟩ := a.allIn t (by rw [eq]; exact a.inside m)
  apply gap j (a.strict.lt_iff_lt.mp (by omega)) (a.strict.lt_iff_lt.mp (by omega))
  rw [← e]
  unfold Dates.site
  rw [f,eq]

/-- A translated list of sites determines the next read from earlier
colors and the opening field on first visits. -/
theorem same_ink (a : Dates x w b c) (f : Dates x w b d) (s : Point)
    (period : PeriodicSet (h.entry (h.role w)) s) (n : ℕ)
    (sites : ∀ i ≤ n, f.site i = a.site i + s)
    (cols : ∀ i < n, f.ink i = a.ink i) : f.ink n = a.ink n := by
  have eq (j) (lt : j < n) : f.site j = f.site n ↔ a.site j = a.site n := by
    rw [sites j lt.le,sites n le_rfl,add_left_inj]
  let prev := (range n).filter (fun i => a.site i = a.site n)
  by_cases existsPrev : prev.Nonempty
  · obtain ⟨m,mem,last⟩ := exists_max_image prev id existsPrev
    have lt := mem_range.mp (mem_filter.mp mem).1
    have e := (mem_filter.mp mem).2
    have gap (j) (l : m < j) (r : j < n) (s : a.site j = a.site n) :=
      (not_le.mpr l) (last j (mem_filter.mpr ⟨mem_range.mpr r,s⟩))
    rw [later_ink a lt e gap h,later_ink f lt ((eq m lt).mpr e)
      (fun j l r e => gap j l r ((eq j r).mp e)) h,cols m lt]
  · have first (j) (l : j < n) (e : a.site j = a.site n) :=
      existsPrev ⟨j,mem_filter.mpr ⟨mem_range.mpr l,e⟩⟩
    rw [Bool.eq_iff_iff,← h.first_ink a n first,
      ← h.first_ink f n (fun j l e => first j l ((eq j l).mp e)), sites n le_rfl,← period]

private theorem eastern_site (a : Dates x w b c) {z : Point} (za : c ≤ east b z) :
    h.foot (h.role w) z ↔ ∃ n, a.site n = z := by
  constructor
  · rintro ⟨u,r,rfl⟩
    obtain ⟨t,e⟩ := h.role_pos w u r.symm
    obtain ⟨n,f⟩ := a.allIn t (by rwa [← e])
    exact ⟨n,by unfold Dates.site; rw [f,← e]⟩
  · rintro ⟨n,s⟩
    exact ⟨_,h.zrole w (a.time n),s⟩

private theorem last_ink (a : Dates x w b c) (n : ℕ)
    (last : ∀ j, n < j → a.site j ≠ a.site n) :
    h.endsOn (h.role w) (a.site n) ↔ a.ink n = false := by
  have e := h.endsOn_color (w*tick^(a.time n))
  rw [h.zrole] at e
  apply e
  intro t lt same
  rw [mul_assoc,← zpow_add] at same
  obtain ⟨j,f⟩ := a.allIn (a.time n + t) (by rw [same]; exact a.inside n)
  exact last j (a.strict.lt_iff_lt.mp (by omega)) (by unfold Dates.site; rw [f,same])

/-- A terminal write gives its own last date, even without a prior bound
on the number of visits. -/
private theorem eastern_end (a : Dates x w b c) {z : Point} (za : c ≤ east b z) :
    h.endsOn (h.role w) z ↔
      ∃ n, a.site n = z ∧ a.ink n = false ∧ ∀ j, n < j → a.site j ≠ z := by
  constructor
  · rintro ⟨r,lt,u,e,g,rfl⟩
    obtain ⟨t,lag⟩ := (h.same_iff _ _).mp ((h.same _ _).mp e.symm)
    have eq : pos x (w*tick^t) = pos x u := by
      obtain ⟨k,l,d,p,q⟩ := (lag.and ((h.ztime w t).and
        ((h.position (w*tick^t)).and (h.position u)))).exists
      have tie : h.time k (w*tick^t) = h.time k u := by omega
      unfold state at p
      rw [tie,q] at p
      exact (add_right_cancel p).symm
    obtain ⟨n,f⟩ := a.allIn t (by rwa [eq])
    have site : a.site n = pos x u := by unfold Dates.site; rw [f,eq]
    have last (j) (l : n < j) : a.site j ≠ pos x u := by
      intro same
      let v := w*tick^(a.time j)
      have big := a.strict l
      have before := h.before (((h.zrole w (a.time j)).trans_lt lt).trans_eq g.symm)
      have far := (h.less _ _).mp ((e.trans_lt lt).trans_eq g.symm)
      obtain ⟨k,b,d,o,m,p,q,i⟩ := (lag.and ((h.ztime w (a.time j)).and
        ((h.outgoing u far).and ((h.at_vertex u).and ((h.position u).and
          ((h.position v).and before)))))).exists
      change h.time k v < _ at i
      change (h.time k v : ℤ) = _ at d
      change pos x v = pos x u at same
      apply ((A (h.n k)).sound _ m.1).unused (h.time k v) (by omega) (by omega)
      change (h.state k v).pos = _
      rw [q,same,← p,m.2]
    refine ⟨n,site,?_,last⟩
    apply (h.last_ink a n (by rw [site]; exact last)).mp
    rw [site]
    exact ⟨r,lt,u,e,g,rfl⟩
  · rintro ⟨n,rfl,col,last⟩
    exact (h.last_ink a n last).mpr col

/-- Identical translated signed half-plane lists identify both masks
throughout the common half-plane, including sites never touched. -/
theorem same_eastern (a : Dates x w b c) (f : Dates x w b d) (s : Point)
    (sites : ∀ i, f.site i = a.site i + s) (cols : ∀ i, f.ink i = a.ink i)
    (z : Point) (za : c ≤ east b z) (zf : d ≤ east b (z+s)) :
    (h.foot (h.role w) z ↔ h.foot (h.role w) (z+s)) ∧
    (h.endsOn (h.role w) z ↔ h.endsOn (h.role w) (z+s)) := by
  rw [h.eastern_site a za,h.eastern_site f zf,h.eastern_end a za,h.eastern_end f zf]
  simp only [sites,cols,ne_eq,add_left_inj,iff_self,and_self]

end Langton.F63.B92.Replay
