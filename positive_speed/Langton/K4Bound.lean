import Langton.K4Residue

/-! # Cost descent on actual stationary roles

A periodic opening field need only give a bounded period for the support
and terminal writes. Under this local preparation rule the ordered-family
descent forces a single spatial period for every surviving donor mask.
The proof does not assume any initial periods for roles, histories or
individual payments.
-/
namespace Langton.F63.B92.Replay

def PeriodicSet (s : Point → Prop) (v : Point) : Prop := ∀ z, s z ↔ s (z + v)

namespace PeriodicSet
variable {s : Point → Prop} {v : Point}

theorem periodic (p : PeriodicSet s v) : Function.Periodic s v :=
  fun z => propext (p z).symm

theorem multiple {m n : ℕ} (p : PeriodicSet s (m • v)) (h : m ∣ n) :
    PeriodicSet s (n • v) := by
  obtain ⟨a,rfl⟩ := h
  rw [mul_nsmul]
  exact fun z => iff_of_eq (p.periodic.nsmul a z).symm

/-- An occupied periodic set can be sampled in a single period of columns. -/
theorem slide (p : PeriodicSet s v) (vx : 0 < v.1) {z : Point} (hz : s z) :
    ∃ y, s y ∧ 0 ≤ y.1 ∧ y.1 < v.1.toNat := by
  let t := -(z.1 / v.1)
  refine ⟨z + t • v, (p.periodic.zsmul t z).symm ▸ hz, ?_⟩
  have e : (z + t • v).1 = z.1 % v.1 := by
    rw [Prod.fst_add,Prod.smul_fst,zsmul_eq_mul,Int.cast_id,Int.emod_def]
    unfold t
    ring
  rw [e]
  have lo := Int.emod_nonneg z.1 vx.ne'
  have hi := Int.emod_lt_of_pos z.1 vx
  omega

end PeriodicSet

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

/-- Local preparation rule. The budget B is uniform in the opening
field and the chosen role for a fixed shift P • v. -/
def Prepared (v : Point) : Prop :=
  ∀ P : ℕ, 0 < P → ∃ B : ℕ, ∀ j, PeriodicSet (h.entry j) (P • v) →
    ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ PeriodicSet (h.foot j) (d • v) ∧
      PeriodicSet (h.endsOn j) (d • v)

theorem entry_periodic {j : h.Role} {v : Point}
    (p : ∀ i, h.buys i j → PeriodicSet (h.held i j) v) :
    PeriodicSet (h.entry j) v := by
  intro z
  constructor
  · rintro ⟨i,e,w⟩
    exact ⟨i,e,(p i e z).mp w⟩
  · rintro ⟨i,e,w⟩
    exact ⟨i,e,(p i e z).mpr w⟩

theorem held_periodic {i j : h.Role} {v : Point}
    (q : PeriodicSet (h.endsOn i) v)
    (p : ∀ b, h.buys i b → b < j → PeriodicSet (h.foot b) v) :
    PeriodicSet (h.held i j) v := by
  intro z
  rw [h.held_iff, h.held_iff, q z]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · exact fun a b e lt use => a b e lt ((p b e lt z).mpr use)
  · exact fun a b e lt use => a b e lt ((p b e lt z).mp use)

/-- The bound on input residues rules out a large output unless a
strictly earlier receiver itself has a large input. -/
private theorem earlier_receiver {v : Point} (prep : h.Prepared v) (P : ℕ) :
    ∃ B : ℕ, ∀ i j, h.buys i j →
      (∀ a, h.buys a i → PeriodicSet (h.held a i) (P.factorial • v)) →
      ¬ PeriodicSet (h.held i j) (B.factorial • v) →
      ∃ b, h.buys i b ∧ b < j ∧ ∃ a, h.buys a b ∧
        ¬ PeriodicSet (h.held a b) (P.factorial • v) := by
  obtain ⟨B,f⟩ := prep P.factorial (Nat.factorial_pos _)
  have ready (j : h.Role)
      (ok : ∀ a, h.buys a j → PeriodicSet (h.held a j) (P.factorial • v)) :
      PeriodicSet (h.foot j) (B.factorial • v) ∧ PeriodicSet (h.endsOn j) (B.factorial • v) := by
    obtain ⟨d,x,y,u,w⟩ := f j (h.entry_periodic ok)
    exact ⟨u.multiple (Nat.dvd_factorial x y), w.multiple (Nat.dvd_factorial x y)⟩
  refine ⟨B,?_⟩
  intro i j _ inputs big
  by_contra! no
  exact big (h.held_periodic (ready i inputs).2 (fun b e lt => (ready b (no b e lt)).1))

/-- Every nested list of low-cost edges fits the simultaneous line budget.
The versions under consideration may eventually be paid beyond the list. -/
private theorem shields {v : Point} (vx : 0 < v.1) (P : ℕ) :
    ∃ N : ℕ, ∀ (n : ℕ) (a b : Fin n → h.Role), StrictMono a → Antitone b →
      (∀ t, h.buys (a t) (b t) ∧ PeriodicSet (h.held (a t) (b t)) (P.factorial • v)) →
      n ≤ N := by
  have pos : 0 < (P.factorial • v).1 := by
    rw [Prod.smul_fst,nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos P) vx
  refine ⟨cap R k 2 D L * (P.factorial • v).1.toNat,?_⟩
  intro n a b ma mb pairs
  apply h.held_bound a b ma.injective
  · intro i j
    rcases le_total i j with l|l
    · exact lt_of_le_of_lt (ma.monotone l) (h.buys_lt (pairs j).1)
    · exact (h.buys_lt (pairs i).1).trans_le (mb l)
  · intro i
    obtain ⟨⟨z,e⟩,p⟩ := pairs i
    exact p.slide pos (z:=z) ⟨b i,le_rfl,e⟩

/-- Assign the rank of a genuine writing vertex to each nonempty family. -/
theorem buys_priority (p : h.Priority) :
    ∃ q : h.Role → h.Role → ℕ, (∀ a b, h.buys a b → q a b < k) ∧
      ∀ a b u v, h.buys a b → h.buys u v → a ≤ u → u ≤ b → b ≤ v →
        (a < u ∨ b < v) → q a b < q u v := by
  classical
  have ex (a b : h.Role) : ∃ j, h.buys a b →
      j < k ∧ ∃ w, h.role w = a ∧ h.role (w*star) = b ∧ x (w,.rank j) = true := by
    by_cases e : h.buys a b
    · obtain ⟨_,_,w,l,r,_⟩ := e
      obtain ⟨j,lt,rank⟩ := h.rank_exists w
      exact ⟨j,fun _ => ⟨lt,w,l,r,rank⟩⟩
    · exact ⟨0,fun e' => (e e').elim⟩
  choose q spec using ex
  refine ⟨q,fun a b e => (spec a b e).1,?_⟩
  intro a b u v e g au ub bv strict
  obtain ⟨i,ri,si,rank⟩ := (spec a b e).2
  obtain ⟨j,rj,sj,rank'⟩ := (spec u v g).2
  apply p i j _ _ rank rank' <;> simp only [ri,si,rj,sj]
  · exact au
  · exact ub
  · exact bv
  · exact h.buys_lt e
  · exact h.buys_lt g
  · exact strict

/-- At any fixed rank depth, a single shift works for all unspent residues. -/
theorem residues_bounded (p : h.Priority) {v : Point} (vx : 0 < v.1)
    (prep : h.Prepared v) : ∃ P : ℕ, 0 < P ∧
      ∀ i j, h.buys i j → PeriodicSet (h.held i j) (P • v) := by
  obtain ⟨q,r,priority⟩ := h.buys_priority p
  let system : K4.Descent h.Role k := {
    edge := h.buys
    rank := q
    small := fun i j B => PeriodicSet (h.held i j) (B.factorial • v)
    earlier := fun e => h.buys_lt e
    ranks := fun e => r _ _ e
    priority := fun e f => priority _ _ _ _ e f
    enlarge := fun l per => per.multiple (Nat.factorial_dvd_factorial l)
    prepared := fun B _ => h.earlier_receiver prep B
    shields := fun P _ => h.shields vx P }
  obtain ⟨P,_,f⟩ := system.bounded
  exact ⟨P.factorial,Nat.factorial_pos _,f⟩

/-- A finite window cannot sample a coinitial collection of donors whose
surviving writes straddle the root. The receiver may depend on the donor. -/
theorem held_window_obstruction (M : ℕ)
    (unbounded : ∀ a : h.Role, ∃ i j, i < a ∧ i < h.role 1 ∧ h.role 1 < j ∧
      ∃ z, h.held i j z ∧ 0 ≤ z.1 ∧ z.1 < M) : False := by
  choose f g hf using unbounded
  let s : ℕ → h.Role := Nat.rec (h.role 1) (fun _ a => f a)
  have dec : StrictAnti s := strictAnti_nat_of_succ_lt (fun i => (hf (s i)).1)
  have bad := h.held_bound (n:=cap R k 2 D L * M + 1) (M:=M)
    (fun i => s (i.val+1)) (fun i => g (s i))
    (fun _ _ e => Fin.ext (Nat.succ.inj (dec.injective e)))
    (fun i j => (hf (s i)).2.1.trans (hf (s j)).2.2.1)
    (fun i => (hf (s i)).2.2.2)
  exact Nat.not_succ_le_self _ bad

/-- Fixed-rank stationary replay with a uniform local preparation rule
is impossible. The dependence on preparation is explicit. -/
theorem residue_impossible [LocallyFiniteOrder h.Role] (p : h.Priority)
    (esc : Escapes x) (recurs : Recurs x) {v : Point} (vx : 0 < v.1)
    (prep : h.Prepared v) : False := by
  obtain ⟨P,hP,f⟩ := h.residues_bounded p vx prep
  have shift : 0 < (P • v).1 := by
    rw [Prod.smul_fst,nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast hP) vx
  have edge (w : Word) (ne : h.role w ≠ h.role (w*star)) (N : ℕ) :
      ∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star) := by
    obtain ⟨j,_,a⟩ := h.rank_exists w
    obtain ⟨i,b,c,_⟩ := (h.repeat_rank recurs w ne j a N).1
    exact ⟨i,b,c⟩
  obtain ⟨b,hb,fq⟩ := h.common_sign esc h.marks edge
  apply h.held_window_obstruction (P • v).1.toNat
  intro a
  obtain ⟨w,l,r,_⟩ := h.outer_zero p (by omega : b ≠ 0) fq (min a (h.role 1)) (h.role 1) 0
  have earlier := l.trans_le (min_le_right _ _)
  have e : h.payment (h.role w) (h.role (w*star)) (pos x w) :=
    ⟨earlier.trans r,w,rfl,rfl,rfl⟩
  exact ⟨_,_,l.trans_le (min_le_left _ _),earlier,r,
    (f _ _ ⟨_,e⟩).slide shift (z:=pos x w) ⟨_,le_rfl,e⟩⟩

end Langton.F63.B92.Replay
