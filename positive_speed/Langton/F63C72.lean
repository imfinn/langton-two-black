import Langton.F63Observable
import Langton.F63Tiles
import Langton.F63Visit
import Langton.F63Groups
import Langton.F63Assembly

/-! # C72. The unconditional two-row traffic bound

No clipping, grouping, alternating-traversal, boundary or opening-paint
hypotheses are needed. The variable q is computed from the actual visits.
The path packing is in versions, so one site may appear at several dates.
-/

namespace Langton.F63.Traffic
open Finset

/-- All genuine pairs at sites in the specified rectangle. -/
noncomputable def pairs (c : State) (T : ℕ) (x y : ℤ) (W : ℕ) : Finset V := by
  classical
  exact (Classical.choose (ledger c T)).filter (fun I => Full T I ∧ InRect x y W I.site)

variable {c : State} {T W R k : ℕ} {x y : ℤ}

theorem mem_pairs {I : V} : I ∈ pairs c T x y W ↔ Genuine c T I ∧ InRect x y W I.site := by
  classical
  obtain ⟨h,all⟩ := Classical.choose_spec (ledger c T)
  rw [pairs,mem_filter,genuine_iff]
  exact ⟨fun ⟨m,f,r⟩ => ⟨⟨h I m,f⟩,r⟩, fun ⟨⟨v,f⟩,r⟩ => ⟨full_ledger h all I v,f,r⟩⟩

/-- Every selected arrow additionally has overlap at least 2R+1. -/
theorem two_rows (c : State) (T : ℕ) (x y : ℤ) (W R k : ℕ) :
    let P := visits c T x y W
    let S := pairs c T x y W
    ∃ M, Packing S R k M ∧ Lag R k S M ∧
      P.card ≤ 2*(k+1)*W + 4*(k+1)*M.card + cost k (2*(R+1))*runCount P T := by
  let n := 2*(R+1)
  have hn : 2 ≤ n := by unfold n;omega
  have cut := visit_cut c x y W n hn (phase_cut c x y W n hn)
  obtain ⟨A,E,U,p,events,extra⟩ := all_visits hn cut T
  obtain ⟨G,d,count,listed,tiles⟩ := group p hn
  have cover (I : V) (vi : Valid c T I) (fi : Full T I)
      (on : ∃ a < G, OnTile d.lists y a I.site) : I ∈ pairs c T x y W := by
    obtain ⟨a,ha,l,r,rows⟩ := on
    obtain ⟨i,hi,eq⟩ := tiles a ha
    have lim := (Nat.mul_le_mul_right n hi).trans (Nat.div_mul_le_self _ _)
    rw [Nat.succ_mul] at lim
    change d.left a ≤ I.site.1 at l
    change I.site.1 < d.left a + n at r
    exact mem_pairs.mpr ⟨genuine vi fi,by omega,by omega,rows⟩
  obtain ⟨z⟩ := d.clean.versions (S:=pairs c T x y W) cover
  exact traffic_bound z k (count.trans (Nat.add_le_add_left events _))
    ((p.count d listed).trans (Nat.add_le_add_left extra _))

/-- C72 equation (1) with the actual maximum over all completed pairs. -/
theorem traffic_max (c : State) (T : ℕ) (x y : ℤ) (W R k : ℕ) :
    let P := visits c T x y W
    let m := packingNumber (pairs c T x y W) R k
    P.card ≤ 2*(k+1)*W + 4*(k+1)*m + ((20*k+32)*(2*(R+1))-6)*runCount P T := by
  obtain ⟨M,p,_,h⟩ := two_rows c T x y W R k
  have le : M.card ≤ packingNumber (pairs c T x y W) R k :=
    Finset.le_sup (f:=Finset.card) (mem_packings.mpr p)
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) _)

/-- The same inequality after omitting a subset of dates. -/
theorem omit_dates (c : State) (T : ℕ) (x y : ℤ) (W R k : ℕ) (O : Finset ℕ) (A : Finset V)
    (retain : ∀ I, Genuine c T I → InRect x y W I.site →
      (∀ t ∈ O, ¬ EndAt I t) → I ∈ A) :
    let P := visits c T x y W
    ∃ N, Packing A R k N ∧ Lag R k A N ∧
      P.card ≤ 2*(k+1)*W + 4*(k+1)*(N.card + (O ∩ P).card) +
        cost k (2*(R+1))*runCount P T := by
  classical
  obtain ⟨M,pack,lag,count⟩ := two_rows c T x y W R k
  have sound : Sound c T (pairs c T x y W) := fun I i => (genuine_iff.mp (mem_pairs.mp i).1).1
  have lost (I : V) (i : I ∈ pairs c T x y W) (n : I ∉ A) :
      ∃ t ∈ O ∩ visits c T x y W, t < T ∧ EndAt I t := by
    obtain ⟨g,r⟩ := mem_pairs.mp i
    obtain ⟨v,_,fin⟩ := genuine_iff.mp g
    have bad := mt (retain I g r) n
    push_neg at bad
    obtain ⟨t,o,e⟩ := bad
    have lt : t < T := by
      have := v.order
      rcases e with a|a <;> omega
    have hit : t ∈ visits c T x y W := by
      unfold visits
      exact mem_filter.mpr ⟨mem_range.mpr lt,(atCall v lt e).1.symm ▸ r⟩
    exact ⟨t,mem_inter.mpr ⟨o,hit⟩,lt,e⟩
  obtain ⟨N,_,pn,ln,le⟩ := discard_calls sound pack lag lost
  exact ⟨N,pn,ln,count.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) _)⟩

theorem exterior_traffic (span : ∀ t < T, x ≤ (run c t).pos.1 ∧ (run c t).pos.1 < x+W)
    (y : ℤ) (R k : ℕ) :
    let S := pairs c T x y W
    ∃ M, Packing S R k M ∧ Lag R k S M ∧
      (visits c T x y W).card ≤ 2*(k+1)*W + 4*(k+1)*M.card +
        cost k (2*(R+1))*(1 + (exterior c T y).card / 2) := by
  obtain ⟨M,p,l,h⟩ := two_rows c T x y W R k
  exact ⟨M,p,l,h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (exterior_bound span)) _)⟩

end Langton.F63.Traffic
