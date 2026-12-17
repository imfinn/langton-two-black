import Langton.F63Termination
import Langton.F63Seal

/-! A finite test for a complete path. Every proposed write and erasure is
    taken from the actual T dates. No infinite endpoint is enumerated. -/

namespace Langton.F63
open Finset

abbrev Slots (T k : ℕ) := Fin (k+1) → Fin T × Fin T

def pointOf (s : State) {T : ℕ} (a : Fin T × Fin T) : V :=
  ⟨(run s a.1.val).pos, a.1.val+1, a.2.val+1⟩

def pairTest (s : State) {T : ℕ} (a : Fin T × Fin T) : Bool :=
  decide (a.1 < a.2 ∧ read s a.1.val = false ∧ read s a.2.val = true ∧
    (run s a.2.val).pos = (run s a.1.val).pos ∧
    ∀ i : Fin T, a.1 < i → i < a.2 → (run s i.val).pos ≠ (run s a.1.val).pos)

def edgeTest (R : ℕ) (I J : V) : Bool :=
  decide (I.w < J.w ∧ J.w < I.r ∧ I.r < J.r ∧ R < sup I.site J.site)

def checkPath (s : State) (T R k : ℕ) : Bool :=
  decide (∃ f : Slots T k, (∀ i, pairTest s (f i) = true) ∧
    ∀ i : Fin k, edgeTest R (pointOf s (f i.castSucc)) (pointOf s (f i.succ)) = true)

theorem pairTest_iff (c : State) {T : ℕ} (a : Fin T × Fin T) :
    pairTest c a = true ↔ Genuine c T (pointOf c a) := by
  unfold pairTest pointOf Genuine
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨lt,w,r,pos,gap⟩
    refine ⟨_,_,rfl,rfl,lt,a.2.isLt,rfl,w,pos,r,?_⟩
    intro t l u
    exact gap ⟨t,u.trans a.2.isLt⟩ l u
  · rintro ⟨x,y,h,g,l,_,_,w,p,r,u⟩
    simp only [Nat.succ.injEq] at h g
    subst x;subst y
    exact ⟨l,w,r,p,fun j => u j.val⟩

theorem checkPath_iff (s : State) (T R k : ℕ) :
    checkPath s T R k = true ↔ ∃ f, CompletedPath s T R k f := by
  unfold checkPath
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨f,p,e⟩
    let g (i : ℕ) := pointOf s (f ⟨min i k, by omega⟩)
    refine ⟨g,?_,?_⟩
    · exact fun i _ => (pairTest_iff _ _).mp (p _)
    · intro i hi
      have x := of_decide_eq_true (e ⟨i,hi⟩)
      unfold g
      simp only [min_eq_left hi.le,min_eq_left (show i+1 ≤ k from hi)]
      exact x
  · rintro ⟨f,p,e⟩
    have extract (i : Fin (k+1)) : ∃ a : Fin T × Fin T, pointOf s a = f i.val := by
      obtain ⟨w,r,iw,ir,lt,rt,pos,_⟩ := p i.val (Nat.le_of_lt_succ i.isLt)
      refine ⟨(⟨w,lt.trans rt⟩,⟨r,rt⟩),?_⟩
      unfold pointOf
      rw [show (⟨w,lt.trans rt⟩ : Fin T).val = w from rfl, pos,← iw]
      exact (show ∀ v : V, (⟨v.site,v.w,r+1⟩ : V) = v ↔ v.r = r+1
        from by rintro ⟨_,_,_⟩;simp [eq_comm]) _ |>.mpr ir
    choose a ha using extract
    refine ⟨a,?_,?_⟩
    · intro i
      rw [pairTest_iff,ha]
      exact p _ (Nat.le_of_lt_succ i.isLt)
    · intro i
      rw [ha,ha]
      exact decide_eq_true (e i.val i.isLt)

/-- The two stopping events suffice. Returns are bounded by the observed
    pattern length, or by the no-more-returns horizon of an exact seal. -/
def success (s : State) (d R k n : ℕ) : Bool :=
  checkPath s n R k ||
    decide (∃ t P : Fin (n+1), checkSeal (run s t.val) P.val (d+t.val) = true)

theorem terminates (s : State) (d R k : ℕ) (hf : FiniteInk s) (hd : Enclosed s d) :
    ∃ n, success s d R k n = true := by
  rcases translation_or_chain s hf R k with tr|⟨T,f,hf⟩
  · obtain ⟨t,P,h⟩ := (eventual_iff_seal _ d hd).mp tr
    refine ⟨t+P,?_⟩
    rw [success,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inr ⟨⟨t,by omega⟩,⟨P,by omega⟩,h⟩
  · exact ⟨T,by rw [success,(checkPath_iff _ _ _ _).mpr ⟨f,hf⟩];rfl⟩

theorem enclosed_launch (d : ℕ) (m : Mask d) : Enclosed (launch d m) d := by
  intro p h
  simp only [launch] at h ⊢
  split at h
  · next mem =>
      simp only [box,mem_product,mem_Icc] at mem
      simp only [sup,Prod.fst_zero,Prod.snd_zero]
      omega
  · contradiction

theorem finite_launch (d : ℕ) (m : Mask d) : FiniteInk (launch d m) := by
  apply (box d).finite_toSet.subset
  intro p h
  by_contra no
  have : p ∉ box d := no
  change (launch d m).board p = true at h
  simp [launch,this] at h

def stoppingTime (d R k : ℕ) (m : Mask d) : ℕ :=
  Nat.find (terminates (launch d m) d R k (finite_launch d m) (enclosed_launch d m))

def horizon (n : ℕ) := n + (n+n+1)*n

def raceClock (R k d : ℕ) := Finset.univ.sup fun m : Mask d => horizon (stoppingTime d R k m)

end Langton.F63
