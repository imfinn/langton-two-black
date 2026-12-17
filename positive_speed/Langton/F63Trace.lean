import Langton.Core

/-! # F63. Observable paint in a prefix of an ordinary orbit

Use the initial state at the left edge of the recording. Calls are indexed
0,...,T-1 and cuts are 0,...,T. Encode a real endpoint t by t+1, the
missing writer by 0 and the missing eraser by T+1. A vertex is live at
the half-open range of cuts [w,r), i.e. strictly after its write through
its erasing pre-read cut inclusive. -/

namespace Langton.F63
open Finset

structure V where
  site : Point
  w : ℕ
  r : ℕ
  deriving DecidableEq

def Live (I : V) (t : ℕ) := I.w ≤ t ∧ t < I.r
def EndAt (I : V) (t : ℕ) := I.w = t+1 ∨ I.r = t+1
def Full (T : ℕ) (I : V) := 0 < I.w ∧ I.r ≤ T
def Short (T b : ℕ) (I : V) := Full T I ∧ I.r ≤ I.w + b

structure Valid (c : State) (T : ℕ) (I : V) : Prop where
  order : I.w < I.r
  limit : I.r ≤ T+1
  seen : 0 < I.w ∨ I.r ≤ T
  writer : ∀ i, I.w = i+1 → (run c i).pos = I.site ∧ read c i = false
  eraser : ∀ i, I.r = i+1 → i < T → (run c i).pos = I.site ∧ read c i = true
  unused : ∀ t, I.w ≤ t → t+1 < I.r → (run c t).pos ≠ I.site
  painted : ∀ t, Live I t → (run c t).board I.site = true

def Genuine (c : State) (T : ℕ) (I : V) :=
  ∃ w r : ℕ, I.w = w+1 ∧ I.r = r+1 ∧ w < r ∧ r < T ∧
    (run c w).pos = I.site ∧ read c w = false ∧ (run c r).pos = I.site ∧
    read c r = true ∧ ∀ t, w < t → t < r → (run c t).pos ≠ I.site

variable {c : State} {T t : ℕ} {I J : V}

theorem genuine (v : Valid c T I) (h : Full T I) : Genuine c T I := by
  have := v.order
  unfold Full at h
  have w : I.w = I.w-1+1 := by omega
  have r : I.r = I.r-1+1 := by omega
  obtain ⟨a,b⟩ := v.writer _ w
  obtain ⟨d,e⟩ := v.eraser _ r (by omega)
  exact ⟨_,_,w,r,by omega,by omega,a,b,d,e,fun j l u => v.unused _ (by omega) (by omega)⟩

theorem atCall (v : Valid c T I) (lt : t < T) (e : EndAt I t) :
    (run c t).pos = I.site ∧ (read c t = false → I.w = t+1) ∧
    (read c t = true → I.r = t+1) := by
  rcases e with e|e
  · obtain ⟨a,b⟩ := v.writer t e
    exact ⟨a,fun _ => e,by simp [b]⟩
  · obtain ⟨a,b⟩ := v.eraser t e lt
    exact ⟨a,by simp [b],fun _ => e⟩

theorem live_unique (v : Valid c T I) (u : Valid c T J)
    (a : Live I t) (b : Live J t) (eq : I.site = J.site) : I = J := by
  unfold Live at a b
  have lw {A B : V} (f : Valid c T A) (g : Valid c T B)
      (e : A.site = B.site) (x : A.w ≤ t) (y : t < B.r) : A.w ≤ B.w := by
    by_contra! bad
    exact g.unused (A.w-1) (by omega) (by omega) ((f.writer _ (by omega)).1.trans e)
  have lr {A B : V} (f : Valid c T A) (g : Valid c T B)
      (e : A.site = B.site) (x : B.w ≤ t) (y : t < A.r) : B.r ≤ A.r := by
    by_contra! bad
    have := g.limit
    exact g.unused (A.r-1) (by omega) (by omega)
      ((f.eraser _ (by omega) (by omega)).1.trans e)
  have we := le_antisymm (lw v u eq a.1 b.2) (lw u v eq.symm b.1 a.2)
  have re := le_antisymm (lr u v eq.symm a.1 b.2) (lr v u eq b.1 a.2)
  cases I; cases J; simp_all only [V.mk.injEq, and_self]

theorem end_unique (v : Valid c T I) (u : Valid c T J)
    (lt : t < T) (a : EndAt I t) (b : EndAt J t) : I = J := by
  obtain ⟨i,l,r⟩ := atCall v lt a
  obtain ⟨j,m,s⟩ := atCall u lt b
  have hi := v.order
  have hj := u.order
  cases e : read c t with
  | false =>
    have := l e
    have := m e
    exact live_unique (t:=t+1) v u (by unfold Live;omega) (by unfold Live;omega) (i.symm.trans j)
  | true =>
    have := r e
    have := s e
    exact live_unique (t:=t) v u (by unfold Live;omega) (by unfold Live;omega) (i.symm.trans j)

private theorem past (c : State) (p : Point) (t : ℕ) (h : (run c t).board p = true) :
    ∃ w ≤ t, (∀ i, w = i+1 → (run c i).pos = p ∧ read c i = false) ∧
    (∀ i, w ≤ i → i < t → (run c i).pos ≠ p) ∧
    ∀ i, w ≤ i → i ≤ t → (run c i).board p = true := by
  induction t with
  | zero => exact ⟨0,le_rfl,by simp,by simp,by simpa using h⟩
  | succ t ih =>
    by_cases a : (run c t).pos = p
    · have col : read c t = false := by
        simp [read,a]
        simpa [run,step,a] using h
      refine ⟨t+1,le_rfl,?_,by intros;omega,?_⟩
      · intro i e
        obtain rfl : t = i := by omega
        exact ⟨a,col⟩
      · intro i l r
        exact (le_antisymm r l).symm ▸ h
    · obtain ⟨w,b,d,e,f⟩ := ih (by simpa [run,step,Ne.symm a] using h)
      refine ⟨w,by omega,d,?_,?_⟩
      · intro i l r
        by_cases z : i = t
        · exact z.symm ▸ a
        · exact e i l (by omega)
      · intro i l r
        by_cases z : i = t+1
        · exact z.symm ▸ h
        · exact f i l (by omega)

private theorem future (c : State) (p : Point) (t T : ℕ)
    (bound : t ≤ T) (h : (run c t).board p = true) :
    ∃ r, t < r ∧ r ≤ T+1 ∧
      (∀ i, r = i+1 → i < T → (run c i).pos = p ∧ read c i = true) ∧
      (∀ i, t ≤ i → i+1 < r → (run c i).pos ≠ p) ∧
      ∀ i, t ≤ i → i < r → (run c i).board p = true := by
  by_cases stop : t = T ∨ (run c t).pos = p
  · refine ⟨t+1,by omega,by omega,?_,by intros;omega,?_⟩
    · intro i eq hi
      obtain rfl : i = t := by omega
      have pos := stop.resolve_left (by omega)
      exact ⟨pos,by simpa [read,pos] using h⟩
    · intro i l r
      obtain rfl : i = t := by omega
      exact h
  · push_neg at stop
    obtain ⟨r,u,v,a,b,d⟩ := future c p (t+1) T (by omega)
      (by simpa [run,step,Ne.symm stop.2] using h)
    refine ⟨r,by omega,v,a,?_,?_⟩
    · intro i l j
      by_cases e : i = t
      · exact e.symm ▸ stop.2
      · exact b i (by omega) j
    · intro i l j
      by_cases e : i = t
      · exact e.symm ▸ h
      · exact d i (by omega) j
termination_by T-t

theorem covered (c : State) {T t : ℕ} (lt : t < T) :
    ∃ I, Valid c T I ∧ EndAt I t := by
  let p := (run c t).pos
  cases e : read c t with
  | false =>
    have col : (run c (t+1)).board p = true := by
      change (run c t).board p = false at e
      simp only [run,step]
      rw [if_pos (show p=(run c t).pos from rfl),e]
      rfl
    obtain ⟨r,l,u,a,b,d⟩ := future c p (t+1) T lt col
    refine ⟨⟨p,t+1,r⟩,⟨l,u,.inl (by simp),?_,a,b,fun j h => d j h.1 h.2⟩,Or.inl rfl⟩
    intro i eq
    change t+1=i+1 at eq
    obtain rfl : i = t := by omega
    exact ⟨rfl,e⟩
  | true =>
    obtain ⟨w,l,a,b,d⟩ := past c p t e
    refine ⟨⟨p,w,t+1⟩,⟨by dsimp;omega,by dsimp;omega,.inr lt,a,?_,?_,?_⟩,Or.inr rfl⟩
    · intro i eq _
      change t+1=i+1 at eq
      obtain rfl : i = t := by omega
      exact ⟨rfl,e⟩
    · exact fun j hj hk => b j hj (Nat.lt_of_succ_lt_succ hk)
    · exact fun j hj => d j hj.1 (Nat.le_of_lt_succ hj.2)

def Sound (c : State) (T : ℕ) (S : Finset V) := ∀ I ∈ S, Valid c T I
def Has (S : Finset V) (t : ℕ) := ∃ I ∈ S, EndAt I t

theorem ledger (c : State) (T : ℕ) :
    ∃ S : Finset V, Sound c T S ∧ ∀ t < T, Has S t := by
  have h (i : Fin T) := covered c i.isLt
  choose f val endpoint using h
  refine ⟨univ.image f,?_,?_⟩
  · intro J hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact val i
  · intro t ht
    exact ⟨_,mem_image_of_mem f (mem_univ (⟨t,ht⟩ : Fin T)),endpoint _⟩

def active (S : Finset V) (t : ℕ) := S.filter (fun I => I.w ≤ t ∧ t < I.r)
def Arrow (R : ℕ) (I J : V) := I.w < J.w ∧ J.w < I.r ∧ I.r < J.r ∧
  R < max (I.site.1-J.site.1).natAbs (I.site.2-J.site.2).natAbs
def Ranked (S : Finset V) (R k : ℕ) (rank : V → ℕ) :=
  (∀ I ∈ S, rank I < k) ∧ ∀ I ∈ S, ∀ J ∈ S, Arrow R I J → rank I < rank J

/-- Paint at a queried site belongs to a seen interval, even when
    its writer or its eraser is missing. The final cut is allowed. -/
theorem queried_live {p : Point} (le : t ≤ T) (black : (run c t).board p = true)
    (seen : ∃ i < T, (run c i).pos = p) :
    ∃ I, Valid c T I ∧ Live I t ∧ I.site = p := by
  obtain ⟨w,l,writer,left,paintL⟩ := past c p t black
  obtain ⟨r,u,v,eraser,right,paintR⟩ := future c p t T le black
  refine ⟨⟨p,w,r⟩,⟨l.trans_lt u,v,?_,writer,eraser,?_,?_⟩,⟨l,u⟩,rfl⟩
  · change 0 < w ∨ r ≤ T
    obtain ⟨i,h,e⟩ := seen
    by_contra! bad
    rcases lt_or_ge i t with a|a
    · exact left i (by omega) a e
    · exact right i a (by omega) e
  · intro i a b
    rcases lt_or_ge i t with h|h
    · exact left i a h
    · exact right i h b
  · intro i hi
    rcases le_total i t with h|h
    · exact paintL i hi.1 h
    · exact paintR i h hi.2

end Langton.F63
