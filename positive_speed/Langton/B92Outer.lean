import Langton.B92Base

/-!
# B92 §3. Sources and enclosing versions

Strict priority implies the existence of a source by descent through
incoming families. For the enclosing versions we use the quadrant
extremum argument on a finite closed set of roles. The threshold may
depend on everything chosen so far.
-/

namespace Langton.F63.B92.Replay
open Quadrant

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

/-- There is no incoming family from a strictly earlier role. -/
def Source (s : h.Role) := ∀ i, h.role i = s → s ≤ h.role (i*star)

/-- Finite height in the common family of quadrants, separately per role. -/
def FiniteQ (b : ℤ) := ∀ r : h.Role, ∀ X Y : ℤ, ∃ H : ℤ, ∀ i, h.role i = r →
  X ≤ (pos x i).1 → Y ≤ b*(pos x i).2 → (pos x i).1+b*(pos x i).2 ≤ H

/-- The full journey through the last receiver lies before the next
source. This condition includes internal payments. -/
def Separate (s : ℕ → h.Role) := ∀ i j : ℕ, i < j →
  s i < s j ∧ ∀ w, h.role w = s i → h.role (w*star) < s j

theorem source_below (p : h.Priority) (t : h.Role) :
    ∃ s ≤ t, h.Source s := by
  by_contra! none
  have incoming (s : h.Role) (le : s ≤ t) :
      ∃ w, h.role w < s ∧ h.role (w*star) = s := by
    have no := none s le
    unfold Source at no
    push_neg at no
    obtain ⟨u,eu,lt⟩ := no
    exact ⟨u*star,lt,(h.double u).trans eu⟩
  have descend (n : ℕ) : ∃ w j, h.role w < h.role (w*star) ∧
      h.role (w*star) ≤ t ∧ x (w,.rank j) = true ∧ j+n < k := by
    induction n with
    | zero =>
      obtain ⟨w,lt,e⟩ := incoming t le_rfl
      obtain ⟨j,jk,rank⟩ := h.rank_exists w
      exact ⟨w,j,lt.trans_eq e.symm,e.le,rank,jk⟩
    | succ n ih =>
      obtain ⟨v,l,lt,le,r,lm⟩ := ih
      obtain ⟨w,before,e⟩ := incoming _ (lt.le.trans le)
      obtain ⟨j,_,s⟩ := h.rank_exists w
      have wlt := before.trans_eq e.symm
      have jl := p w v j l s r before.le e.ge (e.le.trans lt.le) wlt lt (Or.inl before)
      exact ⟨w,j,wlt,e.le.trans (lt.le.trans le),s,by omega⟩
  obtain ⟨_,_,_,_,_,bad⟩ := descend k
  omega

/-- Once sources are cofinal, choose successively past the last buyer. -/
theorem separated_sources (p : h.Priority) (cofinal : ∀ t : h.Role, ∃ s, t < s ∧ h.Source s) :
    ∃ s : ℕ → h.Role, (∀ n, h.Source (s n)) ∧ h.Separate s := by
  have step (a : h.Role) : ∃ b : h.Role, a < b ∧ h.Source b ∧
      ∀ i, h.role i = a → h.role (i*star) < b := by
    obtain ⟨_,r,deg⟩ := h.degree p a
    obtain ⟨b,big,hb⟩ := cofinal (max a r)
    exact ⟨b,(le_max_left _ _).trans_lt big,hb,fun i hi =>
      (deg i hi).2.trans_lt ((le_max_right _ _).trans_lt big)⟩
  choose next hn using step
  obtain ⟨a,_,ha⟩ := cofinal (h.role 1)
  let s : ℕ → h.Role := Nat.rec a (fun _ r => next r)
  have mono : StrictMono s := strictMono_nat_of_lt_succ (fun n => (hn (s n)).1)
  refine ⟨s,?_,fun i j lt => ⟨mono lt,?_⟩⟩
  · rintro (_|n)
    · exact ha
    · exact (hn (s n)).2.1
  · intro w e
    exact ((hn (s i)).2.2 w e).trans_le (mono.monotone lt)

variable [LocallyFiniteOrder h.Role]

/-- Enclose any prescribed range of roles by a completed version of
arbitrarily large height in any occupied quadrant of this family. -/
theorem outer (p : h.Priority) {b : ℤ} (hb : b ≠ 0) (finiteQ : h.FiniteQ b)
    (l r : h.Role) (Y H : ℤ)
    (seed : ∃ i, 0 ≤ (pos x i).1 ∧ Y ≤ b*(pos x i).2) :
    ∃ w, h.role w < l ∧ r < h.role (w*star) ∧ 0 ≤ (pos x w).1 ∧
      Y ≤ b*(pos x w).2 ∧ H < (pos x w).1 + b*(pos x w).2 := by
  classical
  by_contra! no
  let E := fun u v => u < v ∧ (u < l → v ≤ r) ∧
    ∃ i, h.role i = u ∧ h.role (i*star) = v
  have close := h.cover p E (fun _ _ e => ⟨e.1,e.2.2⟩) ⟨l,r,fun _ _ e => e.2.1⟩
  obtain ⟨a,ax,ay⟩ := seed
  have uniform (i : Word) (qi : inside b Y (pos x i)) : height 1 b (pos x i) ≤ H := by
    obtain ⟨s,here,closed⟩ := close (h.role i)
    let S := {j | h.role j ∈ s}
    have stable : h.calls.Closed S := by
      intro j hj
      have prev : h.role (j*tick⁻¹) = h.role j := by simpa using h.prole j 1
      have next : h.role (j*tick) = h.role j := by simpa using h.nrole j 1
      change h.role (j*tick⁻¹) ∈ s ∧ h.role (j*tick) ∈ s
      rw [prev,next]
      exact ⟨hj,hj⟩
    have bounded : ∃ M : ℤ, ∀ j ∈ S, inside b Y (pos x j) → height 1 b (pos x j) ≤ M := by
      choose B hB using (fun t => finiteQ t 0 Y)
      refine ⟨(s.sup (fun t => (B t).natAbs) : ℕ),?_⟩
      intro j hj qj
      have bound := hB (h.role j) j rfl qj.1 qj.2
      have u : (B (h.role j)).natAbs ≤ s.sup (fun t => (B t).natAbs) :=
        Finset.le_sup (f:=fun t => (B t).natAbs) hj
      simp only [height,one_mul]
      omega
    refine Quadrant.bound_above hb stable bounded ?_ i here qi
    intro j hj qj out
    have enc (w : Word) (lt : h.role w < h.role (w*star))
        (cross : ¬ (h.role w ∈ s ↔ h.role (w*star) ∈ s))
        (qw : inside b Y (pos x w)) : height 1 b (pos x w) ≤ H := by
      have miss : ¬ (h.role w < l → h.role (w*star) ≤ r) :=
        fun e => cross (closed _ _ ⟨lt,e,w,rfl,rfl⟩)
      push_neg at miss
      simpa only [height,one_mul] using no w miss.1 miss.2 qw.1 qw.2
    change h.role j ∈ s at hj
    change h.role (j*star) ∉ s at out
    change inside b Y (pos x j) at qj
    change height 1 b (pos x j) ≤ H
    rcases lt_trichotomy (h.role j) (h.role (j*star)) with lt|eq|gt
    · exact enc j lt (fun e => out (e.mp hj)) qj
    · exact (out (eq ▸ hj)).elim
    · have bd := enc (j*star) (by rw [h.double];exact gt)
        (by rw [h.double];exact fun e => out (e.mpr hj)) (by rw [h.mate_pos];exact qj)
      rwa [h.mate_pos] at bd
  have all : h.calls.Closed Set.univ := by simp [Calls.Closed]
  have bad : height 1 b (pos x a) ≤ height 1 b (pos x a)-1 :=
    Quadrant.bound_above hb all (Y:=Y) ⟨H,fun i _ => uniform i⟩
      (B:=height 1 b (pos x a)-1) (by simp) a (Set.mem_univ a) ⟨ax,ay⟩
  omega

theorem outer_zero (p : h.Priority) {b : ℤ} (hb : b ≠ 0) (finiteQ : h.FiniteQ b)
    (l r : h.Role) (H : ℤ) :
    ∃ w, h.role w < l ∧ r < h.role (w*star) ∧ 0 ≤ (pos x w).1 ∧
      0 ≤ b*(pos x w).2 ∧ H < (pos x w).1 + b*(pos x w).2 :=
  h.outer p hb finiteQ l r 0 H ⟨1,by simp [h.pos_one]⟩

end Langton.F63.B92.Replay
