import Langton.B92Choose

/-! # Arbitrarily deep simultaneous grids

After placing an outer layer in role order, repeat its marked configuration
until both reference teeth are later than any prescribed date. The common
tilted motion then takes all teeth and the outside call arbitrarily far
in both coordinate directions. The construction iterates while preserving
the order and spatial margins for all earlier layers.
-/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

namespace Replay.Blocks
variable {M : ℕ} {U : Motion} {h : Replay A x} (B : h.Blocks m M U)


private theorem high_date (l : B.Layer) (T : ℤ) :
    ∃ H : ℤ, ∀ r : B.Layer, H < U.score true (pos x r.w) →
      (∀ c, pos x (B.base*tick^(r.t c)) - pos x r.w =
        pos x (B.base*tick^(l.t c)) - pos x l.w) → ∀ c, T < r.t c := by
  obtain ⟨K,f⟩ := U.late (pos x B.base) true T
  let need (c : Bool) :=
    K + U.score true (pos x l.w) - U.score true (pos x (B.base*tick^(l.t c)))
  refine ⟨max (need true) (need false),?_⟩
  intro r big eq c
  have g := congrArg (U.score true) (sub_eq_sub_iff_add_eq_add.mp (eq c))
  rw [U.score_add,U.score_add] at g
  apply f
  rw [← (B.motion _).1]
  have bound : need c < U.score true (pos x r.w) := by
    cases c <;> omega
  unfold need at bound
  omega

private theorem high_all (hm : 0 < m) (K : ℤ) :
    ∃ T : ℤ, ∀ r : B.Layer, (∀ c, T < r.t c) →
      (∀ j c, K < B.date r.t j c) ∧ (∀ a col, K < U.score col (B.site r a)) := by
  have step (j : Fin m) : ∀ᶠ z : ℤ in atTop, K < z ∧
      ∀ col, K < U.score col (pos x (B.s j) + U.path z) :=
    (eventually_gt_atTop K).and (eventually_all.mpr fun col => U.goes _ col K)
  obtain ⟨N,above⟩ := eventually_atTop.mp (eventually_all.mpr step)
  let size (j : Fin m) := ((-B.g j) * (U.P:ℤ)).natAbs
  refine ⟨N + univ.sup size,?_⟩
  intro r hl
  have idx (j : Fin m) (c : Bool) : N ≤ B.date r.t j c := by
    have h1 := hl true
    have h2 := hl false
    have bound : ((-B.g j) * (U.P:ℤ)).natAbs ≤ univ.sup size :=
      le_sup (f:=size) (mem_univ j)
    unfold date
    split <;> omega
  refine ⟨fun j c => (above _ (idx j c) j).1,?_⟩
  rintro (_|⟨j,c⟩) col
  · let j : Fin m := ⟨0,hm⟩
    have score := (above _ (idx j col) j).2 col
    change K < U.score col (B.point r.t j col) at score
    rw [Motion.score,r.aligned] at score
    exact score
  · exact (above _ (idx j c) j).2 col

private theorem score_gap (p q : Point) (col : Bool)
    (gap : U.score col p + M * (axis col U.drift).natAbs < U.score col q) :
    M < (axis col q - axis col p).natAbs ∧
    0 < (axis col q - axis col p) * axis col U.drift := by
  have delta : (M:ℤ)*(axis col U.drift).natAbs <
      (axis col q - axis col p) * axis col U.drift := by
    rw [sub_mul]
    unfold Motion.score at gap
    omega
  have pos := lt_of_le_of_lt (show 0 ≤ (M:ℤ)*(axis col U.drift).natAbs by positivity) delta
  refine ⟨?_,pos⟩
  by_contra! le
  have e := Nat.mul_le_mul_right (axis col U.drift).natAbs le
  rw [← Int.natAbs_mul] at e
  have n : ((M*(axis col U.drift).natAbs : ℕ) : ℤ) = (M:ℤ)*(axis col U.drift).natAbs :=
    Nat.cast_mul _ _
  omega

private theorem threshold (l : B.Layer) :
    ∃ K : ℤ, ∀ r : B.Layer, h.role r.w < h.role l.w → h.role (l.w*star) < h.role (r.w*star) →
      (∀ j c, K < B.date r.t j c) → (∀ a col, K < U.score col (B.site r a)) →
      B.Advances l r := by
  let d (j : Fin m × Bool) := (B.date l.t j.1 j.2).natAbs
  let size (i : Option (Fin m × Bool) × Bool) :=
    (U.score i.2 (B.site l i.1) + M * (axis i.2 U.drift).natAbs).natAbs
  refine ⟨max (univ.sup d : ℕ) (univ.sup size : ℕ),?_⟩
  intro r lo hi dates marks
  refine ⟨⟨lo,hi⟩,?_,?_⟩
  · intro j c a
    have u : (B.date l.t j c).natAbs ≤ univ.sup d := le_sup (f:=d) (mem_univ (j,c))
    have := dates j a
    omega
  · intro i a col
    have u : (U.score col (B.site l i) + M * (axis col U.drift).natAbs).natAbs ≤
        univ.sup size := le_sup (f:=size) (mem_univ (i,col))
    have := marks a col
    exact score_gap _ _ _ (by omega)

private theorem trans_axis {a b c u : ℤ} (ab : M < (b-a).natAbs ∧ 0 < (b-a)*u)
    (bc : M < (c-b).natAbs ∧ 0 < (c-b)*u) :
    M < (c-a).natAbs ∧ 0 < (c-a)*u := by
  have f := mul_pos_iff.mp ab.2
  have g := mul_pos_iff.mp bc.2
  exact ⟨by omega,by rw [show c-a = (c-b)+(b-a) by ring,add_mul]; exact add_pos bc.2 ab.2⟩

theorem advances_trans {l r s : B.Layer} (a : B.Advances l r) (b : B.Advances r s) :
    B.Advances l s :=
  ⟨⟨b.outer.1.trans a.outer.1,a.outer.2.trans b.outer.2⟩,
    fun j c d => (a.later j c true).trans (b.later j true d),
    fun i t col => trans_axis (a.move i none col) (b.move none t col)⟩

variable [LocallyFiniteOrder h.Role]

theorem sequence (hm : 0 < m) (p : h.Priority) {b : ℤ} (hb : b = 1 ∨ b = -1)
    (fq : h.FiniteQ b) (esc : Escapes x) (recurs : Returns x) :
    ∃ f : ℕ → B.Layer, ∀ i j, i < j → B.Advances (f i) (f j) := by
  have next (l : B.Layer) : ∃ r : B.Layer, B.Advances l r := by
    obtain ⟨w,a,d⟩ := B.free_layer p hb fq esc (h.role l.w) (h.role (l.w*star))
    obtain ⟨K,test⟩ := B.threshold l
    obtain ⟨T,ready⟩ := B.high_all hm K
    obtain ⟨H,late⟩ := B.high_date w T
    obtain ⟨r,e,g,t,u⟩ := B.repeat_layer esc recurs w H
    obtain ⟨dates,marks⟩ := ready r (late r t u)
    exact ⟨r,test r (by rwa [e]) (by rwa [g]) dates marks⟩
  choose step inc using next
  obtain ⟨first,_,_⟩ := B.free_layer p hb fq esc B.low B.high
  let f : ℕ → B.Layer := fun n => step^[n] first
  have succ (n : ℕ) : B.Advances (f n) (f (n+1)) := by
    unfold f
    rw [Function.iterate_succ_apply']
    exact inc _
  refine ⟨f,?_⟩
  intro i j lt
  induction j,lt using Nat.le_induction with
  | base => exact succ _
  | succ n _ ih => exact B.advances_trans ih (succ n)

end Replay.Blocks
end
end Langton.F63.B92
