import Langton.B92Layer

/-! # B92 §4. Choosing the finite frame

Thin the layers by the two signed phases and the two ranks in every
block. The copies may be shifted by different whole periods on the row
axis. Those shifts preserve phase, and their registration determines the
coincident or separated alternative for the entire pattern.
-/

namespace Langton.F63.B92.Replay.Blocks
open Finset

variable {R k D L m M : ℕ} {A : ℕ → Recording R k D L} {x : Film}
variable {U : Motion} {h : Replay A x} (B : h.Blocks m M U)

private theorem monochrome {α : Type} [Finite α] (f : ℕ → α) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i a, f (u i) = f (u a) := by
  obtain ⟨v,inf⟩ := Finite.exists_infinite_fiber f
  obtain ⟨u,mono,all⟩ := Nat.exists_strictMono_subsequence (P := fun n => f n = v) (by
    intro N
    obtain ⟨n,hn,lt⟩ := (Set.infinite_coe_iff.mp inf).exists_gt N
    exact ⟨n,lt,hn⟩)
  exact ⟨u,mono,fun i a => (all i).trans (all a).symm⟩

private theorem via_axis (p q : Point) (c : Bool) :
    (axis c p - axis c q).natAbs ≤ sep p q := by
  cases c
  · exact le_max_right _ _
  · exact le_max_left _ _

private theorem scaled {a b : ℤ} (far : M < (a-b).natAbs) (v u : ℤ) (ne : u ≠ 0) :
    M < ((v+a*u)-(v+b*u)).natAbs := by
  rw [add_sub_add_left_eq_sub,← sub_mul,Int.natAbs_mul]
  exact far.trans_le (Nat.le_mul_of_pos_right _ (by omega))

private theorem parallel (l : B.Layer) (j k : Fin m)
    (far : M < (B.g j - B.g k).natAbs) (c : Bool) :
    M < sep (B.point l.t j c) (B.point l.t k c) := by
  cases c
  · rw [B.point_false,B.point_false]
    apply lt_of_lt_of_le _ (via_axis _ _ true)
    exact scaled (a := -B.g j) (b := -B.g k) (by omega) _ _ (U.tilted true)
  · rw [B.point_true,B.point_true]
    apply lt_of_lt_of_le _ (via_axis _ _ false)
    exact scaled far _ _ (U.tilted false)

private theorem transverse (l : B.Layer) (j k : Fin m) (c d : Bool) (ne : c ≠ d) :
    M < sep (B.point l.t j c) (B.point l.t k d) := by
  have far := l.far j c
  have flip : (!c) = d := by cases c <;> cases d <;> simp_all
  rw [flip,← l.aligned k d] at far
  exact far.trans_le (via_axis _ _ d)

private theorem layer_layout (f : Fin m → B.Layer)
    (step : ∀ i a, i < a → B.Advances (f i) (f a))
    (ph : ∀ c i a, Int.ModEq U.P ((f i).t c) ((f a).t c)) :
    Layout m M U (fun i => pos x (f i).w) (fun j => pos x (B.s j))
      (fun j c i => B.date (f i).t j c) := by
  have diff {i a : Fin m} (ne : i ≠ a) (u v) :
      M < sep (B.site (f i) u) (B.site (f a) v) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · change M < sup _ _
      rw [sup_symm]
      exact ((step i a lt).move u v true).1.trans_le (via_axis _ _ true)
    · exact ((step a i gt).move v u true).1.trans_le (via_axis _ _ true)
  refine ⟨fun i a lt => (step i a lt).move none none,fun j c i => (f i).aligned j c,
    ?_,?_,?_,fun j c d i a lt => (step i a lt).later j c d,fun j c i => B.terminal (f i) j c,?_⟩
  · intro j c i a
    by_cases eq : i = a
    · subst a
      exact ((f i).far j c).trans_le (via_axis _ _ (!c))
    · exact diff eq (some (j,c)) none
  · intro j c i d a ne
    by_cases eq : i = a
    · subst a
      exact B.transverse (f i) j j c d (fun e => ne (by rw [e]))
    · exact diff eq (some (j,c)) (some (j,d))
  · rcases B.spread with same|apart
    · left
      intro j k c i
      change B.point (f i).t j c = B.point (f i).t k c
      cases c <;> simp only [B.point_false,B.point_true,same]
    · right
      intro j k ne c i d a
      by_cases eq : i = a
      · subst a
        by_cases cd : c = d
        · subst d
          exact B.parallel (f i) j k (apart j k ne) c
        · exact B.transverse (f i) j k c d cd
      · exact diff eq (some (j,c)) (some (k,d))
  · intro j k c i a
    cases c
    · simp only [date,Bool.false_eq_true,ite_false,Int.ModEq,Int.add_mul_emod_self]
      exact ph false i a
    · exact ph true i a

/-- One color supplies all phases and ranks simultaneously. -/
theorem frame (f : ℕ → B.Layer) (step : ∀ i j, i < j → B.Advances (f i) (f j)) :
    ∃ O q, h.Frame M U O B.s q := by
  classical
  have rank (n : ℕ) (j : Fin m) (c : Bool) :
      ∃ r : Fin k, x (B.s j*tick^(B.date (f n).t j c),.rank r.val) = true := by
    obtain ⟨r,lt,a⟩ := h.rank_exists (B.s j*tick^(B.date (f n).t j c))
    exact ⟨⟨r,lt⟩,a⟩
  choose r hr using rank
  have posP : 0 < (U.P:ℤ) := by exact_mod_cast U.positive
  let phase (z : ℤ) : Fin U.P := ⟨(z%U.P).toNat,by
    have := Int.emod_lt_of_pos z posP
    omega⟩
  let color (n : ℕ) := (fun c => phase ((f n).t c),r n)
  obtain ⟨u,mono,all⟩ := monochrome color
  let g (i : Fin m) := f (u i)
  have advance (i a : Fin m) (lt : i < a) : B.Advances (g i) (g a) :=
    step _ _ (mono lt)
  have ph (c) (i a : Fin m) : Int.ModEq U.P ((g i).t c) ((g a).t c) := by
    have e := congrArg (fun v => (v.1 c).val) (all i a)
    change (((g i).t c)%U.P).toNat = (((g a).t c)%U.P).toNat at e
    have lo := Int.emod_nonneg ((g i).t c) posP.ne'
    have hi := Int.emod_nonneg ((g a).t c) posP.ne'
    unfold Int.ModEq
    omega
  refine ⟨fun i => (g i).w,fun j c i => B.date (g i).t j c,
    B.layer_layout g advance ph,B.copies,fun i a lt => (advance i a lt).outer,?_,?_,?_,?_,?_⟩
  · intro i
    exact ((g i).left.trans_le B.le).trans (g i).right
  · intro a j c i
    exact ⟨(g a).left.trans_le (B.left j),(B.right j _ (h.zrole _ _)).trans_lt (g a).right⟩
  · intro j c i
    exact (h.terminal_iff (B.pure j) (B.copies j) _).mp (B.terminal (g i) j c)
  · intro j k lt c i
    exact B.separate j k lt _ (h.zrole _ _)
  · intro j c
    refine ⟨(r (u 0) j c).val,?_⟩
    intro i
    have e : r (u 0) = r (u i) := congrArg Prod.snd (all 0 i)
    rw [e]
    exact hr (u i) j c

end Langton.F63.B92.Replay.Blocks
