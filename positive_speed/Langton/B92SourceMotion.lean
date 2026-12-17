import Langton.B92Source
import Langton.B92Terminal
import Mathlib.Algebra.Ring.Periodic

/-!
# B92. From a source to a tilted motion in a finite palette

The normalized path follows from its one-step increments in both time
directions. Every horizontal and vertical line is visited on the role,
so neither component of the period displacement can vanish.
-/

namespace Langton.F63.B92
noncomputable section

private theorem paths (f g : ℤ → Point) (zero : f 0 = g 0)
    (diff : ∀ z, f (z+1) - f z = g (z+1) - g z) : f = g := by
  funext z
  induction z using Int.induction_on with
  | hz => exact zero
  | hp n ih =>
    have a := diff n
    rw [ih] at a
    exact sub_left_inj.mp a
  | hn n ih =>
    have a := diff (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at a
    exact sub_right_inj.mp a

private theorem mod_eq {α : Type} {f : ℤ → α} {p : ℕ}
    (period : Function.Periodic f (p : ℤ)) (z : ℤ) : f (z % p) = f z := by
  rw [Int.emod_def,mul_comm]
  simpa using period.sub_int_mul_eq (x:=z) (z / (p:ℤ))

private theorem motion_ext (u v : Motion) (period : u.P = v.P) (lett : u.letter = v.letter) :
    u = v := by
  have path : u.path = v.path := by
    apply paths _ _ (u.origin.trans v.origin.symm)
    intro z
    rw [u.step,v.step,lett,add_sub_cancel_left,add_sub_cancel_left]
  have drift : u.drift = v.drift := by
    have a := u.moves 0
    rw [period,path,v.moves] at a
    exact (add_left_cancel a).symm
  cases u
  cases v
  rw [Motion.mk.injEq]
  exact ⟨period,lett,path,drift⟩

/-- A period and one complete signed word determine the entire motion. -/
theorem finite_palette (q : ℕ) : {U : Motion | U.P ≤ q}.Finite := by
  let code : {U : Motion // U.P ≤ q} → Fin (q+1) × (Fin q → Dir × Bool) :=
    fun U => (⟨U.val.P,Nat.lt_succ_of_le U.property⟩,fun i => U.val.letter i.val)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  rintro ⟨u,hu⟩ ⟨v,hv⟩ same
  have pe : u.P = v.P := congrArg (fun a => a.1.val) same
  apply Subtype.ext
  apply motion_ext u v pe
  funext z
  have hp := u.positive
  have h₁ := Int.emod_nonneg z (show (u.P:ℤ) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos z (show 0 < (u.P:ℤ) by omega)
  let i : Fin q := ⟨(z % u.P).toNat,by omega⟩
  have e : (i.val:ℤ) = z % u.P := Int.toNat_of_nonneg h₁
  have eq : u.letter i.val = v.letter i.val := congrArg (fun a => a.2 i) same
  rw [e,mod_eq (f:=u.letter) u.period,pe,mod_eq (f:=v.letter) v.period] at eq
  exact eq


private theorem periodic_misses (f : ℤ → ℤ) {p : ℕ} (positive : 0 < p)
    (hf : Function.Periodic f (p:ℤ)) : ∃ t, ∀ z, f z ≠ t := by
  obtain ⟨b,hb⟩ := ((Set.finite_Ico (0:ℤ) p).image f).bddAbove
  refine ⟨b+1,fun z => ?_⟩
  have l := Int.emod_nonneg z (show (p:ℤ) ≠ 0 by omega)
  have r := Int.emod_lt_of_pos z (show 0 < (p:ℤ) by omega)
  exact ne_of_lt (lt_of_le_of_lt (hb ⟨z % p,⟨l,r⟩,mod_eq hf z⟩) (by omega))

namespace Replay
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

/-- The motion read on a pure source is native at every integer date.
The line contacts certify both components of its displacement. -/
theorem motion (h : Replay A x) (esc : Escapes x) (w : Word) (s : h.Source (h.role w)) :
    ∃ U : Motion, U.P ≤ Q R k ∧ CopyAt x U w := by
  have src : ∀ v, h.role v = h.role w → h.role v ≤ h.role (v*star) :=
    fun v eq => eq.trans_le (s v eq)
  obtain ⟨p,hp,hq,per⟩ := h.source_period w src
  let f : ℤ → Dir × Bool := fun z => signed x (w*tick^z)
  let g : ℤ → Point := fun z => pos x (w*tick^z) - pos x w
  have zero : g 0 = 0 := by simp [g]
  have step (z : ℤ) : g (z+1) = g z + vec (f (z+1)).1 := by
    simp only [g,f,signed,zpow_add_one,← mul_assoc,h.step_eq (w*tick^z)]
    abel
  have move : (fun z : ℤ => g (z+p)) = fun z => g z + g p := by
    apply paths _ _ (by simp only [zero,zero_add])
    intro z
    rw [add_right_comm z,step (z+p),step z,add_right_comm z,show f (z+1+p) = f (z+1) from per _]
    abel
  have moves (z : ℤ) : g (z+p) = g z + g p := congrFun move z
  have cp (z : ℤ) : pos x (w*tick^z) = pos x w + g z := by simp [g]
  have tilt (col : Bool) : axis col (g p) ≠ 0 := by
    intro bad
    let a := fun z : ℤ => axis col (pos x (w*tick^z))
    have perd : Function.Periodic a (p:ℤ) := by
      intro z
      unfold a
      rw [cp,cp z,moves]
      cases col <;> simp [axis] at bad ⊢ <;> exact bad
    obtain ⟨t,no⟩ := periodic_misses a hp perd
    obtain ⟨v,e,hv,_⟩ := h.touches_axis esc (h.role w) col t
    obtain ⟨z,b,_⟩ := h.at_offset e
    rw [b] at hv
    exact no z hv
  have native (z : ℤ) : ∃ c : State, FiniteInk c ∧ c.pos = 0 ∧
      ∀ n : ℕ, ((run c n).dir,read c n) = f (z+n) := by
    obtain ⟨c,ink,posc,eq⟩ := h.source_run (w*tick^z)
      (fun v e => src v (e.trans (h.zrole w z)))
    exact ⟨c,ink,posc,fun n => by simpa only [f,zpow_add,← mul_assoc] using eq n⟩
  exact ⟨⟨p,hp,f,g,zero,g p,tilt,step,per,moves,native⟩,hq,fun z => ⟨cp z,rfl⟩⟩

end Replay
end
end Langton.F63.B92
