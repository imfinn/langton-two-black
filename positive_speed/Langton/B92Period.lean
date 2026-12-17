import Langton.B92Grid
import Langton.B92SourceFinite

/-! # The source palette consists of actual translations

The stipulated period need not be minimal. Equality of phases for this
period implies equality for the primitive signed period. -/
namespace Langton.F63.B92
namespace Motion
open Function

variable (U : Motion)

private def nextLetter (f : ℤ → Dir × Bool) := fun t => f (t+1)

private theorem iterate_next (f : ℤ → Dir × Bool) (n : ℕ) (t : ℤ) :
    (nextLetter^[n] f) t = f (t+n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',nextLetter,ih]
    congr 1
    omega

noncomputable def primitive := Function.minimalPeriod nextLetter U.letter

theorem periodic_iff (p : ℕ) : Function.IsPeriodicPt nextLetter p U.letter ↔
    ∀ t : ℤ, U.letter (t+p) = U.letter t := by
  change nextLetter^[p] U.letter = U.letter ↔ _
  rw [funext_iff]
  simp only [iterate_next]

theorem primitive_spec :
    0 < U.primitive ∧ (∀ z, U.letter (z+U.primitive) = U.letter z) ∧
    ∀ p : ℕ, (∀ z, U.letter (z+p) = U.letter z) → U.primitive ∣ p := by
  have per := (U.periodic_iff U.P).mpr U.period
  exact ⟨per.minimalPeriod_pos U.positive,
    (U.periodic_iff _).mp (Function.isPeriodicPt_minimalPeriod _ _),
    fun _ e => ((U.periodic_iff _).mpr e).minimalPeriod_dvd⟩

theorem primitive_dvd : U.primitive ∣ U.P :=
  U.primitive_spec.2.2 U.P U.period

/-- Recover the spatial part of the infinite motion in the existing
Langton model from any phase on the two-sided signed lift. -/
theorem realized (z : ℤ) :
    ∃ c : State, FiniteInk c ∧ c.pos = 0 ∧ TranslatesFrom c U.P U.drift ∧
      ∀ n : ℕ, (run c n).pos = U.path (z+n) - U.path z ∧
        ((run c n).dir, read c n) = U.letter (z+n) := by
  obtain ⟨c,fin,zero,word⟩ := U.native z
  have positions (n : ℕ) : (run c n).pos = U.path (z+n) - U.path z := by
    induction n with
    | zero => simp [run,zero]
    | succ n ih =>
      have eq : (run c (n+1)).pos = (run c n).pos + vec (run c (n+1)).dir := rfl
      have dir := congrArg Prod.fst (word (n+1))
      dsimp only at dir
      rw [eq,ih,dir,Nat.cast_succ,← add_assoc,U.step]
      abel
  refine ⟨c,fin,zero,?_,fun n => ⟨positions n,word n⟩⟩
  have e : relPos c U.P = U.drift := by
    rw [relPos,positions,U.moves,zero]; abel
  rw [← e]
  apply translates_of_letter c U.positive
  intro n
  rw [Langton.F63.B92.letter,Langton.F63.B92.letter,word,word,Nat.cast_add,add_comm (U.P:ℤ),← add_assoc,U.period]

end Motion

theorem Layout.primitive_phase {m d : ℕ} {U : Motion} {o B : Fin m → Point} {q : Slots m}
    (g : Layout m d U o B q) (j l : Fin m) (c : Bool) (i a : Fin m) :
    Int.ModEq (U.primitive : ℤ) (q j c i) (q l c a) := by
  have dvd : (U.primitive : ℤ) ∣ U.P := by exact_mod_cast U.primitive_dvd
  exact Int.modEq_iff_dvd.mpr (dvd.trans (Int.modEq_iff_dvd.mp (g.phase j l c i a)))

end Langton.F63.B92
