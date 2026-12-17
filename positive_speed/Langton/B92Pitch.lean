import Langton.B92Blocks

/-! Integer arithmetic of signed periods. Each coordinate tends in its
own drift direction as the calendar tends forward. A single coordinate
far enough in that direction also forces an arbitrarily late date. -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

namespace Motion
variable (U : Motion)

theorem translated (t n : ℤ) :
    U.path (t+n*U.P) = U.path t + (n*U.drift.1,n*U.drift.2) ∧
    U.letter (t+n*U.P) = U.letter t := by
  induction n using Int.induction_on with
  | hz => simp
  | hp n ih =>
    rw [add_mul,one_mul,← add_assoc,U.moves,U.period,ih.1,ih.2]
    simp only [and_true,Prod.mk_add_mk,Prod.ext_iff,Prod.fst_add,Prod.snd_add,add_mul]
    constructor <;> ring
  | hn n ih =>
    have e : t + (-(n:ℤ)-1)*U.P + U.P = t + (-(n:ℤ))*U.P := by ring
    rw [← e,U.moves,U.period] at ih
    apply And.intro _ ih.2
    rw [eq_sub_iff_add_eq.mpr ih.1]
    simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    constructor <;> ring

theorem shift_terminal (t n : ℤ) (ht : U.Terminal t) :
    U.Terminal (t+n*U.P) := by
  refine ⟨by rw [(U.translated t n).2];exact ht.1,?_⟩
  intro v gt eq
  apply ht.2 (v-n*U.P) (by omega)
  rw [← sub_add_cancel v (n*U.P),(U.translated _ n).1,(U.translated _ n).1] at eq
  exact add_right_cancel eq

def score (c : Bool) (p : Point) := axis c p * axis c U.drift

theorem score_add (c : Bool) (p q : Point) :
    U.score c (p+q) = U.score c p + U.score c q := by
  cases c <;> simp [score,axis,add_mul]

theorem score_shift (c : Bool) (p : Point) (t n : ℤ) :
    U.score c (p+U.path (t+n*U.P)) =
    U.score c (p+U.path t) + n*(axis c U.drift)^2 := by
  rw [(U.translated t n).1]
  cases c <;> simp [score,axis] <;> ring

private theorem div_form (z : ℤ) :
    ∃ r : Fin U.P, z = (r.val:ℤ) + z / U.P * U.P := by
  have lt : 0 < (U.P:ℤ) := by exact_mod_cast U.positive
  have a := Int.emod_nonneg z lt.ne'
  have b := Int.emod_lt_of_pos z lt
  exact ⟨⟨(z%U.P).toNat,by omega⟩,by
    simp only [Int.toNat_of_nonneg a];rw [mul_comm (z/U.P),Int.emod_add_ediv]⟩

theorem goes (p : Point) (c : Bool) (B : ℤ) :
    ∀ᶠ z : ℤ in atTop, B < U.score c (p+U.path z) := by
  have lt : 0 < (U.P:ℤ) := by exact_mod_cast U.positive
  have sq : 1 ≤ (axis c U.drift)^2 := by
    have a := sq_pos_of_ne_zero (U.tilted c)
    omega
  have aux (r : Fin U.P) : ∀ᶠ z : ℤ in atTop,
      z = r.val + z / U.P * U.P → B < U.score c (p+U.path z) := by
    let f := U.score c (p+U.path r.val)
    let b := max 0 (B-f+1)
    filter_upwards [eventually_ge_atTop (b*U.P)] with z hz e
    have az : b ≤ z / U.P := (Int.le_ediv_iff_mul_le lt).mpr hz
    have m := le_mul_of_one_le_right (show 0 ≤ z/U.P by omega) sq
    have d := U.score_shift c p r.val (z/U.P)
    rw [← e] at d
    dsimp [b,f] at az
    omega
  filter_upwards [eventually_all.mpr aux] with z hz
  obtain ⟨r,e⟩ := U.div_form z
  exact hz r e

theorem late (p : Point) (c : Bool) (T : ℤ) :
    ∃ K : ℤ, ∀ z, K < U.score c (p+U.path z) → T < z := by
  have lt : 0 < (U.P:ℤ) := by exact_mod_cast U.positive
  let f (r : Fin U.P) := (U.score c (p+U.path r.val)).natAbs
  refine ⟨(univ.sup f : ℕ) + (T/U.P)*(axis c U.drift)^2,?_⟩
  intro z hz
  by_contra! below
  obtain ⟨r,e⟩ := U.div_form z
  have ineq := mul_le_mul_of_nonneg_right (Int.ediv_le_ediv lt below)
    (sq_nonneg (axis c U.drift))
  have a := U.score_shift c p r.val (z/U.P)
  rw [← e] at a
  have bd : (U.score c (p+U.path r.val)).natAbs ≤ univ.sup f :=
    le_sup (f:=f) (mem_univ r)
  omega

end Motion
end
end Langton.F63.B92
