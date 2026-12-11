import Langton.CriticalTable
import Langton.DiagonalPairSum

/-!
# The two-rate price at one physical step

Convert the integer coefficient tests into inequalities at the
algebraic base and the slower rational base. A turn multiplies the two
weights by their respective bases or reciprocals. Subtracting the paint
term gives exactly the two surpluses used in the certificate.
-/

namespace Langton.Diagonal.Critical

noncomputable def head (a b : ℤ) (N : ℕ) (s : State) (x : Cost) : ℝ :=
  wt alpha a b N s.pos * x.val + wt slow a b N s.pos * x.z

noncomputable def fee (a b : ℤ) (N : ℕ) (p : Point) : ℝ :=
  wt alpha a b N p * amp + wt slow a b N p * beta

private theorem interval : (17807:ℝ)/10000 ≤ alpha ∧ alpha ≤ 17808/10000 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have nn := Real.sqrt_nonneg 17
  unfold alpha
  constructor <;> nlinarith

private theorem pays_gain {m n t : ℤ} (z : ℤ) (h : pays m n t) :
    slow^z - 1/2 ≤ alpha^z * (((m:ℝ) + n * alpha)/2) + slow^z * (t/6:ℝ) := by
  apply pair_gain
  rcases h with ⟨rfl,rfl,ht⟩|⟨hl,hu,ht⟩
  · have t' : (6:ℝ) ≤ t := by exact_mod_cast ht
    left
    constructor <;> push_cast <;> linarith
  · have t' : (-300:ℝ) ≤ t := by exact_mod_cast ht
    have l : (2000000000:ℝ) ≤ 10000*m+17807*n := by exact_mod_cast hl
    have u : (2000000000:ℝ) ≤ 10000*m+17808*n := by exact_mod_cast hu
    right
    refine ⟨?_,by linarith only [t']⟩
    rcases le_total (0:ℝ) n with hn|hn
    · linarith only [l,mul_le_mul_of_nonneg_left interval.1 hn]
    · linarith only [u,mul_le_mul_of_nonpos_left interval.2 hn]

private theorem alpha_inv : alpha⁻¹ = 2*alpha - 3 := by
  apply inv_eq_of_mul_eq_one_right
  linarith only [alpha_sq]

private theorem fast (u v : Bool) (x y : Cost) :
    (((A u v x y : ℝ) + (B v x y : ℝ)*alpha)/2) =
      (if v then alpha else alpha⁻¹) * y.val - x.val -
        amp * (if u == v then (1:ℝ) else -1) := by
  have e := congrArg (fun t => (y.y:ℝ)*t) alpha_sq
  dsimp only at e
  cases u <;> cases v <;> simp [A, B, Cost.val, alpha_inv] <;> linarith only [e]

private theorem second (u v : Bool) (x y : Cost) :
    (C u v x y : ℝ)/6 =
      (if v then slow else slow⁻¹) * y.z - x.z -
        beta * (if u == v then (1:ℝ) else -1) := by
  cases u <;> cases v <;> simp [C,slow] <;> ring

private theorem wt_step {a b : ℤ} (hs : Sign a b) (N : ℕ) (s : State)
    {r : ℝ} (hr : 0 < r) :
    wt r a b N (step s).pos =
      wt r a b N s.pos * (if up a b (step s).dir then r else r⁻¹) := by
  have eq : k a b (step s).pos - c a b N =
      k a b s.pos - c a b N + k a b (vec (step s).dir) := by
    rw [show (step s).pos = s.pos + vec (step s).dir from rfl]
    simp only [k, Prod.fst_add, Prod.snd_add]
    ring
  unfold wt
  rw [eq,k_vec hs,zpow_add₀ hr.ne']
  split <;> simp

theorem advance {a b : ℤ} (hs : Sign a b) (N : ℕ) (s : State) {x y : Cost}
    (hp : price (up a b s.dir) (up a b (step s).dir) x y) :
    wt slow a b N s.pos - 1/2 + fee a b N s.pos * tilt a b s ≤
      head a b N (step s) y - head a b N s x := by
  have hslow : 0 < slow := by norm_num [slow]
  have halpha : 0 < alpha := hslow.trans_le alpha_bounds.1
  have gain := pays_gain (k a b s.pos - c a b N) hp
  rw [fast,second] at gain
  unfold head fee tilt
  rw [wt_step hs N s halpha, wt_step hs N s hslow]
  unfold wt
  linarith only [gain]

end Langton.Diagonal.Critical
