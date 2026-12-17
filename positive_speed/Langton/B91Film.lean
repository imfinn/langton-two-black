import Langton.F63Bridge

/-! B91. Encode all finite rooted observations on one compact countable product.
The calendar wraps only for the finite permutation. Failure of the real
successor condition and omitted mates are recorded as explicit defects. -/

namespace Langton.F63.B91
open Finset

abbrev Word := FreeGroup Bool
def tick : Word := FreeGroup.of false
def star : Word := FreeGroup.of true

inductive Test where
  | defect
  | dir (d : Dir)
  | black
  | rank (j : ℕ)
  | gap (w : Word) (m : ℕ)
  | atSite (w : Word) (p : Point)
  | heavy (col : Bool) (N : ℕ)
  deriving Countable

abbrev Index := Word × Test
abbrev Film := Index → Bool

def rebase (w : Word) (x : Film) : Film := fun p => x (w*p.1,p.2)

theorem rebase_mul (u v : Word) (x : Film) :
    rebase (u*v) x = rebase v (rebase u x) := by
  funext i
  simp [rebase,mul_assoc]

@[simp] theorem rebase_one (x : Film) : rebase 1 x = x := by
  funext ⟨u,t⟩
  simp [rebase]

theorem rebase_cont (w : Word) : Continuous (rebase w) :=
  continuous_pi fun _ => continuous_apply _

def shift (w : Word) : Film ≃ᵐ Film where
  toFun := rebase w
  invFun := rebase w⁻¹
  left_inv := fun x => by simp [← rebase_mul]
  right_inv := fun x => by simp [← rebase_mul]
  measurable_toFun := (rebase_cont _).measurable
  measurable_invFun := (rebase_cont _).measurable

variable {R k D L : ℕ}
namespace Recording

noncomputable section
open Classical

variable (A : Recording R k D L)

def vertex (i : Fin A.T) : V :=
  if h : Has A.S i then h.choose else ⟨0,0,0⟩

theorem chosen (i : Fin A.T) (h : Has A.S i) :
    A.vertex i ∈ A.S ∧ EndAt (A.vertex i) i := by
  rw [vertex,dif_pos h]
  exact h.choose_spec

theorem unique {i : Fin A.T} {I : V} (m : I ∈ A.S) (e : EndAt I i) : A.vertex i = I := by
  obtain ⟨p,q⟩ := A.chosen i ⟨I,m,e⟩
  exact end_unique (A.sound _ p) (A.sound I m) i.isLt q e

def partner (i : Fin A.T) : Fin A.T :=
  if h : Has A.S i then
    let I := A.vertex i
    have val : I ∈ A.S := (A.chosen i h).1
    have vf := A.full I val
    have := (A.sound I val).order
    if I.w = i.val+1 then ⟨I.r-1,by unfold Full at vf;omega⟩
    else ⟨I.w-1,by unfold Full at vf;omega⟩
  else i

theorem ends (i : Fin A.T) (h : Has A.S i) :
    let I := A.vertex i
    (I.w = i.val+1 ∧ I.r = (A.partner i).val+1) ∨
    (I.r = i.val+1 ∧ I.w = (A.partner i).val+1) := by
  obtain ⟨m,e⟩ := A.chosen i h
  have := (A.full _ m).1
  have := (A.sound _ m).order
  unfold EndAt at e
  simp only [partner,dif_pos h]
  split <;> simp only <;> omega

theorem partner_spec (i : Fin A.T) (h : Has A.S i) :
    Has A.S (A.partner i) ∧ A.vertex (A.partner i) = A.vertex i := by
  have e : EndAt (A.vertex i) (A.partner i) := (A.ends i h).elim
    (fun a => .inr a.2) (fun a => .inl a.2)
  have m := (A.chosen i h).1
  exact ⟨⟨_,m,e⟩,A.unique m e⟩

theorem partner_involutive : Function.Involutive A.partner := by
  intro i
  by_cases h : Has A.S i
  · obtain ⟨h',e⟩ := A.partner_spec i h
    have b := A.ends (A.partner i) h'
    dsimp only at b
    rw [e] at b
    have a := A.ends i h
    have := (A.sound _ (A.chosen i h).1).order
    exact Fin.ext (by omega)
  · have eq : A.partner i = i := by simp [partner,h]
    rw [eq,eq]

def pairPerm : Equiv.Perm (Fin A.T) :=
  ⟨A.partner,A.partner,A.partner_involutive,A.partner_involutive⟩

def generators (b : Bool) : Equiv.Perm (Fin A.T) :=
  if b then A.pairPerm else (finRotate A.T)⁻¹

def move (w : Word) : Equiv.Perm (Fin A.T) := FreeGroup.lift A.generators w⁻¹

@[simp] theorem move_one (i : Fin A.T) : A.move 1 i = i := by simp [move]
theorem move_mul (u v : Word) (i : Fin A.T) :
    A.move (u*v) i = A.move v (A.move u i) := by simp [move]
@[simp] theorem move_tick (i : Fin A.T) : A.move tick i = finRotate A.T i := by
  simp [move,tick,FreeGroup.lift.of,generators]
@[simp] theorem move_star (i : Fin A.T) : A.move star i = A.partner i := by
  simp [move,star,FreeGroup.lift.of,generators]; rfl

theorem rotate_val {t : ℕ} (i : Fin t) (h : i.val+1 < t) :
    (finRotate t i).val = i.val+1 := by
  cases t with
  | zero => exact Fin.elim0 i
  | succ t =>
    have ne : i ≠ Fin.last t := by intro e;rw [e,Fin.val_last] at h;omega
    rw [coe_finRotate,if_neg ne]

def asks (i : Fin A.T) : Test → Bool
  | .defect => decide (¬ Has A.S i ∨ A.T ≤ i.val + 1)
  | .dir d => decide ((run A.c i).dir = d)
  | .black => read A.c i
  | .rank j => decide (A.ρ (A.vertex i) = j)
  | .gap v m => decide (i.val + m ≤ (A.move v i).val)
  | .atSite v p => decide ((run A.c (A.move v i)).pos - (run A.c i).pos = p)
  | .heavy col N => decide (N ≤ (lineDates A.c A.T col (A.vertex i)).card)

def root (i : Fin A.T) : Film := fun e => A.asks (A.move e.1 i) e.2

theorem action (u : Word) (i : Fin A.T) : A.root (A.move u i) = rebase u (A.root i) := by
  funext ⟨w,t⟩
  simp only [root,rebase,move_mul]

theorem defects :
    (univ.filter fun i : Fin A.T => A.root i (1,.defect) = true).card ≤ (holes A.S A.T).card+1 := by
  apply le_trans _ (card_insert_le (A.T-1) (holes A.S A.T))
  refine card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn)
  intro i j
  have h := (mem_filter.mp j).2
  simp only [root,move_one,asks,decide_eq_true_eq] at h
  rcases h with h|h
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr i.isLt,h⟩)
  · exact mem_insert.mpr (Or.inl (by omega))

end
end Recording
end Langton.F63.B91
