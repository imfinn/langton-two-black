import Langton.TwinTileCalculus

/-! Seven-row words, with one mask per column and the low bit at row zero.
Primed words are reflected horizontally and complemented within seven bits. -/
namespace Langton.TwinTile
def X : Word := [42,88]
def B : Word := [42,94]
def C : Word := [64,97,49]
def A : Word := [67,61]
def M : Word := [38,84]
def Z : Word := [42,64]
def Y : Word := [88,97,49]
def V : Word := [56,81,81]
def L : Word := [66,60]
def G : Word := [78,30,63]
def D : Word := [33,85]
def X' : Word := [39,85]
def M' : Word := [43,89]
def Z' : Word := [63,85]
def Y' : Word := [78,30,39]
def rep (w : Word) (n : ℕ) : Word := (List.replicate n w).flatten

@[simp] theorem rep_zero (w : Word) : rep w 0 = [] := rfl
theorem rep_succ (w : Word) (n : ℕ) : rep w (n+1) = w ++ rep w n := by
  simp [rep,List.replicate_succ]
theorem rep_last (w : Word) (n : ℕ) : rep w (n+1) = rep w n ++ w := by
  induction n with
  | zero => simp [rep_succ]
  | succ n ih => rw [rep_succ,ih,← List.append_assoc,← rep_succ,ih]
@[simp] theorem rep_length (w : Word) (n : ℕ) : (rep w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [rep_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

def mid (j k : ℕ) : Word := rep L k ++ G ++ rep X' j ++ D ++ rep X k ++ C ++ rep A j
@[simp] theorem Xlen : X.length = 2 := rfl
@[simp] theorem Blen : B.length = 2 := rfl
@[simp] theorem Clen : C.length = 3 := rfl
@[simp] theorem Alen : A.length = 2 := rfl
@[simp] theorem Mlen : M.length = 2 := rfl
@[simp] theorem Zlen : Z.length = 2 := rfl
@[simp] theorem Ylen : Y.length = 3 := rfl
@[simp] theorem Vlen : V.length = 3 := rfl
@[simp] theorem Llen : L.length = 2 := rfl
@[simp] theorem Glen : G.length = 3 := rfl
@[simp] theorem Dlen : D.length = 2 := rfl
@[simp] theorem X'len : X'.length = 2 := rfl
@[simp] theorem M'len : M'.length = 2 := rfl
@[simp] theorem Z'len : Z'.length = 2 := rfl
@[simp] theorem Y'len : Y'.length = 3 := rfl

end Langton.TwinTile
