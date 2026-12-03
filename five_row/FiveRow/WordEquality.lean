import FiveRow.Symbolic

/-! # Equality of parametrically repeated crossing words

At base 16, a repeated nonempty word contributes its geometric sum to the
encoding of the whole stream. Each endpoint has an affine prefix length
`c + a*u + b*v`. Collecting coefficients with identical `(a,b)` proves
equality for every pair of natural parameters. The base-16 encoding is
injective on the crossing digits, including for the empty stream.
-/

namespace FiveRow.Symbolic

/-- Little-endian base-16 encoding with nonzero digits. -/
def code : List Nat → Nat
  | [] => 0
  | x :: xs => x + 1 + 16 * code xs

def small (w : List Nat) := ∀ x ∈ w, x < 15

theorem code_injective {l r : List Nat} (hl : small l) (hr : small r)
    (eq : code l = code r) : l = r := by
  induction l generalizing r with
  | nil => cases r with
           | nil => rfl
           | cons x xs => simp [code] at eq; omega
  | cons x xs ih =>
    cases r with
    | nil => simp [code] at eq
    | cons y ys =>
      have hx := hl x (by simp)
      have hy := hr y (by simp)
      simp only [code] at eq
      have hxy : x = y := by omega
      have htl : code xs = code ys := by omega
      exact congrArg₂ List.cons hxy (ih (fun a ha => hl a (by simp [ha]))
        (fun a ha => hr a (by simp [ha])) htl)

theorem code_append (a b : List Nat) :
    code (a ++ b) = code a + 16 ^ a.length * code b := by
  induction a with
  | nil => simp [code]
  | cons x xs ih => simp [code,ih,pow_succ]; ring

theorem pow_length (w : List α) (n : Nat) : (wordPow w n).length = w.length * n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih,Nat.mul_succ,Nat.add_comm]

theorem code_pow (w : List Nat) (n : Nat) :
    (code (wordPow w n) : ℚ) =
      ((code w : ℚ) / (16 ^ w.length - 1)) * (16 ^ (w.length*n) - 1) := by
  cases w with
  | nil => induction n <;> simp_all [code]
  | cons x xs =>
    let w := x :: xs
    have hp : (16 : ℚ) ^ w.length - 1 ≠ 0 := by
      have hl : 0 < w.length := by simp [w]
      have := one_lt_pow₀ (by norm_num : (1:ℚ)<16) (Nat.ne_of_gt hl)
      linarith
    change (code (wordPow w n) : ℚ) = ((code w : ℚ) / (16 ^ w.length - 1)) * (16 ^ (w.length*n) - 1)
    induction n with
    | zero => simp [code]
    | succ n ih =>
      change (code (wordPow w (n+1)) : ℚ) =
        ((code w : ℚ)/(16^w.length-1)) * (16^(w.length*(n+1))-1)
      rw [wordPow_succ,code_append]
      push_cast
      rw [ih, Nat.mul_succ,pow_add]
      field_simp
      ring

abbrev Key := Nat × Nat
abbrev Terms := List (Key × ℚ)
def ev (u v : Nat) : Terms → ℚ
  | [] => 0
  | ((a,b),q) :: t => q * (16:ℚ)^(a*u+b*v) + ev u v t

def Aff.advance (p e : Aff) (l : Nat) : Aff :=
  ⟨p.c+l*e.c,p.a+l*e.a,p.b+l*e.b⟩
theorem advance_val (p e : Aff) (l u v : Nat) :
    (p.advance e l).val u v = p.val u v + l*e.val u v := by
  simp [Aff.val,Aff.advance]; ring

def coeff (p : Aff) (q : ℚ) : Key × ℚ := ((p.a,p.b),q*16^p.c)
theorem coeff_ev (p : Aff) (q : ℚ) (s : Terms) (u v : Nat) :
    ev u v (coeff p q :: s) = q * 16^(p.val u v) + ev u v s := by
  simp [ev,coeff,Aff.val,pow_add,mul_assoc]

def terms (offset : Aff) : Blocks Nat → Terms
  | [] => []
  | (w,e)::s =>
    let p := offset.advance e w.length
    let q := (code w : ℚ) / (16^w.length - 1)
    coeff offset (-q) :: coeff p q :: terms p s

theorem terms_sound (p : Aff) (s : Blocks Nat) (u v : Nat) :
    ev u v (terms p s) = 16^(p.val u v) * (code (expand u v s) : ℚ) := by
  induction s generalizing p with
  | nil => simp [expand,terms,ev,code]
  | cons x xs ih =>
    obtain ⟨w,e⟩ := x
    change ev u v (coeff _ _ :: coeff _ _ :: terms _ xs) =
      16^(p.val u v) * (code (wordPow w (e.val u v) ++ expand u v xs) : ℚ)
    rw [coeff_ev, coeff_ev, ih, advance_val, pow_add, code_append,pow_length]
    push_cast
    rw [code_pow]
    ring

def insert (k : Key) (q : ℚ) : Terms → Terms
  | [] => [(k,q)]
  | (j,r)::t => if k=j then (k,q+r)::t else (j,r)::insert k q t

theorem insert_ev (u v : Nat) (k : Key) (q : ℚ) (t : Terms) :
    ev u v (insert k q t) = ev u v ((k,q)::t) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨j,r⟩
    simp only [insert]
    split
    · subst j; simp [ev]; ring
    · simp [ev,ih]; ring

def collect : Terms → Terms
  | [] => []
  | (k,q)::t => insert k q (collect t)

theorem collect_ev (u v : Nat) (t : Terms) : ev u v (collect t) = ev u v t := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [collect,insert_ev,ev,ih]

def minusTerms (t : Terms) := t.map (fun (k,q) => (k,-q))
theorem minus_ev (t : Terms) (u v : Nat) : ev u v (minusTerms t) = -ev u v t := by
  induction t with
  | nil => simp [minusTerms,ev]
  | cons x xs ih => simp_all [minusTerms,ev]; ring

theorem append_ev (l r : Terms) (u v : Nat) :
    ev u v (l++r) = ev u v l + ev u v r := by
  induction l with
  | nil => simp [ev]
  | cons x xs ih => simp [ev,ih,add_assoc]

def zeroCoeffs (t : Terms) := t.all (fun x => x.2 == 0)
theorem zero_ev (t : Terms) (u v : Nat) (h : zeroCoeffs t) : ev u v t = 0 := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    change (_ && _) = true at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [ev,h.1,ih h.2]

def alphabet (s : Blocks Nat) := s.all (fun p => p.1.all (· < 15))
theorem alphabet_sound (s : Blocks Nat) (u v : Nat) (h : alphabet s) : small (expand u v s) := by
  intro x hx
  obtain ⟨⟨w,e⟩, hm, hw⟩ := List.mem_flatMap.mp hx
  have ha : w.all (· < 15) := List.all_eq_true.mp h _ hm
  apply of_decide_eq_true (List.all_eq_true.mp ha x ?_)
  change x ∈ wordPow w (e.val u v) at hw
  generalize (Aff.val e u v) = n at hw
  induction n with
  | zero => simp at hw
  | succ n ih =>
    rw [wordPow_succ, List.mem_append] at hw
    exact hw.elim id ih

def eqCheck (l r : Blocks Nat) : Bool :=
  let o : Aff := ⟨0,0,0⟩
  alphabet l && alphabet r && zeroCoeffs (collect (terms o l ++ minusTerms (terms o r)))

theorem eqCheck_sound {l r : Blocks Nat} (h : eqCheck l r) (u v : Nat) :
    expand u v l = expand u v r := by
  simp only [eqCheck, Bool.and_eq_true] at h
  apply code_injective (alphabet_sound _ _ _ h.1.1) (alphabet_sound _ _ _ h.1.2)
  have hz := zero_ev _ u v h.2
  rw [collect_ev,append_ev,minus_ev,terms_sound,terms_sound] at hz
  simp [Aff.val] at hz
  exact_mod_cast (show (code (expand u v l) : ℚ) = (code (expand u v r) : ℚ) by linarith)

end FiveRow.Symbolic
