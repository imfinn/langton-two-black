import Langton.DiagonalBack

/-!
# A lower obstruction for diagonal sign certificates

This is a lower bound on the rate permitted by the certificate format.
It makes no lower-bound claim about the actual first exit time.

An explicit simple path has signed arrivals ... + + + − + − − − ...
in the coordinate x+y. Every finite piece is an ordinary ant run.
A row of minimum cost along each constant-sign tail supplies the
two endpoint inequalities. Three sign changes connect them.
-/

namespace Langton.Diagonal.Table

namespace Barrier

/-- Time zero is the first change of sign, with the ant facing east. -/
private def pt (i : ℤ) : Point :=
  if i ≤ 0 then (i/2,(i+1)/2)
  else if i = 1 then (0,-1)
  else if i = 2 then (1,-1)
  else (1-(i-2)/2,-2-(i-3)/2)

private def heading (i : ℤ) : Dir :=
  if i ≤ 0 then if i%2 = 0 then .east else .north
  else if i = 2 then .east
  else if i%2 = 0 then .west else .south

private def paint (p : Point) : Bool :=
  decide ((p.1 = p.2 ∧ p.1 < 0) ∨ p.1 - p.2 = 1 ∨
    (p.1 - p.2 = 2 ∧ p.2 ≤ -2))

private def model (i : ℤ) : State := ⟨paint, pt i, heading i⟩

private theorem simple {i j : ℤ} (h : i < j) : pt i ≠ pt j := by
  unfold pt
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

private theorem go (i : ℤ) :
    turn (paint (pt i)) (heading i) = heading (i+1) ∧
    pt i + vec (heading (i+1)) = pt (i+1) := by
  unfold pt heading paint turn
  simp only [decide_eq_true_eq]
  split_ifs <;> first | omega | (simp [left, right, vec] <;> omega)

private def Follows (s : State) (i : ℤ) : Prop :=
  s.pos = pt i ∧ s.dir = heading i ∧ ∀ j, i ≤ j → s.board (pt j) = paint (pt j)

private theorem follows (i : ℤ) : Follows (model i) i :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem follows_step {s : State} {i : ℤ} (h : Follows s i) :
    Follows (step s) (i+1) := by
  have d : turn (s.board s.pos) s.dir = heading (i+1) := by
    rw [h.1, h.2.1, h.2.2 i le_rfl, (go i).1]
  refine ⟨?_, d, ?_⟩
  · change s.pos + vec (turn (s.board s.pos) s.dir) = _
    rw [d,h.1,(go i).2]
  · intro j hj
    change (if pt j = s.pos then !s.board (pt j) else s.board (pt j)) = _
    rw [h.1,if_neg (Ne.symm (simple (by omega : i < j))),h.2.2 j (by omega)]

private theorem same_letters {s t : State} {i : ℤ} (h : Follows s i)
    (h' : Follows t i) (n : ℕ) : letters 1 1 s n = letters 1 1 t n := by
  induction n generalizing i s t with
  | zero => rfl
  | succ n ih =>
    rw [letters, letters, h.2.1, h'.2.1, ih (follows_step h) (follows_step h')]

private theorem down_letters {s : State} {i : ℤ} (h : Follows s i) (hi : 3 ≤ i) (n : ℕ) :
    letters 1 1 s n = List.replicate n false := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [letters, h.2.1, ih (follows_step h) (by omega), List.replicate_succ]
    unfold heading
    split_ifs <;> first | omega | rfl

variable {d : Table}

private def At (d : Table) (i : ℤ) (j : ℕ) : Prop :=
  d.Seen 1 1 (model i) j

private theorem predecessor (h : d.Valid) {i : ℤ} {j : ℕ} (hj : At d (i+1) j) :
    ∃ l, At d i l ∧ d.Price (up 1 1 (heading i)) (up 1 1 (heading (i+1)))
      (d.get l).cost (d.get j).cost := by
  have hj' : d.Seen 1 1 (step (model i)) j := by
    refine ⟨hj.1, ?_⟩
    rw [same_letters (follows_step (follows i)) (follows (i+1))]
    exact hj.2
  obtain ⟨l,hl,price⟩ := prepend h (by exact ⟨Or.inl rfl,Or.inl rfl⟩) (model i) hj'
  rw [(follows_step (follows i)).2.1] at price
  exact ⟨l,hl,price⟩

private theorem min_row (d : Table) (P : ℕ → Prop) (ex : ∃ j, P j)
    (bound : ∀ j, P j → j < d.size) :
    ∃ j, P j ∧ ∀ l, P l → (d.get j).cost ≤ (d.get l).cost := by
  classical
  let xs := (Finset.range d.size).filter P
  have mem (j : ℕ) : j ∈ xs ↔ P j := by
    simp only [xs,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hj => ⟨bound j hj,hj⟩⟩
  obtain ⟨k,hk⟩ := ex
  obtain ⟨j,hj,low⟩ := Finset.exists_min_image xs (fun j => (d.get j).cost)
    ⟨k,(mem k).mpr hk⟩
  exact ⟨j,(mem j).mp hj,fun l hl => low l ((mem l).mpr hl)⟩

/-- On the constant descending ray the next compatible row cannot
have smaller cost than a minimum. -/
private theorem descending (h : d.Valid) (hn : 0 < d.num) :
    ∃ j, At d 3 j ∧ (d.num-d.den)*(d.get j).cost ≤ -d.num*(1+d.amp) := by
  obtain ⟨j,hj,low⟩ := min_row d (At d 3) (begin_run h 1 1 (model 3))
    (fun _ hj => hj.1)
  have h₄ : At d (3+1) j := by
    refine ⟨hj.1,?_⟩
    have eq := hj.2
    rw [down_letters (follows 3) le_rfl] at eq
    rw [down_letters (follows (3+1)) (by decide)]
    exact eq
  obtain ⟨l,hl,price⟩ := predecessor h h₄
  change d.num*(1+(d.get l).cost+d.amp) ≤ d.den*(d.get j).cost at price
  exact ⟨j,hj,by linarith only [price,mul_le_mul_of_nonneg_left (low l hl) hn.le]⟩

private theorem positive (i : ℤ) (hi : i ≤ 0) : up 1 1 (heading i) = true := by
  rw [heading,if_pos hi]
  split <;> rfl

/-- Minimizing on the other tail bounds the price at time zero
from below, without summing any infinite series. -/
private theorem ascending (h : d.Valid) (hp : 0 < d.den) (hn : d.den < d.num)
    {j : ℕ} (hj : At d 0 j) : d.den*(1+d.amp) ≤ (d.num-d.den)*(d.get j).cost := by
  obtain ⟨l,⟨i,hi,hl⟩,low⟩ := min_row d (fun l => ∃ i ≤ 0, At d i l)
    ⟨j,0,le_rfl,hj⟩ (by rintro l ⟨i,_,hi⟩; exact hi.1)
  have hl' : At d (i-1+1) l := by simpa using hl
  obtain ⟨m,hm,price⟩ := predecessor h hl'
  rw [positive _ (by omega),positive _ (by omega)] at price
  change d.den*(1+(d.get m).cost+d.amp) ≤ d.num*(d.get l).cost at price
  have hm' := low m ⟨i-1,by omega,hm⟩
  have hj' := low j ⟨0,le_rfl,hj⟩
  linarith only [price,mul_le_mul_of_nonneg_left hm' hp.le,
    mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hn.le)]

private theorem polynomial (h : d.Valid) (hp : 0 < d.den) (hn : d.den < d.num)
    (ha : 0 ≤ d.amp) :
    3 * d.num * d.den + d.den^2 < 2 * d.num^2 := by
  obtain ⟨j,hj,down⟩ := descending h (hp.trans hn)
  obtain ⟨x,hx,e₁⟩ := predecessor (i:=2) h hj
  obtain ⟨y,hy,e₂⟩ := predecessor (i:=1) h hx
  obtain ⟨z,hz,e₃⟩ := predecessor (i:=0) h hy
  have above := ascending h hp hn hz
  change d.num*(1+(d.get x).cost+ -d.amp) ≤ d.den*(d.get j).cost at e₁
  change d.den*(1+(d.get y).cost+ -d.amp) ≤ d.num*(d.get x).cost at e₂
  change d.num*(1+(d.get z).cost+ -d.amp) ≤ d.den*(d.get y).cost at e₃
  have link : d.num*(d.get z).cost ≤ d.den*(d.get j).cost + (2*d.num+d.den)*(d.amp-1) :=
    by linarith only [e₁,e₂,e₃]
  have comb : 2*d.num*d.den*(1+d.amp) ≤ (d.num-d.den)*(2*d.num+d.den)*(d.amp-1) := by
    linarith only [mul_le_mul_of_nonneg_left above (hp.trans hn).le,
      mul_le_mul_of_nonneg_left down hp.le,
      mul_le_mul_of_nonneg_left link (sub_nonneg.mpr hn.le)]
  by_contra! bad
  have pos : 0 < (d.num-d.den)*(2*d.num+d.den) := mul_pos (by omega) (by omega)
  have le : (d.num-d.den)*(2*d.num+d.den) ≤ 2*d.num*d.den := by linarith only [bad]
  linarith only [comb,pos, mul_le_mul_of_nonneg_right le ha,
    mul_pos (hp.trans hn) hp]

end Barrier

/-- A necessary rate for every valid sign-prefix certificate. -/
theorem rate_barrier {d : Table} (h : d.Valid) :
    (3 + Real.sqrt 17)/4 < d.rate := by
  have hdr := h.1
  simp only [header, Bool.and_eq_true, decide_eq_true_eq] at hdr
  obtain ⟨⟨⟨hp,hn,ha,_⟩,_⟩,_⟩ := hdr
  have poly := Barrier.polynomial h hp (by omega) ha
  have pd : (0:ℝ) < d.den := by exact_mod_cast hp
  have pn : (3:ℝ)*d.den ≤ 2*d.num := by exact_mod_cast hn
  have p : (3:ℝ)*d.num*d.den + (d.den:ℝ)^2 < 2*(d.num:ℝ)^2 := by exact_mod_cast poly
  unfold rate
  rw [lt_div_iff₀ pd]
  have hs : Real.sqrt 17 < (4*d.num-3*d.den : ℝ) / d.den := by
    rw [Real.sqrt_lt' (div_pos (by linarith) pd),div_pow,lt_div_iff₀ (pow_pos pd 2)]
    linarith only [p]
  rw [lt_div_iff₀ pd] at hs
  linarith only [hs]

end Langton.Diagonal.Table
