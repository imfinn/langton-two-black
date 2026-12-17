import Langton.F63TrafficData

/-!
# C72. Disjoint long-overlap paths from lists of whole traversals

At the boundary of traversals t and t+1, choose the right column of each
pair if traversal t+1 is eastbound, and otherwise the left. This makes
each chosen payment come after the following birth. Partition each list
into blocks of k+1 boundaries. Two blocks may share a traversal, but they
never share a boundary version.
-/

namespace Langton.F63.Traffic
open Finset

variable {G R k : ℕ} {S : Finset V} {d : Lists G (2*(R+1))}

private def side (d : Lists G (2*(R+1))) (a t j : ℕ) : ℕ :=
  if d.east a (t+1) then j+(R+1) else j

private theorem inside {a t j : ℕ} (hj : j < R+1) :
    side d a t j < 2*(R+1) := by
  unfold side
  split <;> omega

private theorem side_inj {a t i j : ℕ} (h : side d a t i = side d a t j) :
    i = j := by
  unfold side at h
  split at h <;> omega

private theorem ordered_slots {a t i j : ℕ} (ha : a < G) (ht : t+1 < d.g a)
    (hi : i < 2*(R+1)) (_hj : j < 2*(R+1)) :
    d.slot a t i + 1 < d.slot a (t+1) j := by
  have := d.space a t ha ht
  unfold Lists.slot
  split_ifs <;> omega

/-- One crossing in each pair of half-tiles. -/
theorem boundary (z : Versions d S) {a t j : ℕ} (ha : a < G)
    (ht : t+2 < d.g a) (hj : j < R+1) :
    let I := z.v a t (side d a t j)
    let J := z.v a (t+1) (side d a (t+1) j)
    Arrow R I J ∧ J.w + (2*R+1) ≤ I.r := by
  let x := side d a t j
  let y := side d a (t+1) j
  have hx : x < 2*(R+1) := inside hj
  have hy : y < 2*(R+1) := inside hj
  have ht' : t+1 < d.g a := by omega
  have alt := d.alt a (t+1) ha ht
  have span : d.slot a (t+1) y + 1 + (2*R+1) ≤ d.slot a (t+1) x := by
    unfold Lists.slot y x side
    cases e : d.east a (t+1) <;> simp [alt,e] <;> omega
  have far : R < ((z.v a t x).site.1-(z.v a (t+1) y).site.1).natAbs := by
    rw [z.col _ _ _ ha ht' hx,z.col _ _ _ ha ht hy]
    unfold x y side
    cases e : d.east a (t+1) <;> simp [alt,e] <;> omega
  have first := ordered_slots ha ht' hx hy
  have last := ordered_slots ha ht hx hy
  have wi := z.write a t x ha ht' hx
  have wj := z.write a (t+1) y ha ht hy
  have ri := z.erase a t x ha ht' hx
  have rj := z.erase a (t+1) y ha ht hy
  change Arrow R (z.v a t x) (z.v a (t+1) y) ∧ _
  exact ⟨⟨wi.2.trans_lt (first.trans_le wj.1),by omega,
      ri.2.trans_lt (last.trans_le rj.1),far.trans_le (le_max_left _ _)⟩,
    (Nat.add_le_add_right wj.2 _).trans (span.trans ri.1)⟩

/-- Index by the list, the block of k+1 boundaries, and the left column. -/
private abbrev Index := (_a : ℕ) × ℕ × ℕ

private def indices (d : Lists G (2*(R+1))) (k : ℕ) : Finset Index :=
  (range G).sigma (fun a => range ((d.g a-1)/(k+1)) ×ˢ range (R+1))

private theorem valid_index {u : Index} (h : u ∈ indices d k) :
    u.1 < G ∧ u.2.1 < (d.g u.1 - 1)/(k+1) ∧ u.2.2 < R+1 := by
  simpa only [indices,mem_sigma,mem_range,mem_product] using h

private def time (k : ℕ) (u : Index) (i : ℕ) := (k+1)*u.2.1+i

private theorem time_lt {u : Index} (h : u ∈ indices d k) {i : ℕ} (hi : i ≤ k) :
    time k u i + 1 < d.g u.1 := by
  have h₀ := (valid_index h).2.1
  have lim := (Nat.mul_le_mul_left (k+1) h₀).trans (Nat.mul_div_le _ _)
  rw [Nat.mul_succ] at lim
  unfold time
  omega

private def walk (z : Versions d S) (k : ℕ) (u : Index) (i : ℕ) : V :=
  z.v u.1 (time k u i) (side d u.1 (time k u i) u.2.2)

private theorem walks (z : Versions d S) {u : Index} (h : u ∈ indices d k) :
    Path S R k (walk z k u) ∧
    ∀ i < k, (walk z k u (i+1)).w + (2*R+1) ≤ (walk z k u i).r := by
  obtain ⟨a,_,j⟩ := valid_index h
  have both (i : ℕ) (hi : i < k) :
      Arrow R (walk z k u i) (walk z k u (i+1)) ∧
      (walk z k u (i+1)).w + (2*R+1) ≤ (walk z k u i).r :=
    boundary z a (time_lt h (i:=i+1) hi) j
  exact ⟨⟨fun i hi => z.mem _ _ _ a (time_lt h hi) (inside j),
      fun i hi => (both i hi).1⟩,fun i hi => (both i hi).2⟩

private def packet (z : Versions d S) (k : ℕ) (u : Index) : Finset V :=
  (range (k+1)).image (walk z k u)

private theorem meet (z : Versions d S) {u v : Index} (h : u ∈ indices d k)
    (g : v ∈ indices d k) {I : V} (hu : I ∈ packet z k u) (hv : I ∈ packet z k v) :
    u = v := by
  obtain ⟨i,hi,ei⟩ := mem_image.mp hu
  obtain ⟨j,hj,ej⟩ := mem_image.mp hv
  have li := Nat.le_of_lt_succ (mem_range.mp hi)
  have lj := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨a,_,x⟩ := valid_index h
  obtain ⟨b,_,y⟩ := valid_index g
  obtain ⟨e₁,et,e₂⟩ := z.uniq _ _ _ _ _ _ a (time_lt h li)
    (inside x) b (time_lt g lj) (inside y) (ei.trans ej.symm)
  have eb : u.2.1 = v.2.1 := by
    have eq := congrArg (fun t => t / (k+1)) et
    simpa [time,Nat.mul_add_div (Nat.succ_pos k),Nat.div_eq_of_lt (mem_range.mp hi),
      Nat.div_eq_of_lt (mem_range.mp hj)] using eq
  rw [e₁,et] at e₂
  have ec := side_inj e₂
  exact Sigma.ext e₁ (heq_of_eq (Prod.ext eb ec))

/-- Every constructed edge has at least this many dates of overlap. -/
def Lag (R k : ℕ) (S : Finset V) (M : Finset (Finset V)) :=
  ∀ U ∈ M, ∃ f, Path S R k f ∧ U = (range (k+1)).image f ∧
    ∀ i < k, (f (i+1)).w + (2*R+1) ≤ (f i).r

/-- Charge a single lost block per list and all other traversals to
disjoint paths. The estimate is integral, with no loss from rounding. -/
theorem list_packing (z : Versions d S) (k : ℕ) :
    ∃ M, Packing S R k M ∧ Lag R k S M ∧
      (∑ a ∈ range G, d.g a)*(R+1) ≤ (k+1)*(G*(R+1)+M.card) := by
  let M := (indices d k).image (packet z k)
  have inj : Set.InjOn (packet z k) ↑(indices d k) := by
    intro u hu v hv eq
    have hit : walk z k u 0 ∈ packet z k u :=
      mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    exact meet z hu hv hit (by rw [← eq]; exact hit)
  have lag : Lag R k S M := by
    intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
    exact ⟨_,(walks z hu).1,rfl,(walks z hu).2⟩
  refine ⟨M,⟨?_,?_⟩,lag,?_⟩
  · intro U hU
    obtain ⟨f,p,e,_⟩ := lag U hU
    exact ⟨f,p,e⟩
  · intro U hU W hW ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hW
    exact disjoint_left.mpr (fun _ i j => ne (congrArg _ (meet z hu hv i j)))
  · have card : M.card = ∑ a ∈ range G, ((d.g a-1)/(k+1))*(R+1) := by
      unfold M
      rw [card_image_of_injOn inj]
      simp only [indices,card_sigma,card_product,card_range]
    rw [card]
    have b (a : ℕ) : d.g a ≤ (k+1)*((d.g a -1)/(k+1) +1) := by
      have := Nat.lt_mul_div_succ (d.g a-1) (show 0 < k+1 by omega)
      omega
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ a ∈ range G, (k+1)*((R+1) + ((d.g a-1)/(k+1))*(R+1)) := by
         apply sum_le_sum
         intro a _
         exact (Nat.mul_le_mul_right (R+1) (b a)).trans_eq (by ring)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp

def cost (k n : ℕ) := (20*k+32)*n-6

private theorem budget {P W G q n k N m : ℕ} (hn : 2≤n)
    (groups : G ≤ W / n + 10*q)
    (calls : P ≤ 2*n*N + (12*n-6)*q)
    (weight : N*n ≤ (k+1)*(G*n+2*m)) :
    P ≤ 2*(k+1)*W + 4*(k+1)*m + cost k n*q := by
  have width : G*n ≤ W+10*q*n := by
    have := Nat.mul_le_mul_right n groups
    rw [add_mul] at this
    exact this.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have bound := weight.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right width (2*m)))
  have ch : 6≤12*n := by omega
  have ch2 : 6≤(20*k+32)*n := by nlinarith
  calc
    _ ≤ _ := calls
    _ = 2*(N*n) + (12*n-6)*q := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 2 bound) _
    _ = _ := by unfold cost; zify [ch,ch2]; ring

/-- C72 (1), given the two elementary charges for interruptions and
uncovered calls. The witness provides a lower bound on the packing maximum. -/
theorem traffic_bound (z : Versions d S) (k : ℕ) {P q W : ℕ}
    (groups : G ≤ W / (2*(R+1)) + 10*q)
    (calls : P ≤ 2*(2*(R+1))*(∑ a ∈ range G, d.g a) + (12*(2*(R+1))-6)*q) :
    ∃ M, Packing S R k M ∧ Lag R k S M ∧
      P ≤ 2*(k+1)*W + 4*(k+1)*M.card + cost k (2*(R+1))*q := by
  obtain ⟨M,hp,hl,h⟩ := list_packing z k
  refine ⟨M,hp,hl,budget (by omega) groups calls ?_⟩
  calc
    _ = ((∑ a ∈ range G,d.g a)*(R+1))*2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right 2 h
    _ = _ := by ring

end Langton.F63.Traffic
