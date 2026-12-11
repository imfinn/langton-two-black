import Langton.Velocity.WindowCount

open Finset Classical

namespace Langton.Velocity
noncomputable section

theorem roof_le_span (s : State) (F M : Int) {a t : Nat}
    (hat : a ≤ t) (ha : roof s F a ≤ M)
    (heads : ∀ i, a < i → i ≤ t → (run s i).pos.x ≤ M) :
    roof s F t ≤ M := by
  induction t with
  | zero =>
    have : a=0 := by omega
    subst a
    exact ha
  | succ t ih =>
    by_cases hh : a ≤ t
    · exact max_le (ih hh (fun i hi hu => heads i hi (by omega)))
        (heads (t+1) (by omega) (by omega))
    · have : a=t+1 := by omega
      rw [this] at ha
      exact ha

/-- A backward crossing this far below its existing record lies inside
    a whole fixed-size block with zero record gain. -/
theorem deep_block_flat {s F B i : _} (hB : 0 < B)
    (deep : (run s i).pos.x + ((B+B : Nat) : Int) ≤ roof s F i) :
    gain s F ((i/B+1)*B) = gain s F ((i/B)*B) := by
  let a := (i/B)*B
  let t := (i/B+1)*B
  have ht : t = a+B := by simp [t,a,Nat.add_mul]
  have hry := Nat.mod_add_div i B
  have hmod := Nat.mod_lt i hB
  have ha' : a ≤ i := by
    dsimp [a]
    rw [Nat.mul_comm]
    omega
  have hi' : i < t := by
    rw [ht]
    change i < i / B * B+B
    rw [Nat.mul_comm (i/B) B]
    omega
  have bound : ∀ v, a < v → v ≤ t → (run s v).pos.x ≤ roof s F i-1 := by
    intro v hv hvt
    by_cases hvi : v ≤ i
    · have htrav := (travel_x s v i hvi).1
      omega
    · have htrav := (travel_x s i v (by omega)).2
      omega
  have early : roof s F a = roof s F i := by
    have hm := roof_mono s F ha'
    by_contra he
    have hle : roof s F a ≤ roof s F i-1 := by omega
    have hu := roof_le_span s F _ ha' hle (fun j hj hh => bound j hj (by omega))
    omega
  have hu : roof s F t ≤ roof s F i :=
    roof_le_span s F _ (a:=a) (t:=t) (by omega) (by omega)
      (fun v hv hh => by have := bound v hv hh; omega)
  have hf : roof s F t = roof s F a := by
    have := roof_mono s F (m:=a) (n:=t) (by omega)
    omega
  change gain s F t = gain s F a
  simp only [gain,hf]

def flat (s : State) (F : Int) (B m : Nat) : Finset Nat :=
  (range m).filter fun j => gain s F ((j+1)*B) = gain s F (j*B)

theorem dirty_count {s F B m k} (hc : Ceiling s F) (hB : 0 < B) :
    #(dirty s F (m*B) (B+B) k) ≤ #(flat s F B m)*B := by
  let D := dirty s F (m*B) (B+B) k
  have paid : ∀ j ∈ D, ∃ i, i < m*B ∧ (run s i).pos.x = F+j ∧
      (run s i).pos.x + ((B+B : Nat) : Int) ≤ roof s F i := by
    intro j hj
    obtain ⟨hm,hd⟩ := mem_filter.mp hj
    obtain ⟨i,hi,hx,_,hr⟩ := chargeable_record hc (mem_Ioc.mp hm).1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    exact ⟨i,hi,hx,by omega⟩
  let chooseStep : Nat → Nat := fun j => if hj : j ∈ D then Classical.choose (paid j hj) else 0
  have chosen : ∀ j ∈ D, chooseStep j < m*B ∧ (run s (chooseStep j)).pos.x = F+j ∧
      (run s (chooseStep j)).pos.x + ((B+B : Nat) : Int) ≤ roof s F (chooseStep j) := by
    intro j hj
    simp only [chooseStep,dif_pos hj]
    exact Classical.choose_spec (paid j hj)
  let f : Nat → Nat × Nat := fun j => (chooseStep j/B,chooseStep j%B)
  let target := (flat s F B m) ×ˢ range B
  have hf : ∀ j ∈ D, f j ∈ target := by
    intro j hj
    obtain ⟨h₁,_,h₃⟩ := chosen j hj
    have hq : chooseStep j/B < m := (Nat.div_lt_iff_lt_mul hB).mpr h₁
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hq, deep_block_flat hB h₃⟩,
        mem_range.mpr (Nat.mod_lt _ hB)⟩
  have hj : (↑D : Set Nat).InjOn f := by
    intro j hj i hi h
    have hdiv : chooseStep j/B = chooseStep i/B := congrArg Prod.fst h
    have hmod : chooseStep j%B = chooseStep i%B := congrArg Prod.snd h
    have h₁ := Nat.mod_add_div (chooseStep j) B
    have h₂ := Nat.mod_add_div (chooseStep i) B
    rw [hmod,hdiv] at h₁
    have htime : chooseStep j = chooseStep i := h₁.symm.trans h₂
    have hp := (chosen j hj).2.1
    rw [htime] at hp
    have hq := (chosen i hi).2.1
    omega
  simpa [D,target] using card_le_card_of_injOn f hf hj

theorem flat_size_succ (s : State) (F : Int) (B m : Nat) :
    #(flat s F B (m+1)) = #(flat s F B m) +
      if gain s F ((m+1)*B) = gain s F (m*B) then 1 else 0 := by
  unfold flat
  rw [range_succ,filter_insert]
  by_cases hh : gain s F ((m+1)*B) = gain s F (m*B)
  · have hnot : m ∉ (range m).filter
        (fun j => gain s F ((j+1)*B) = gain s F (j*B)) := by simp
    simp [hh,hnot]
  · simp [hh]

theorem weighted_block_budget {s F B c : _} (hc : Ceiling s F)
    (hnt : ¬ Translating s)
    (pilot : ∀ t L, Ceiling t L → ¬ Translating t → c*gain t L B ≤ 2*B)
    (m : Nat) :
    c*gain s F (m*B) + (2*B)*#(flat s F B m) ≤ 2*(m*B) := by
  induction m with
  | zero => simp [flat]
  | succ m ih =>
    have he := gain_add s F (m*B) B
    rw [← Nat.succ_mul] at he
    have hb := pilot (run s (m*B)) (roof s F (m*B)) (roof_valid hc _)
      (not_translating_restart hnt _)
    rw [flat_size_succ]
    have hsz : (m+1)*B = m*B+B := Nat.succ_mul m B
    by_cases ht : gain s F ((m+1)*B) = gain s F (m*B)
    · rw [if_pos ht,ht,Nat.mul_add,Nat.mul_one,hsz,Nat.mul_add]
      omega
    · rw [if_neg ht,Nat.add_zero,he,Nat.mul_add,hsz,Nat.mul_add]
      omega

end
end Langton.Velocity
