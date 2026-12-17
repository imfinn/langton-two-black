import Langton.F63Effective
import Langton.StripSavings

/-!
# Candidates for first distant landings in deep bands

A compact launch either completes a forbidden path at a finite date or
has a finite prelude followed by translating phases. Far enough from a
band, a parallel phase misses it altogether. Every other phase contributes
at most one candidate per level. The constants need no uniform bound on
the location of the bands.
-/

namespace Langton.F63.B92
open Finset
open scoped Classical
variable {N : Point →+ ℤ} {W R d : ℕ} {P Q : Point → Prop}

/-- A relative displacement visible in a clipped trajectory up to, but
excluding, the first call on which its signs can disagree with reality. -/
def Landing (R d : ℕ) (p : Point) := ∃ m : Mask d, ∃ n : ℕ,
  Free (launch d m) n R 4 ∧ relPos (launch d m) n = p

private def Thin (N : Point →+ ℤ) (W : ℕ) (P : Point → Prop) :=
  ∃ C M : ℕ, ∀ b : ℤ, C < b.natAbs → ∃ s : Finset Point, s.card ≤ M ∧
    ∀ p, P p → (N p - b).natAbs ≤ W → p ∈ s

private theorem Thin.mono (h : Thin N W Q) (e : ∀ p, P p → Q p) : Thin N W P := by
  obtain ⟨C,M,H⟩ := h
  refine ⟨C,M,fun b hb => ?_⟩
  obtain ⟨s,sz,inc⟩ := H b hb
  exact ⟨s,sz,fun p hp => inc p (e p hp)⟩

private theorem Thin.union (h : Thin N W P) (g : Thin N W Q) :
    Thin N W (fun p => P p ∨ Q p) := by
  obtain ⟨C,M,H⟩ := h
  obtain ⟨D,L,G⟩ := g
  refine ⟨max C D,M+L,fun b hb => ?_⟩
  obtain ⟨s,sz,inc⟩ := H b (by omega)
  obtain ⟨t,tz,j⟩ := G b (by omega)
  refine ⟨s ∪ t, (card_union_le s t).trans (Nat.add_le_add sz tz),?_⟩
  intro p hp near
  exact mem_union.mpr (hp.imp (fun m => inc p m near) (fun m => j p m near))

private theorem Thin.finite_union {α : Type} (s : Finset α) (p : α → Point → Prop)
    (h : ∀ a, Thin N W (p a)) :
    Thin N W (fun z => ∃ a ∈ s, p a z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,fun _ _ => ⟨∅,by simp,by simp⟩⟩
  | @insert a s _ ih =>
    apply ((h a).union ih).mono
    rintro z ⟨b,m,hb⟩
    rcases mem_insert.mp m with rfl|m
    · exact .inl hb
    · exact .inr ⟨_,m,hb⟩

private theorem Thin.segment (c : State) (T : ℕ) :
    Thin N W (fun z => ∃ n < T, relPos c n = z) := by
  refine ⟨0,T,fun _ _ => ⟨(range T).image (relPos c),card_image_le.trans_eq (card_range _),?_⟩⟩
  rintro z ⟨n,h,rfl⟩ _
  exact mem_image_of_mem _ (mem_range.mpr h)

private theorem Thin.ray (a D : Point) :
    Thin N W (fun z => ∃ q : ℕ, a + q • D = z) := by
  by_cases par : N D = 0
  · refine ⟨(N a).natAbs + W,0,fun b hb => ⟨∅,by simp,?_⟩⟩
    rintro z ⟨q,rfl⟩ near
    rw [map_add,map_nsmul,par,smul_zero,add_zero] at near
    omega
  let f (t : ℤ) := if h : ∃ q : ℕ, N (a + q • D) = t then a + h.choose • D else 0
  refine ⟨0,W+W+1,fun b _ => ⟨(Icc (b-W) (b+W)).image f,card_image_le.trans ?_,?_⟩⟩
  · rw [Int.card_Icc]
    omega
  rintro z ⟨q,rfl⟩ near
  refine mem_image.mpr ⟨N (a + q • D),mem_Icc.mpr (by omega),?_⟩
  have h : ∃ n : ℕ, N (a + n • D) = N (a + q • D) := ⟨q,rfl⟩
  dsimp only [f]
  rw [dif_pos h]
  let n := h.choose
  have e : N (a + n • D) = N (a + q • D) := h.choose_spec
  simp only [map_add,map_nsmul,add_right_inj] at e
  simp only [nsmul_eq_mul] at e
  have hn : n = q := by exact_mod_cast (mul_right_cancel₀ par e)
  rw [show h.choose = q from hn]

private theorem Thin.launch (m : Mask d) :
    Thin N W (fun z => ∃ n : ℕ, Free (F63.launch d m) n R 4 ∧
                                   relPos (F63.launch d m) n = z) := by
  let c := F63.launch d m
  rcases translation_or_chain c (finite_launch _ _) R 4 with ⟨t,P,D,tr⟩|⟨T,f,chain⟩
  · let p := fun r z => ∃ q : ℕ, relPos c (t+r) + q • D = z
    have h : Thin N W (fun z => ∃ r ∈ range P, p r z) :=
      Thin.finite_union _ _ (fun r => Thin.ray _ _)
    apply ((Thin.segment c t).union h).mono
    rintro z ⟨n,_,rfl⟩
    by_cases lt : n < t
    · exact .inl ⟨n,lt,rfl⟩
    let r := (n-t) % P
    let q := (n-t) / P
    refine .inr ⟨r,mem_range.mpr (Nat.mod_lt _ tr.1),q,?_⟩
    change relPos c (t+r) + q • D = relPos c n
    have eq : n = t + (P*q+r) := by
      have : r + P*q = n-t := Nat.mod_add_div _ _
      omega
    unfold relPos
    rw [eq,run_add,run_add,translates_pos_offset tr]
    abel
  · apply (Thin.segment c T).mono
    rintro z ⟨n,free,rfl⟩
    exact ⟨n,lt_of_not_ge (fun le => free_mono le free ⟨f,chain⟩),rfl⟩

/-- A fixed bound on candidate sites, even if the two normal-coordinate
centers vary arbitrarily with the starting site. -/
theorem landing_bound (N : Point →+ ℤ) (W R d : ℕ) :
    ∃ C M : ℕ, ∀ (z : Point) (bands : Finset ℤ), bands.card ≤ 2 →
      (∀ b ∈ bands, C < (N z-b).natAbs) →
      ∃ s : Finset Point, s.card ≤ M ∧ ∀ f : Point, Landing R d (f-z) →
        (∃ b ∈ bands, (N f-b).natAbs ≤ W) → f ∈ s := by
  have thin : Thin N W (Landing R d) := by
    apply (Thin.finite_union (univ : Finset (Mask d))
      (fun m z => ∃ n, Free (launch d m) n R 4 ∧ relPos (launch d m) n = z)
      (fun m => Thin.launch m)).mono
    rintro z ⟨m,h⟩
    exact ⟨m,mem_univ _,h⟩
  obtain ⟨C,M,H⟩ := thin
  refine ⟨C,2*M,fun z bands sz deep => ?_⟩
  choose! s count inc using fun b (m : b ∈ bands) => H (b-N z) (by have := deep b m;omega)
  refine ⟨(bands.biUnion s).image (· + z), card_image_le.trans
    (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ count).trans ?_)),?_⟩
  · exact Nat.mul_le_mul_right _ sz
  rintro f u ⟨b,hb,near⟩
  exact mem_image.mpr ⟨f-z,mem_biUnion.mpr ⟨b,hb,inc b hb _ u (by rw [map_sub];omega)⟩,
    sub_add_cancel _ _⟩

end Langton.F63.B92
