import Langton.F63Nests
import Langton.F63Pack

/-!
# Joint deletion estimate for B91 and B92

After charging a packing of crossing paths and a packing of line nests,
one obtains a simultaneous cap on each row and each column at every cut.
The dates lost are bounded explicitly, without any asymptotic assumption.
-/

namespace Langton.F63
open Finset

def NestSet (S : Finset V) (h D L : ℕ) (U : Finset V) : Prop :=
  U ⊆ S ∧ U.card = h ∧ LineNest U h D L

def NestPacking (S : Finset V) (h D L : ℕ) (Q : Finset (Finset V)) : Prop :=
  (∀ U ∈ Q, NestSet S h D L U) ∧
  ∀ U ∈ Q, ∀ W ∈ Q, U ≠ W → Disjoint U W

variable {h D L : ℕ} {S : Finset V}

private theorem nest_witness (hL : 0 < L) (ex : LineNest S h D L) :
    ∃ U, NestSet S h D L U := by
  obtain ⟨f,col,z,mem,nest⟩ := ex
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with lt|eq|gt
    · have := (nest i j lt).2.2.1
      rw [e] at this
      omega
    · exact eq
    · have := (nest j i gt).2.2.1
      rw [e] at this
      omega
  refine ⟨univ.image f,?_,by rw [card_image_of_injective _ inj];simp,f,col,z,?_,nest⟩
  · intro I hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact (mem i).1
  · intro i
    exact ⟨mem_image_of_mem f (mem_univ i),(mem i).2⟩

/-- Remove a maximal disjoint collection of h-nests. -/
theorem pack_nests (S : Finset V) (T h D L : ℕ) (hh : 0 < h) (hL : 0 < L) :
    ∃ (Q : Finset (Finset V)) (U : Finset V),
      NestPacking S h D L Q ∧ U ⊆ S ∧ ¬ LineNest U h D L ∧
      (holes U T).card ≤ (holes S T).card + 2*h*Q.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ex : LineNest S h D L
    · obtain ⟨A,ha⟩ := nest_witness hL ex
      obtain ⟨I,hi⟩ := Finset.card_pos.mp (show 0 < A.card by rw [ha.2.1]; exact hh)
      have smaller : S \ A ⊂ S := by
        refine ⟨sdiff_subset,fun sub => ?_⟩
        exact (mem_sdiff.mp (sub (ha.1 hi))).2 hi
      obtain ⟨Q,U,hq,sub,free,cost⟩ := ih _ smaller
      have away (W : Finset V) (hw : W ∈ Q) : Disjoint A W :=
        disjoint_left.mpr (fun _ hx h => (mem_sdiff.mp ((hq.1 W hw).1 h)).2 hx)
      have fresh : A ∉ Q := fun h => disjoint_left.mp (away A h) hi hi
      refine ⟨insert A Q,U,⟨?_,?_⟩,sub.trans sdiff_subset,free,?_⟩
      · intro W hw
        rcases mem_insert.mp hw with rfl | h
        · exact ha
        · exact ⟨(hq.1 W h).1.trans sdiff_subset,(hq.1 W h).2⟩
      · intro X hx Y hy ne
        rcases mem_insert.mp hx with rfl | h
        · rcases mem_insert.mp hy with rfl | g
          · exact (ne rfl).elim
          · exact away Y g
        · rcases mem_insert.mp hy with rfl | g
          · exact (away X h).symm
          · exact hq.2 X h Y g ne
      · have loss := holes_sdiff S A T
        rw [ha.2.1] at loss
        rw [card_insert_of_not_mem fresh, Nat.mul_succ (2*h) Q.card]
        omega
    · exact ⟨∅,S,by simp [NestPacking],Subset.rfl,ex,by simp⟩

/-- Simultaneous row and column occupancy after the two greedy packings. -/
theorem pack_lines {c : State} {T : ℕ} (hs : Sound c T S)
    (full : ∀ I ∈ S, Full T I) (R k h D L : ℕ)
    (hk : 0 < k) (hh : 0 < h) (hL : 0 < L) :
    ∃ (P Q : Finset (Finset V)) (U : Finset V) (ρ : V → ℕ),
      Packing S R k P ∧ NestPacking S h D L Q ∧
      U ⊆ S ∧ Ranked U R k ρ ∧ ¬ LineNest U h D L ∧
      (holes U T).card ≤ (holes S T).card + 2*(k+1)*P.card + 2*h*Q.card ∧
      ∀ t col z, (lineAt U t col z).card ≤ L + k*(max R D+1)*(L*(h-1)) := by
  obtain ⟨P,A,ρ,hp,asub,rank,cost⟩ := pack_rank S R k T hk
  obtain ⟨Q,U,hq,usub,free,loss⟩ := pack_nests A T h D L hh hL
  have ranks : Ranked U R k ρ := ⟨fun I i => rank.1 I (usub i),
    fun I i J j => rank.2 I (usub i) J (usub j)⟩
  have all := usub.trans asub
  refine ⟨P,Q,U,ρ,hp,⟨?_,hq.2⟩,all,ranks,free,by omega,?_⟩
  · intro W w
    exact ⟨(hq.1 W w).1.trans asub,(hq.1 W w).2⟩
  · exact line_occupancy (fun I i => hs I (all i)) (fun I i => full I (all i))
      ranks hL free

end Langton.F63
