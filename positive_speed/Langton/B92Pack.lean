import Langton.B92Grid
import Langton.B91All
import Langton.F63Observable

/-! # B92 §§1–2. A finite deletion argument for the two patterns

Only the displayed versions count towards packing. Literal factors are
evaluated on the original trace even after deleting some versions.
`Clear` isolates the implication about sparse sequences.
-/
namespace Langton.F63.B92
open Finset
noncomputable section
open Classical

/-- Sparse recordings with a line cap must display a grid at some index. -/
def Clear (R k m d l Q : ℕ) : Prop :=
  ∀ A : ℕ → Recording R k d (l*(m-1)), Sparse A →
    ∃ n, PatternB (A n).c (A n).T m d l Q (A n).S

variable {R k m d l Q T : ℕ} {c : State} {S : Finset V}

/-- The exact support, comprising the outer chain and all the listed teeth. -/
def gridSupport (O : Fin m → V) (Vt : Teeth m) : Finset V :=
  univ.image (Sum.elim O fun z : Fin m × Bool × Fin m => Vt z.1 z.2.1 z.2.2)

theorem Grid.support_card {U : Motion} {O : Fin m → V} {Vt : Teeth m} {B q u}
    (g : Grid c T m d l S U O Vt B q u) (hl : 0 < l) :
    (gridSupport O Vt).card = m + 2*m*m := by
  have away (i j b a) : O i ≠ Vt j b a := by
    intro e
    have h := (g.contains i j b a).1
    rw [e] at h
    omega
  have inj : Function.Injective
      (Sum.elim O fun z : Fin m × Bool × Fin m => Vt z.1 z.2.1 z.2.2) := by
    rintro (i|⟨j,b,i⟩) (a|⟨p,t,a⟩) e
    · change O i = O a at e
      rcases lt_trichotomy i a with lt|eq|gt
      · have h := (g.chain i a lt).1
        rw [e] at h
        omega
      · rw [eq]
      · have h := (g.chain a i gt).1
        rw [e] at h
        omega
    · exact (away _ _ _ _ e).elim
    · exact (away _ _ _ _ e.symm).elim
    · change Vt j b i = Vt p t a at e
      rcases lt_trichotomy j p with lt|eq|gt
      · have h := g.blocks j p lt b i t a
        have h' := g.delayed p t a t a
        rw [e] at h
        omega
      · subst p
        by_cases pair : (b,i) = (t,a)
        · exact congrArg Sum.inr (congrArg (Prod.mk j) pair)
        · have h := (g.spaced j b i t a pair).1
          simp [e] at h
          omega
      · have h := g.blocks p j gt t a b i
        have h' := g.delayed p t a t a
        rw [e] at h
        omega
  rw [gridSupport,card_image_of_injective _ inj]
  simp
  ring

/-- The two alternatives with a precise support condition. -/
def Pattern (c : State) (T m d l Q : ℕ) (W : Finset V) : Prop :=
  (W.card = m ∧ LineNest W m d l) ∨
    ∃ (U : Motion) (O : Fin m → V) (Vt : Teeth m), ∃ B q u,
      U.P ≤ Q ∧ Grid c T m d l W U O Vt B q u ∧ W = gridSupport O Vt

def PatternPacking (c : State) (T : ℕ) (S : Finset V) (m d l Q : ℕ)
    (P : Finset (Finset V)) : Prop :=
  (∀ W ∈ P, W ⊆ S ∧ Pattern c T m d l Q W) ∧
  ∀ W ∈ P, ∀ Z ∈ P, W ≠ Z → Disjoint W Z

def patternPackings (c : State) (T : ℕ) (S : Finset V) (m d l Q : ℕ) :=
  S.powerset.powerset.filter (PatternPacking c T S m d l Q)

def patternNumber (c : State) (T : ℕ) (S : Finset V) (m d l Q : ℕ) :=
  (patternPackings c T S m d l Q).sup Finset.card

theorem mem_patternPackings {P : Finset (Finset V)} :
    P ∈ patternPackings c T S m d l Q ↔ PatternPacking c T S m d l Q P := by
  rw [patternPackings,mem_filter,mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨fun W w => mem_powerset.mpr (h.1 W w).1,h⟩⟩

theorem pattern_maximum (c : State) (T : ℕ) (S : Finset V) (m d l Q : ℕ) :
    ∃ P, PatternPacking c T S m d l Q P ∧ P.card = patternNumber c T S m d l Q := by
  have ne : (patternPackings c T S m d l Q).Nonempty :=
    ⟨∅,mem_patternPackings.mpr (by simp [PatternPacking])⟩
  obtain ⟨P,p,h⟩ := exists_max_image _ Finset.card ne
  exact ⟨P,mem_patternPackings.mp p,le_antisymm (le_sup (f:=Finset.card) p) (Finset.sup_le h)⟩

theorem Pattern.sizes {W : Finset V} (p : Pattern c T m d l Q W) (hl : 0 < l) :
    W.card = m ∨ W.card = m + 2*m*m := by
  rcases p with a|⟨U,O,Vt,B,q,u,_,g,rfl⟩
  · exact .inl a.1
  · exact .inr (g.support_card hl)

private theorem pattern_witness (hl : 0 < l)
    (ex : LineNest S m d l ∨ PatternB c T m d l Q S) :
    ∃ W, W ⊆ S ∧ Pattern c T m d l Q W := by
  rcases ex with ⟨f,col,z,mem,nest⟩|⟨U,O,Vt,B,q,u,b,g⟩
  · have inj : Function.Injective f := by
      intro i j e
      rcases lt_trichotomy i j with lt|eq|gt
      · have := (nest i j lt).2.2.1
        rw [e] at this
        omega
      · exact eq
      · have := (nest j i gt).2.2.1
        rw [e] at this
        omega
    refine ⟨univ.image f,?_,.inl ⟨by rw [card_image_of_injective _ inj];simp,f,col,z,?_,nest⟩⟩
    · intro I hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact (mem i).1
    · intro i
      exact ⟨mem_image_of_mem f (mem_univ i),(mem i).2⟩
  · refine ⟨gridSupport O Vt,?_,.inr ⟨U,O,Vt,B,q,u,b,?_,rfl⟩⟩
    · intro I hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      rcases i with a|⟨j,t,a⟩
      · exact g.outer a
      · exact g.inner j t a
    · refine { g with outer := ?_, inner := ?_ }
      · exact fun i => mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩
      · exact fun j t i => mem_image.mpr ⟨.inr (j,t,i),mem_univ _,rfl⟩

/-- Remove a maximal disjoint collection of patterns A or B. -/
theorem pack_patterns (c : State) (T : ℕ) (S : Finset V) (m d l Q : ℕ)
    (hm : 0 < m) (hl : 0 < l) :
    ∃ (P : Finset (Finset V)) (U : Finset V),
      PatternPacking c T S m d l Q P ∧ U ⊆ S ∧
      ¬ LineNest U m d l ∧ ¬ PatternB c T m d l Q U ∧
      (holes U T).card ≤ (holes S T).card + 2*(m+2*m*m)*P.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ex : LineNest S m d l ∨ PatternB c T m d l Q S
    · obtain ⟨A,ha⟩ := pattern_witness hl ex
      have size := ha.2.sizes hl
      obtain ⟨I,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      have smaller : S \ A ⊂ S := by
        refine ⟨sdiff_subset,fun sub => ?_⟩
        exact (mem_sdiff.mp (sub (ha.1 hi))).2 hi
      obtain ⟨P,U,hp,sub,noA,noB,cost⟩ := ih _ smaller
      have away (W : Finset V) (hw : W ∈ P) : Disjoint A W :=
        disjoint_left.mpr (fun _ hx h => (mem_sdiff.mp ((hp.1 W hw).1 h)).2 hx)
      have fresh : A ∉ P := fun h => disjoint_left.mp (away A h) hi hi
      refine ⟨insert A P,U,⟨?_,?_⟩,sub.trans sdiff_subset,noA,noB,?_⟩
      · intro W hw
        rcases mem_insert.mp hw with rfl | h
        · exact ha
        · exact ⟨(hp.1 W h).1.trans sdiff_subset,(hp.1 W h).2⟩
      · intro X hx Y hy ne
        rcases mem_insert.mp hx with rfl | h
        · rcases mem_insert.mp hy with rfl | g
          · exact (ne rfl).elim
          · exact away Y g
        · rcases mem_insert.mp hy with rfl | g
          · exact (away X h).symm
          · exact hp.2 X h Y g ne
      · have loss := holes_sdiff S A T
        rw [card_insert_of_not_mem fresh, Nat.mul_succ (2*(m+2*m*m)) P.card]
        omega
    · exact ⟨∅,S,by simp [PatternPacking],Subset.rfl,
        fun e => ex (.inl e),fun e => ex (.inr e),by simp⟩

/-- The charged remainder is an actual capped recording on the same dates. -/
theorem pack_recording (hs : Sound c T S) (full : ∀ I ∈ S, Full T I) (R k m d l Q : ℕ)
    (hk : 0 < k) (hm : 2 ≤ m) (hl : 0 < l) :
    ∃ (P H : Finset (Finset V)) (A : Recording R k d (l*(m-1))),
      Packing S R k P ∧ PatternPacking c T S m d l Q H ∧
      A.c = c ∧ A.T = T ∧ A.S ⊆ S ∧ ¬ LineNest A.S m d l ∧ ¬ PatternB c T m d l Q A.S ∧
      (holes A.S T).card ≤ (holes S T).card + 2*(k+1)*P.card + 2*(m+2*m*m)*H.card := by
  obtain ⟨P,W,ρ,hp,sub,rank,cost⟩ := pack_rank S R k T hk
  obtain ⟨H,U,hh,usub,noA,noB,loss⟩ := pack_patterns c T W m d l Q (by omega) hl
  have ranks : Ranked U R k ρ := ⟨fun I i => rank.1 I (usub i),
    fun I i J j => rank.2 I (usub i) J (usub j)⟩
  have all := usub.trans sub
  have hs' : Sound c T U := fun I i => hs I (all i)
  have full' : ∀ I ∈ U, Full T I := fun I i => full I (all i)
  have lines (t col z) : (lineAt U t col z).card ≤ cap R k 2 d (l*(m-1)) := by
    apply (line_occupancy hs' full' ranks hl noA t col z).trans
    have le : l ≤ l*(m-1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [cap,show 2-1 = (1:ℕ) by decide,mul_one]
    exact Nat.add_le_add_right le _
  refine ⟨P,H,⟨c,T,U,ρ,hs',full',ranks,lines⟩,hp,⟨?_,hh.2⟩,rfl,rfl,all,noA,noB,?_⟩
  · intro Z z
    exact ⟨(hh.1 Z z).1.trans sub,(hh.1 Z z).2⟩
  · exact loss.trans (Nat.add_le_add_right cost _)

theorem Clear.residual (clear : Clear R k m d l Q) :
    ∃ C : ℕ, ∀ A : Recording R k d (l*(m-1)), ¬ PatternB A.c A.T m d l Q A.S →
      A.T ≤ C*((holes A.S A.T).card + 1) := by
  by_contra! no
  choose A hA using no
  obtain ⟨n,grid⟩ := clear A (fun i => (hA i).2)
  exact (hA n).1 grid

/-- Witness form of the estimate, with a single mixed pattern packing. -/
theorem Clear.pack (clear : Clear R k m d l Q) (hk : 0 < k) (hm : 2 ≤ m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      ∃ P H, Packing S R k P ∧ PatternPacking c T S m d l Q H ∧
        T ≤ C * ((holes S T).card + P.card + H.card) := by
  obtain ⟨C,est⟩ := clear.residual
  let M := C * factor k (m+2*m*m)
  refine ⟨2*M+1,by omega,?_⟩
  intro c T S g
  obtain ⟨P,H,A,p,h,ec,et,_,_,noB,cost⟩ := pack_recording
    (fun I i => (genuine_iff.mp (g I i)).1) (fun I i => (genuine_iff.mp (g I i)).2)
    R k m d l Q hk hm hl
  refine ⟨P,H,p,h,?_⟩
  by_cases ht : 0 < T
  · have b := est A (by rw [et,ec];exact noB)
    rw [et] at b
    have e : T ≤ M*((holes S T).card + 1 + P.card + H.card) := by
      unfold M
      rw [mul_assoc]
      exact b.trans (Nat.mul_le_mul_left _ ((Nat.add_le_add_right cost 1).trans (price _ _ _ _ _)))
    have := B91.hole_pos ht g
    apply e.trans
    apply le_trans (Nat.mul_le_mul_left M (show (holes S T).card+1+P.card+H.card ≤
      2*((holes S T).card+P.card+H.card) by omega))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · omega

/-- B92 in the counting notation of §1, at every observation length.
The path and mixed-pattern maxima are computed separately. -/
theorem Clear.linear_all (clear : Clear R k m d l Q) (hk : 0 < k) (hm : 2 ≤ m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      T ≤ C * ((holes S T).card + packingNumber S R k + patternNumber c T S m d l Q) := by
  obtain ⟨C,pos,est⟩ := clear.pack hk hm hl
  refine ⟨C,pos,?_⟩
  intro c T S g
  obtain ⟨P,H,p,h,b⟩ := est c T S g
  have pc : P.card ≤ packingNumber S R k := le_sup (f:=Finset.card) (mem_packings.mpr p)
  have hc : H.card ≤ patternNumber c T S m d l Q :=
    le_sup (f:=Finset.card) (mem_patternPackings.mpr h)
  exact b.trans (Nat.mul_le_mul_left _ (by omega))

end
end Langton.F63.B92
