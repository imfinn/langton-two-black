import Langton.B92Pack

/-!
# B92 §1. Arbitrary deep chains and the two palindromes

Forgetting the renewal teeth preserves disjointness of supports. Inside
each grid one may instead retain a whole list of teeth from a single
block. Appending it to the outer chain doubles the depth and gives an
exact palindrome in the chosen coordinate.
-/

namespace Langton.F63.B92
open Finset
noncomputable section
open Classical

variable {R k m d l Q T : ℕ} {c : State} {S : Finset V}

/-- A chain is indexed from the outermost version inward. The writer,
innermost duration and eraser margins separate all ordered endpoints. -/
def Chain (S : Finset V) (d l : ℕ) (f : Fin m → V) : Prop :=
  (∀ i, f i ∈ S ∧ (f i).w + l ≤ (f i).r) ∧
  ∀ i j, i < j → Encloses l (f i) (f j) ∧ d < sep (f i).site (f j).site

theorem Chain.injective {f : Fin m → V} (h : Chain S d l f) (hl : 0 < l) :
    Function.Injective f := by
  have ne (i j) (lt : i < j) : f i ≠ f j := by
    intro eq
    have := (h.2 i j lt).1.1
    rw [eq] at this
    omega
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun lt => ne j i lt eq.symm))
    (le_of_not_gt (fun lt => ne i j lt eq))

private theorem sep_swap (p q : Point) : sep p q = sep q p := by
  unfold sep
  omega

namespace Grid
variable {U : Motion} {O : Fin m → V} {Vt : Teeth m} {B q u}
    (g : Grid c T m d l S U O Vt B q u)
include g

theorem outer_chain : Chain S d l (fun i => O i.rev) := by
  constructor
  · intro i
    refine ⟨g.outer _,?_⟩
    have a := g.contains i.rev i true i
    have b := g.delayed i true i true i
    unfold Encloses at a
    change (O i.rev).w + l ≤ (O i.rev).r
    omega
  · intro i j lt
    have rev := Fin.rev_lt_rev.mpr lt
    refine ⟨g.chain _ _ rev,?_⟩
    exact lt_of_lt_of_le (g.geometry.progress _ _ rev true).1 (le_max_left _ _)

/-- For either coordinate and any chosen block, the concatenation gives
a strict chain of depth m+m whose first half mirrors the second. -/
theorem palindrome (j : Fin m) (b : Bool) :
    let f := Fin.append (fun i => O i.rev) (Vt j b)
    Chain S d l f ∧ ∀ i : Fin m,
      axis b (f (Fin.castAdd m i.rev)).site = axis b (f (Fin.natAdd m i)).site := by
  dsimp only
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left a =>
      rw [Fin.append_left]
      exact g.outer_chain.1 a
    | right a =>
      rw [Fin.append_right]
      exact ⟨g.inner _ _ _,g.delayed j b a b a⟩
  · intro a e
    cases a using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      cases e using Fin.addCases with
      | left t =>
        rw [Fin.append_left]
        exact fun lt => g.outer_chain.2 i t lt
      | right t =>
        rw [Fin.append_right]
        intro _
        refine ⟨g.contains _ _ _ _,?_⟩
        rw [sep_swap,g.place]
        exact g.geometry.away _ _ _ _
    | right i =>
      rw [Fin.append_right]
      cases e using Fin.addCases with
      | left t =>
        intro lt
        have : m + i.val < t.val := lt
        omega
      | right t =>
        rw [Fin.append_right]
        intro lt
        have lti := (Fin.natAdd_lt_natAdd_iff m).mp lt
        refine ⟨g.nested j b _ _ lti,?_⟩
        rw [g.place,g.place]
        exact g.geometry.apart _ _ _ _ _ (fun eq => lti.ne (congrArg Prod.snd eq))
  · intro i
    rw [Fin.append_left,Fin.append_right,Fin.rev_rev,g.place]
    exact (g.geometry.aligned j b i).symm

end Grid


/-- A family of pairwise disjoint exact supports of arbitrary chains. -/
def ChainPacking (S : Finset V) (m d l : ℕ) (P : Finset (Finset V)) : Prop :=
  (∀ W ∈ P, ∃ f : Fin m → V, Chain S d l f ∧ W = univ.image f) ∧
  ∀ W ∈ P, ∀ Z ∈ P, W ≠ Z → Disjoint W Z

def chainPackings (S : Finset V) (m d l : ℕ) :=
  S.powerset.powerset.filter (ChainPacking S m d l)

def chainNumber (S : Finset V) (m d l : ℕ) :=
  (chainPackings S m d l).sup Finset.card

theorem mem_chainPackings {P : Finset (Finset V)} :
    P ∈ chainPackings S m d l ↔ ChainPacking S m d l P := by
  rw [chainPackings,mem_filter,mem_powerset]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro W hw
  obtain ⟨f,chain,rfl⟩ := h.1 W hw
  apply mem_powerset.mpr
  intro I hi
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact (chain.1 i).1

theorem chain_maximum (S : Finset V) (m d l : ℕ) :
    ∃ P, ChainPacking S m d l P ∧ P.card = chainNumber S m d l := by
  have ne : (chainPackings S m d l).Nonempty :=
    ⟨∅,mem_chainPackings.mpr (by simp [ChainPacking])⟩
  obtain ⟨P,p,h⟩ := exists_max_image _ Finset.card ne
  exact ⟨P,mem_chainPackings.mp p,le_antisymm (le_sup (f:=Finset.card) p) (Finset.sup_le h)⟩

theorem Pattern.chain {W : Finset V} (p : Pattern c T m d l Q W) :
    ∃ f : Fin m → V, Chain W d l f := by
  rcases p with ⟨_,f,b,z,mem,nest⟩|⟨U,O,Vt,B,q,u,_,g,_⟩
  · refine ⟨f,fun i => ⟨(mem i).1,(mem i).2.2⟩,fun i j lt => ?_⟩
    obtain ⟨_,far,write,_,read⟩ := nest i j lt
    exact ⟨⟨write,read⟩,far⟩
  · exact ⟨_,g.outer_chain⟩

/-- Shrinking supports of disjoint patterns to their outer chains cannot
identify two supports, since every retained chain is nonempty. -/
theorem PatternPacking.chains {P : Finset (Finset V)} (p : PatternPacking c T S m d l Q P)
    (hm : 0 < m) : ∃ C, ChainPacking S m d l C ∧ C.card = P.card := by
  choose f hf using fun W : P => (p.1 W.val W.property).2.chain
  let support : P → Finset V := fun W => univ.image (f W)
  have sub (W : P) : support W ⊆ W.val := by
    intro I hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact ((hf W).1 i).1
  have apart (W Z : P) (ne : W ≠ Z) : Disjoint (support W) (support Z) :=
    Disjoint.mono (sub W) (sub Z) (p.2 _ W.property _ Z.property (fun e => ne (Subtype.ext e)))
  have inj : Function.Injective support := by
    intro W Z eq
    by_contra ne
    have hit : f W ⟨0,hm⟩ ∈ support W := mem_image_of_mem _ (mem_univ _)
    exact disjoint_left.mp (apart W Z ne) hit (eq ▸ hit)
  refine ⟨P.attach.image support,⟨?_,?_⟩,by rw [card_image_of_injective _ inj,card_attach]⟩
  · intro U u
    obtain ⟨W,_,rfl⟩ := mem_image.mp u
    exact ⟨f W,⟨fun i => ⟨(p.1 _ W.property).1 ((hf W).1 i).1,((hf W).1 i).2⟩,(hf W).2⟩,rfl⟩
  · intro U u V v ne
    obtain ⟨W,_,rfl⟩ := mem_image.mp u
    obtain ⟨Z,_,rfl⟩ := mem_image.mp v
    exact apart W Z (fun e => ne (congrArg support e))

theorem pattern_le_chain (c : State) (T : ℕ) (S : Finset V) (m d l Q : ℕ) (hm : 0 < m) :
    patternNumber c T S m d l Q ≤ chainNumber S m d l := by
  obtain ⟨P,p,pe⟩ := pattern_maximum c T S m d l Q
  obtain ⟨C,h,ce⟩ := p.chains hm
  rw [←pe,←ce]
  exact le_sup (f:=Finset.card) (mem_chainPackings.mpr h)

/-- The same all-length linear estimate using arbitrary chains. -/
theorem Clear.linear_chains (clear : Clear R k m d l Q) (hk : 0 < k) (hm : 2 ≤ m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      T ≤ C * ((holes S T).card + packingNumber S R k + chainNumber S m d l) := by
  obtain ⟨C,pos,est⟩ := clear.linear_all hk hm hl
  exact ⟨C,pos,fun c T S g => (est c T S g).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (pattern_le_chain c T S m d l Q (by omega)) _))⟩

end
end Langton.F63.B92
