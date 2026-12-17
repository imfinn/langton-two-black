import Mathlib

/-!
# Restriction in both role distance and physical space

With at most two neighbors at every role, each positive distance shell
has at most two roles. A bound on visits at a fixed role and site thus
gives a cubic upper bound on joint balls. The argument for choosing a
small boundary works with natural numbers, so no limiting law is needed
to use the resulting finite cut.
-/

namespace Langton.F63.K4

open Finset Filter

variable {α β : Type*}

/-- Undirected distance at most r, allowing self steps. -/
def Reach (M : α → α → Prop) (a : α) : ℕ → α → Prop
  | 0, y => y = a
  | r+1, y => Reach M a r y ∨ ∃ z, Reach M a r z ∧ M z y

variable {M : α → α → Prop} {a c : α} {r s : ℕ}

theorem Reach.refl (M : α → α → Prop) (a : α) (r : ℕ) : Reach M a r a := by
  induction r with
  | zero => exact rfl
  | succ r ih => exact Or.inl ih

theorem Reach.mono (h : Reach M a r c) (le : r ≤ s) : Reach M a s c := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private def Shell (M : α → α → Prop) (a : α) (r : ℕ) (c : α) :=
  Reach M a (r+1) c ∧ ¬ Reach M a r c

private theorem pred_shell (h : Shell M a (r+1) c) :
    ∃ y, Shell M a r y ∧ M y c := by
  obtain ⟨y,k,l⟩ := (show Reach M a (r+1) c ∨ _ from h.1).resolve_left h.2
  exact ⟨y,⟨k,fun b => h.2 (.inr ⟨y,b,l⟩)⟩,l⟩

private theorem shell_slots (sym : ∀ ⦃a b⦄, M a b → M b a)
    (deg : ∀ a, ∃ f : {b // M a b} → Fin 2, Function.Injective f)
    (a : α) (r : ℕ) :
    ∃ f : {b // Shell M a r b} → Fin 2, Function.Injective f := by
  induction r with
  | zero =>
    obtain ⟨f,hf⟩ := deg a
    have edge (b : {b // Shell M a 0 b}) : M a b.val := by
      rcases b.property.1 with e|⟨z,e,l⟩
      · exact (b.property.2 e).elim
      · exact (show z = a from e) ▸ l
    exact ⟨fun b => f ⟨b.val,edge b⟩,fun _ _ e => by have ne := congrArg Subtype.val (hf e); exact Subtype.ext ne⟩
  | succ r ih =>
    obtain ⟨f,hf⟩ := ih
    have pred (b : {b // Shell M a (r+1) b}) :
        ∃ y : {y // Shell M a r y}, M y.val b.val := by
      obtain ⟨y,h,k⟩ := pred_shell b.property
      exact ⟨⟨y,h⟩,k⟩
    choose prev edge using pred
    refine ⟨fun b => f (prev b),?_⟩
    intro b c eq
    have e := hf eq
    have right := edge c
    rw [← e] at right
    have h := (prev b).property
    obtain ⟨z,k,j⟩ := (show Reach M a r (prev b).val ∨ _ from h.1).resolve_left h.2
    obtain ⟨g,hg⟩ := deg (prev b).val
    have diff (t : {t // Shell M a (r+1) t}) (l : M (prev b).val t.val) :
        g ⟨t.val,l⟩ ≠ g ⟨z,sym j⟩ := by
      intro equal
      have yz : t.val = z := congrArg Subtype.val (hg equal)
      exact t.property.2 (yz.symm ▸ k.mono (Nat.le_succ r))
    have u := diff b (edge b)
    have v := diff c right
    have same : g ⟨b.val,edge b⟩ = g ⟨c.val,right⟩ := by omega
    have ne := congrArg Subtype.val (hg same)
    exact Subtype.ext ne

/-- Cardinality and membership for one ball in the role graph. -/
theorem role_ball (sym : ∀ ⦃a b⦄, M a b → M b a)
    (deg : ∀ a, ∃ f : {b // M a b} → Fin 2, Function.Injective f)
    (a : α) (r : ℕ) :
    ∃ A : Finset α, (∀ y, y ∈ A ↔ Reach M a r y) ∧ A.card ≤ 2*r+1 := by
  classical
  induction r with
  | zero => exact ⟨{a},by simp [Reach]⟩
  | succ r ih =>
    obtain ⟨A,g,small⟩ := ih
    obtain ⟨f,inj⟩ := shell_slots sym deg a r
    have fin : {b | Shell M a r b}.Finite :=
      Set.finite_coe_iff.mp (Finite.of_injective f inj)
    have size : fin.toFinset.card ≤ 2 := by
      have emb := Fintype.card_le_of_injective
        (fun b : ↥fin.toFinset => f ⟨b.val,fin.mem_toFinset.mp b.property⟩)
        (fun _ _ e => by have ne := congrArg Subtype.val (inj e); exact Subtype.ext ne)
      simpa using emb
    refine ⟨A ∪ fin.toFinset,?_,(card_union_le _ _).trans (by omega)⟩
    intro y
    rw [mem_union,g,fin.mem_toFinset]
    exact ⟨fun h => h.elim (fun b => b.mono (Nat.le_succ r)) (fun b => b.1),
      fun h => or_iff_not_imp_left.mpr fun b => ⟨h,b⟩⟩

/-- Physical sup distance at most r. -/
def Near (p q : ℤ × ℤ) (r : ℕ) :=
  (p.1 - q.1).natAbs ≤ r ∧ (p.2 - q.2).natAbs ≤ r

/-- Membership in the simultaneous restriction. -/
def Inside (M : α → α → Prop) (role : β → α) (site : β → ℤ × ℤ) (b : β) (r : ℕ) (i : β) :=
  Reach M (role b) r (role i) ∧ Near (site i) (site b) r

variable {role : β → α} {site : β → ℤ × ℤ} {b i j : β}

theorem Near.mono {p q : ℤ × ℤ} (h : Near p q r) (le : r ≤ s) : Near p q s :=
  ⟨h.1.trans le,h.2.trans le⟩

theorem Inside.mono (h : Inside M role site b r i) (le : r ≤ s) :
    Inside M role site b s i := ⟨h.1.mono le,h.2.mono le⟩

/-- Handles calendar moves (unchanged role), and actual middle-rank
mates (unchanged site), with one statement. -/
theorem Inside.move (h : Inside M role site b r i)
    (link : role i = role j ∨ M (role i) (role j)) (step : Near (site j) (site i) 1) :
    Inside M role site b (r+1) j := by
  refine ⟨?_,?_⟩
  · rcases link with e|e
    · exact Or.inl (e ▸ h.1)
    · exact Or.inr ⟨_,h.1,e⟩
  · have := h.2
    unfold Near at *
    omega

private theorem poly_lt (B : ℕ) : ∃ i : ℕ, 1 ≤ i ∧ B * i^3 < 2^i := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)).const_mul (B : ℝ)
  rw [mul_zero] at h
  obtain ⟨i,hi,small⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (h.eventually_lt_const (by norm_num : (0:ℝ) < 1))).exists
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at small
  exact ⟨i,hi,by exact_mod_cast small⟩

/-- If every step has too large a boundary, each block of 2(n+1)
steps at least doubles the sample size once it reaches that scale. -/
private theorem doubling (n i N : ℕ) (f : ℕ → ℕ)
    (mono : Monotone f)
    (fail : ∀ j, j+1 ≤ N → f (j+1) ≤ n*(f (j+1)-f j+1))
    (large : 2*(n+1) ≤ f i) (room : i+2*(n+1) ≤ N) :
    2*f i ≤ f (i+2*(n+1)) := by
  let L := 2*(n+1)
  have series (t : ℕ) (ht : t ≤ L) : t*f i + L*f i ≤ L*f (i+t) := by
    induction t with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have a := mono (show i ≤ i+k by omega)
      have b := mono (show i+k ≤ i+k+1 by omega)
      have c := fail (i+k) (by omega)
      have bound : f i + L*f (i+k) ≤ L*f (i+k+1) := by
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_left_distrib] at c
        have bc : n * f (i+k) ≤ n * f (i+k+1) := Nat.mul_le_mul_left n b
        unfold L
        have c2 : f (i+k+1) + n * f (i+k) ≤ n * f (i+k+1) + n := by omega
        linarith only [c2,large,a,b]
      rw [Nat.succ_mul,← Nat.add_assoc]
      omega
  have grow : L * (2 * f i) ≤ L * f (i+L) := by
    simpa only [two_mul,mul_add] using series L le_rfl
  exact Nat.le_of_mul_le_mul_left grow (by unfold L;omega)

private theorem radius_exists (m n : ℕ) : ∃ N : ℕ, ∀ f : ℕ → ℕ,
    Monotone f → (∀ i, i ≤ N → i+1 ≤ f i) → f N ≤ m*(2*N+1)^3 →
    ∃ i, i+1 ≤ N ∧ n*(f (i+1)-f i+1) < f (i+1) := by
  let L := 2*(n+1)
  obtain ⟨t,ht,big⟩ := poly_lt (m*(4*L+1)^3)
  let N := (t+1)*L
  refine ⟨N,?_⟩
  intro f mono lo hi
  by_contra! bad
  have grow (u : ℕ) (hu : u ≤ t) : 2^u ≤ f ((u+1)*L) := by
    induction u with
    | zero =>
      have h := lo L (by unfold N; rw [Nat.add_mul,one_mul];omega)
      simpa using (by omega : 1 ≤ f L)
    | succ u ih =>
      have room : (u+1)*L+L ≤ N := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hu)
      have start : L ≤ f ((u+1)*L) := by
        have := lo ((u+1)*L) (by omega)
        rw [Nat.add_mul,one_mul] at *
        omega
      rw [pow_succ',Nat.succ_mul (u+1)]
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (doubling n _ N f mono bad start room)
  have size : 2*N+1 ≤ (4*L+1)*t := by unfold N; nlinarith
  have upper := hi.trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_left size 3))
  rw [mul_pow,← mul_assoc] at upper
  exact (not_le.mpr big) ((grow t le_rfl).trans upper)

/-- A universal radius, independent of the graph and of all registrations. -/
noncomputable def radius (m n : ℕ) := (radius_exists m n).choose

theorem small_boundary (m n : ℕ) (f : ℕ → ℕ)
    (mono : Monotone f) (lo : ∀ i, i ≤ radius m n → i+1 ≤ f i)
    (hi : f (radius m n) ≤ m*(2*radius m n+1)^3) :
    ∃ i, i+1 ≤ radius m n ∧ n*(f (i+1)-f i+1) < f (i+1) :=
  (radius_exists m n).choose_spec f mono lo hi

/-- At most m landing dates per (role, site) in the relevant product. -/
def Traffic (M : α → α → Prop) (role : β → α) (site : β → ℤ × ℤ)
    (b : β) (N m : ℕ) : Prop :=
  ∀ a p, Reach M (role b) N a → Near p (site b) N →
    ∃ f : {i // role i = a ∧ site i = p} → Fin m, Function.Injective f

variable {m N : ℕ}

/-- Restrict to the radius-N cylinder in the graph and in the lattice.
Role, offsets and a visit number give a faithful code for every call. -/
theorem volume (sym : ∀ ⦃a b⦄, M a b → M b a)
    (deg : ∀ a, ∃ f : {b // M a b} → Fin 2, Function.Injective f)
    (traffic : Traffic M role site b N m) :
    ∃ A : Finset β, (∀ i, i ∈ A ↔ Inside M role site b N i) ∧
      A.card ≤ m*(2*N+1)^3 := by
  classical
  obtain ⟨roles,mem,small⟩ := role_ball sym deg (role b) N
  let X := Icc ((site b).1 - N) ((site b).1 + N)
  let Y := Icc ((site b).2 - N) ((site b).2 + N)
  let A := {i | Inside M role site b N i}
  choose slot inj using traffic
  let R (i : ↥A) : ↥roles := ⟨role i, (mem _).mpr i.property.1⟩
  let L (i : ↥A) : ↥X := ⟨(site i).1, mem_Icc.mpr (by have := i.property.2.1; omega)⟩
  let H (i : ↥A) : ↥Y := ⟨(site i).2, mem_Icc.mpr (by have := i.property.2.2; omega)⟩
  let Z (i : ↥A) : Fin m := slot (role i) (site i) i.property.1 i.property.2 ⟨i,rfl,rfl⟩
  let code (i : ↥A) := (Z i,R i,L i,H i)
  have same (i : ↥A) (a : α) (p : ℤ × ℤ) (hr : role i = a) (hs : site i = p)
      (u : Reach M (role b) N a) (v : Near p (site b) N) :
      Z i = slot a p u v ⟨i,hr,hs⟩ := by subst a p; rfl
  have embedding : Function.Injective code := by
    intro i j e
    simp only [code,Prod.mk.injEq] at e
    have ra : role j = role i := congrArg Subtype.val e.2.1.symm
    have pa : site j = site i :=
      Prod.ext (congrArg Subtype.val e.2.2.1.symm) (congrArg Subtype.val e.2.2.2.symm)
    have eq := inj _ _ i.property.1 i.property.2
      (show slot _ _ i.property.1 i.property.2 ⟨i,rfl,rfl⟩ = _ from
        e.1.trans (same j _ _ ra pa i.property.1 i.property.2))
    have val := congrArg Subtype.val eq
    exact Subtype.ext val
  have fin : A.Finite := Set.finite_coe_iff.mp (Finite.of_injective code embedding)
  refine ⟨fin.toFinset,fun _ => fin.mem_toFinset,?_⟩
  have bound := Fintype.card_le_of_injective
    (fun i : ↥fin.toFinset => code ⟨i.val,fin.mem_toFinset.mp i.property⟩)
    (fun _ _ e => by have ne := congrArg Subtype.val (embedding e); exact Subtype.ext ne)
  have cx : X.card = 2*N+1 := by unfold X; rw [Int.card_Icc]; omega
  have cy : Y.card = 2*N+1 := by unfold Y; rw [Int.card_Icc]; omega
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,cx,cy] at bound
  exact bound.trans (by gcongr; nlinarith [Nat.mul_le_mul_right ((2*N+1)*(2*N+1)) small])

/-- The inner and outer sets differ by a shell with vanishing relative
size. Each call of the inner set has its one-step neighbors in the
outer set by `Inside.move`. The extra unit allows charging endpoints. -/
theorem crop (sym : ∀ ⦃a b⦄, M a b → M b a)
    (deg : ∀ a, ∃ f : {b // M a b} → Fin 2, Function.Injective f)
    (m n : ℕ) (traffic : Traffic M role site b (radius m n) m)
    (walk : ∃ w : ℕ → β, Function.Injective w ∧
      ∀ t, role (w t) = role b ∧ Near (site (w t)) (site b) t) :
    ∃ (r : ℕ) (I O : Finset β), r+1 ≤ radius m n ∧
      (∀ i, i ∈ I ↔ Inside M role site b r i) ∧
      (∀ i, i ∈ O ↔ Inside M role site b (r+1) i) ∧
      I ⊆ O ∧ n*(O.card-I.card+1) < O.card := by
  classical
  obtain ⟨A,mem,bound⟩ := volume sym deg traffic
  let S (r : ℕ) := A.filter (Inside M role site b r)
  have spec (r : ℕ) (h : r ≤ radius m n) (i : β) : i ∈ S r ↔ Inside M role site b r i := by
    rw [show S r = A.filter (Inside M role site b r) from rfl,mem_filter]
    exact ⟨And.right,fun k => ⟨(mem _).mpr (k.mono h),k⟩⟩
  have mono : Monotone S := by
    intro r t h
    intro i hi
    obtain ⟨k,p⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨k,Inside.mono p h⟩
  have lower (r : ℕ) (h : r ≤ radius m n) : r+1 ≤ (S r).card := by
    obtain ⟨w,inj,steps⟩ := walk
    rw [← card_range (r+1)]
    apply card_le_card_of_injOn w _ inj.injOn
    intro i hi
    have le : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (spec r h _).mpr ⟨by rw [(steps i).1]; exact Reach.refl _ _ _,(steps i).2.mono le⟩
  obtain ⟨r,le,thin⟩ := small_boundary m n (fun r => (S r).card)
    (fun _ _ h => card_le_card (mono h)) lower ((card_filter_le _ _).trans bound)
  exact ⟨r,S r,S (r+1),le,spec r (by omega),spec _ le,mono (Nat.le_succ _),thin⟩

end Langton.F63.K4
