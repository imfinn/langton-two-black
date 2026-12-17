import Mathlib

/-! # Interval descent for periodic residues (four-rank draft, §6)

The bound holds at any fixed rank depth. A pair's cost can be infinite:
`small i j P` need never be assumed true at any P. An incoming edge to an
interval has its receiver in the interval and its donor outside.
-/
namespace Langton.F63.K4

/-- Hypotheses for the period descent. The preparation hypothesis comes
from running a role against the field of its unspent inputs. The shield
bound counts nested edges whose unspent sets are all periodic at cost P.
Both bounds may depend on P. -/
structure Descent (α : Type*) [LinearOrder α] (k : ℕ) where
  edge : α → α → Prop
  rank : α → α → ℕ
  small : α → α → ℕ → Prop
  earlier : ∀ {i j}, edge i j → i < j
  ranks : ∀ {i j}, edge i j → rank i j < k
  priority : ∀ {a b c d}, edge a b → edge c d →
    a ≤ c → c ≤ b → b ≤ d → (a < c ∨ b < d) → rank a b < rank c d
  enlarge : ∀ {i j P L}, P ≤ L → small i j P → small i j L
  prepared : ∀ B : ℕ, 0 < B → ∃ L : ℕ, ∀ i j, edge i j →
    (∀ a, edge a i → small a i B) → ¬ small i j L →
    ∃ h, edge i h ∧ h < j ∧ ∃ a, edge a h ∧ ¬ small a h B
  shields : ∀ P : ℕ, 0 < P → ∃ N : ℕ, ∀ (n : ℕ) (a b : Fin n → α),
    StrictMono a → Antitone b → (∀ t, edge (a t) (b t) ∧ small (a t) (b t) P) → n ≤ N

namespace Descent
variable {α : Type*} [LinearOrder α] {k : ℕ} (D : Descent α k)

private def Ready (q P : ℕ) (s : Set α) : Prop :=
  ∀ i j, j ∈ s → D.edge i j → (i ∉ s ∨ D.rank i j < q) → D.small i j P

private def Bound (q : ℕ) : Prop :=
  ∀ P : ℕ, 0 < P → ∃ L : ℕ, P ≤ L ∧ ∀ s : Set α, s.OrdConnected → D.Ready q P s →
    ∀ i j, i ∈ s → j ∈ s → D.edge i j → D.small i j L

private def Nest (P n : ℕ) (s : Set α) : Prop :=
  ∃ a b : Fin n → α, StrictMono a ∧ Antitone b ∧
    ∀ t, a t ∈ s ∧ b t ∈ s ∧ D.edge (a t) (b t) ∧ D.small (a t) (b t) P

private theorem prepend {P n : ℕ} {s : Set α} {i h : α}
    (sub : Set.Ioc i h ⊆ s) (hi : i ∈ s) (e : D.edge i h) (cost : D.small i h P)
    (ns : D.Nest P n (Set.Ioc i h)) : D.Nest P (n+1) s := by
  obtain ⟨a,b,ma,mb,f⟩ := ns
  refine ⟨Fin.cons (α:=fun _ => α) i a, Fin.cons (α:=fun _ => α) h b, ?_, ?_, ?_⟩
  · intro x y lt
    cases x using Fin.cases <;> cases y using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · omega
    · exact (f _).1.1
    · exact (Nat.not_lt_zero _ lt).elim
    · exact ma (Nat.lt_of_succ_lt_succ lt)
  · intro x y le
    cases x using Fin.cases <;> cases y using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact le_rfl
    · exact (f _).2.1.2
    · exact (Nat.not_succ_le_zero _ le).elim
    · exact mb (Nat.le_of_succ_le_succ le)
  · intro t
    cases t using Fin.cases with
    | zero => exact ⟨hi,sub ⟨D.earlier e,le_rfl⟩,e,cost⟩
    | succ t => exact ⟨sub (f t).1,sub (f t).2.1,(f t).2.2⟩

/-- Bounds on entering edges persist on shrinking down to an earlier buyer. -/
private theorem restrict {q P : ℕ} {s : Set α} {i h : α}
    (sub : Set.Ioc i h ⊆ s) (r : D.Ready q P s)
    (edge : D.edge i h) (lower : D.rank i h < q) : D.Ready q P (Set.Ioc i h) := by
  intro a c hc e disj
  apply r a c (sub hc) e
  right
  rcases disj with outside|low
  · have ac := D.earlier e
    have ch := hc.2
    have ai : a ≤ i := le_of_not_gt (fun ia => outside ⟨ia,ac.le.trans ch⟩)
    rcases ai.eq_or_lt with rfl|lt
    · rcases ch.eq_or_lt with rfl|lt
      · exact lower
      · exact (D.priority e edge le_rfl hc.1.le ch (.inr lt)).trans lower
    · exact (D.priority e edge ai hc.1.le ch (.inl lt)).trans lower
  · exact low

/-- Exceeding the threshold at rank q forces a shield of each requested depth n.
The smaller interval may have an unchanged upper end, but the donors strictly
increase. The protected costs keep their original bound P throughout. -/
private theorem force_nest {q P : ℕ} (next : D.Bound (q+1)) (pos : 0 < P) (n : ℕ) :
    ∃ L : ℕ, P ≤ L ∧ ∀ s : Set α, s.OrdConnected → D.Ready q P s →
      ∀ i j, i ∈ s → j ∈ s → D.edge i j → D.rank i j = q → ¬ D.small i j L →
      D.Nest P n s := by
  induction n with
  | zero =>
    refine ⟨P,le_rfl,?_⟩
    intro s _ _ i j hi hj e rank fail
    exact ⟨Fin.elim0,Fin.elim0,fun t => t.elim0,fun t => t.elim0,fun t => t.elim0⟩
  | succ n ih =>
    obtain ⟨L,pl,force⟩ := ih
    obtain ⟨B,lb,uniform⟩ := next L (pos.trans_le pl)
    have pb := pl.trans lb
    obtain ⟨M,find⟩ := D.prepared B (pos.trans_le pb)
    refine ⟨max P M,le_max_left _ _,?_⟩
    intro s intv r i j hi hj e ij bad
    have inputs : ∀ a, D.edge a i → D.small a i B := by
      intro a ai
      have lower := D.priority ai e (D.earlier ai).le le_rfl (D.earlier e).le (.inl (D.earlier ai))
      exact D.enlarge pb (r a i hi ai (.inr (lower.trans_eq ij)))
    obtain ⟨h,ih',hj',a,ah,fail⟩ := find i j e inputs
      (fun sm => bad (D.enlarge (le_max_right P M) sm))
    have lower := (D.priority ih' e le_rfl (D.earlier ih').le hj'.le (.inr hj')).trans_eq ij
    have sub : Set.Ioc i h ⊆ s :=
      fun _ ht => intv.out hi hj ⟨ht.1.le,ht.2.trans hj'.le⟩
    have hmem : h ∈ Set.Ioc i h := ⟨D.earlier ih',le_rfl⟩
    have rr := D.restrict sub r ih' lower
    apply D.prepend sub hi ih' (r _ _ (sub hmem) ih' (.inr lower))
    by_contra no
    have ready : D.Ready (q+1) L (Set.Ioc i h) := by
      intro u v hv uv disj
      by_cases hu : u ∈ Set.Ioc i h
      · have low := disj.resolve_left (not_not.mpr hu)
        by_cases eq : D.rank u v = q
        · exact of_not_not (fun bad' => no (force _ Set.ordConnected_Ioc rr u v hu hv uv eq bad'))
        · exact D.enlarge pl (rr _ _ hv uv (.inr (by omega)))
      · exact D.enlarge pl (rr _ _ hv uv (.inl hu))
    apply fail
    by_cases mem : a ∈ Set.Ioc i h
    · exact uniform _ Set.ordConnected_Ioc ready a h mem hmem ah
    · exact D.enlarge pb (rr _ _ hmem ah (.inl mem))

private theorem descend {q : ℕ} (next : D.Bound (q+1)) : D.Bound q := by
  intro P pos
  obtain ⟨N,protect⟩ := D.shields P pos
  obtain ⟨L,pl,force⟩ := D.force_nest next pos (N+1)
  obtain ⟨B,lb,uniform⟩ := next L (pos.trans_le pl)
  refine ⟨B,pl.trans lb,?_⟩
  intro s intv r
  apply uniform s intv
  intro i j hj e disj
  by_cases hi : i ∈ s
  · have low := disj.resolve_left (not_not.mpr hi)
    by_cases eq : D.rank i j = q
    · by_contra bad
      obtain ⟨a,b,ma,mb,f⟩ := force s intv r i j hi hj e eq bad
      exact Nat.not_succ_le_self N (protect _ a b ma mb (fun t => (f t).2.2))
    · exact D.enlarge pl (r _ _ hj e (.inr (by omega)))
  · exact D.enlarge pl (r _ _ hj e (.inl hi))

/-- A single finite threshold bounds every edge in the whole ordered system.
No uniform bound on the size of an interval of roles is assumed. -/
theorem bounded : ∃ P : ℕ, 0 < P ∧ ∀ i j, D.edge i j → D.small i j P := by
  have base : D.Bound k :=
    fun P _ => ⟨P,le_rfl,fun _ _ r i j _ hj e => r i j hj e (.inr (D.ranks e))⟩
  have zero : D.Bound 0 := Nat.decreasingInduction (motive:=fun q _ => D.Bound q)
    (fun _ _ next => D.descend next) base (Nat.zero_le k)
  obtain ⟨P,pos,uniform⟩ := zero 1 Nat.one_pos
  refine ⟨P,pos,?_⟩
  have r : D.Ready 0 1 Set.univ := by
    intro i j _ _ bad
    exact (bad.elim (fun h => h (Set.mem_univ i)) (Nat.not_lt_zero _)).elim
  exact fun i j e =>
    uniform Set.univ Set.ordConnected_univ r i j (Set.mem_univ _) (Set.mem_univ _) e

end Descent
end Langton.F63.K4
