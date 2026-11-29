import ShortestHighway.Census.Goal

/-! Admission certificates can be checked separately for each input board. Each
proof of a local entry covers the real return boards and terminal words possible
from it. The global induction does not compute a frontier or a hash table. -/
namespace Highway.Census.KernelContact

open Crossing WordCriterion

abbrev Board := Pos → Bool

/-- Prefixes with a specified maximum number of admissions. -/
def CoverageTo (limit : Nat) : Prop :=
  ∀ (k : Nat) (st : State), ShortReturns .east 0 1 k (masked .east 0 st.board) →
    k < limit → st.dir = .east → st.pos = (0,0) →
    (∀ i ≤ 104, 0 ≤ (run st i).pos.1) →
    endsOkay (packReads (readAt st) 104) = true

/-- A local proof for a particular entry in a layer of the certificate.
One key can represent any collection of real boards; all are checked. -/
structure Node {Key : Type} (Rep : Key → Board → Prop) (next : Key → Prop)
    (keep : Prop) (g : Key) : Prop where
  returns {B len} : keep → Rep g B → len < 104 →
    (∀ i<len, 0 ≤ (run (inlet B) i).pos.1) → (run (inlet B) len).pos.1 < 0 →
    ∃ g', next g' ∧ Rep g' (run (inlet B) len).board
  terminal {B} : Rep g B → (∀ i≤104, 0 ≤ (run (inlet B) i).pos.1) →
    endsOkay (packReads (readAt (inlet B)) 104) = true

/-- Assemble locally checked rows into a result for every real history. An
indexing predicate or a finite table can be used for the layers. -/
theorem coverage_of_nodes {Key : Type} {limit : Nat} (maximum : limit ≤ 13)
    (Rep : Key → Board → Prop) (layer : Nat → Key → Prop)
    (blank : ∃ g, layer 0 g ∧ Rep g (fun _ => false))
    (shift : ∀ {k g B y}, layer k g → Rep g B → y%2=0 → Rep g (rowShift y B))
    (nodes : ∀ {k g}, k < limit → layer k g →
      Node Rep (layer (k+1)) (k+1 < limit) g) : CoverageTo limit := by
  let R := fun k B => k < limit → ∃ g, layer k g ∧ Rep g B
  have init : R 0 (fun _ => false) := fun _ => blank
  have move (k B y) (even : y%2=0) (h : R k B) : R k (rowShift y B) := by
    intro lt
    obtain ⟨g,mem,real⟩ := h lt
    exact ⟨g,mem,shift mem real even⟩
  have ret (k B len) (_ : k < 12) (h : R k B) (short : len<104)
      (inside : ∀ i<len, 0 ≤ (run (inlet B) i).pos.1)
      (outside : (run (inlet B) len).pos.1 < 0) : R (k+1) (run (inlet B) len).board := by
    intro hk
    obtain ⟨g,mem,real⟩ := h (by omega)
    exact (nodes (by omega) mem).returns hk real short inside outside
  intro k st hist hk hd hp inner
  obtain ⟨g,mem,real⟩ := short_returns_induction (R:=R) init move ret hist (by omega) hk
  have same := terminal_right_view st hd hp inner
  have cert := (nodes hk mem).terminal real fun i hi => by rw [(same i hi).1]; exact inner i hi
  have agree (n : Nat) (hn : n ≤ 104) :
      packReads (readAt (inlet (masked .east 0 st.board))) n = packReads (readAt st) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [packReads,packReads,ih (by omega),(same n (by omega)).2.2]
  rw [agree 104 (by decide)] at cert
  exact cert

/-- A proof for a state may directly reference proofs for its successors.
After deduplication the resulting proof is a directed acyclic graph; global
membership checks on a large frontier are unnecessary. -/
def Safe {Key : Type} (Rep : Key → Board → Prop) : Nat → Key → Prop
  | 0, _ => True
  | n+1, g => Node Rep (Safe Rep n) (0<n) g

theorem step_safe {Key : Type} {Rep : Key → Board → Prop} {next : Key → Prop}
    {n g} (row : Node Rep next (0<n) g) (children : ∀ g', next g' → Safe Rep n g') :
    Safe Rep (n+1) g where
  returns active rep short inside outside := by
    obtain ⟨g',h,real⟩ := row.returns active rep short inside outside
    exact ⟨g',children _ h,real⟩
  terminal := row.terminal

theorem coverage_of_safe {Key : Type} {limit : Nat} (maximum : limit ≤ 13)
    {Rep : Key → Board → Prop} {root : Key} (blank : Rep root (fun _ => false))
    (shift : ∀ {g B y}, Rep g B → y%2=0 → Rep g (rowShift y B))
    (rootSafe : Safe Rep limit root) : CoverageTo limit := by
  apply coverage_of_nodes maximum Rep (fun k g => Safe Rep (limit-k) g)
    ⟨root,by simpa using rootSafe,blank⟩ (fun _ real even => shift real even)
  intro k g lt ready
  let n := limit-(k+1)
  have size : limit-k=n+1 := by dsimp [n]; omega
  rw [size] at ready
  constructor
  · intro B len active real short inside outside
    exact ready.returns (by dsimp [n]; omega) real short inside outside
  · exact ready.terminal

/-- One indexed record per distinct shape key. A record's rank is the earliest
admission at which the certificate proposes to use it. The induction checks
the rank inequalities as it follows real returns, so correctness imposes no
ordering, uniqueness, or perfect-hashing requirement on the stored table. -/
structure Catalog (Key : Type) where
  count : Nat
  key : Nat → Key
  rank : Nat → Nat

def Catalog.Member {Key} (t : Catalog Key) (budget : Nat) (g : Key) : Prop :=
  ∃ i, i<t.count ∧ t.rank i ≤ budget ∧ t.key i = g

theorem Catalog.member_at {Key} {t : Catalog Key} {i budget g}
    (bound : i<t.count) (level : t.rank i ≤ budget) (matchKey : t.key i = g) :
    t.Member budget g := ⟨i,bound,level,matchKey⟩

def Catalog.Row {Key} (t : Catalog Key) (Rep : Key → Board → Prop)
    (limit i : Nat) : Prop :=
  Node Rep (t.Member (t.rank i+1)) (t.rank i+1<limit) (t.key i)

/-- Every table record is checked once, including repeated keys produced by
returns at multiple budgets. The lookup witness of a return is an ordinary
numeric index followed by equality with the full key. -/
theorem Catalog.coverage {Key} {t : Catalog Key} {limit : Nat} (maximum : limit ≤ 13)
    {Rep : Key → Board → Prop} {root : Key} (start : t.Member 0 root)
    (blank : Rep root (fun _ => false))
    (shift : ∀ {g B y}, Rep g B → y%2=0 → Rep g (rowShift y B))
    (rows : ∀ i, i<t.count → t.Row Rep limit i) : CoverageTo limit := by
  apply coverage_of_nodes maximum Rep t.Member ⟨root,start,blank⟩ (fun _ real even => shift real even)
  intro k g hk mem
  obtain ⟨i,hi,hr,rfl⟩ := mem
  have row := rows _ hi
  constructor
  · intro B len active rep short inside outside
    obtain ⟨child,⟨j,hj,hjr,eq⟩,repr⟩ := row.returns (by omega) rep short inside outside
    exact ⟨child,⟨j,hj,by omega,eq⟩,repr⟩
  · exact row.terminal

/-- Simple assembly of page proofs. The intervals may be chosen to suit the
available memory. A partition gap prevents the final theorem from typechecking. -/
def Range (P : Nat → Prop) (lo len : Nat) : Prop :=
  ∀ i, lo≤i → i<lo+len → P i

theorem range_singleton {P : Nat → Prop} {lo} (p : P lo) : Range P lo 1 := by
  intro i h lohi
  have : i=lo := by omega
  exact this ▸ p

theorem range_append {P : Nat → Prop} {lo n m} (left : Range P lo n)
    (right : Range P (lo+n) m) : Range P lo (n+m) := by
  intro i h hi
  by_cases takeLeft : i<lo+n
  · exact left _ h takeLeft
  · exact right _ (by omega) (by omega)

theorem range_complete {P : Nat → Prop} {n} (all : Range P 0 n) :
    ∀ i, i<n → P i := by
  intro i hi
  exact all i (Nat.zero_le _) (by simpa using hi)

theorem full (h : CoverageTo 13) : PrefixCoverage := by
  intro k st hist budget
  exact h k st hist (by omega)

end Highway.Census.KernelContact
