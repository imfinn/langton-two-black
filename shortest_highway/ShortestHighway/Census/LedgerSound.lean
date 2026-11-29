import ShortestHighway.Census.Goal
import ShortestHighway.Census.BreadthFirst

namespace Highway.Census

open Crossing WordCriterion

/-- Finite thirteen-layer enumeration, beginning with a single blank key. -/
def verifyLedger {Key : Type} [BEq Key] [Hashable Key]
    (call : BreadthFirst.Call Key) (blank : Key) : Bool :=
  BreadthFirst.verify call 13 (Std.HashSet.ofList [blank])

/-- One-call soundness plus successful finite enumeration implies coverage of
all thirteen-entry terminal prefixes of the true, unbounded half-plane oracle. -/
theorem coverage_of_ledger {Key : Type} [BEq Key] [Hashable Key] [LawfulBEq Key]
    (call : BreadthFirst.Call Key) (blank : Key) (Well : Key → Prop)
    (Rep : Key → (Pos → Bool) → Prop) (empty_valid : Well blank)
    (empty_rep : Rep blank (fun _ => false))
    (shifted : ∀ {key B y}, Well key → Rep key B → y%2=0 → Rep key (rowShift y B))
    (closed : ∀ {key B xs len}, call true key = some xs → Rep key B → len < 104 →
      (∀ i<len, 0 ≤ (run (inlet B) i).pos.1) → (run (inlet B) len).pos.1 < 0 →
      ∃ g ∈ xs, Rep g (run (inlet B) len).board ∧ Well g)
    (terminal : ∀ {keep key B xs}, call keep key = some xs → Rep key B →
      (∀ i≤104, 0 ≤ (run (inlet B) i).pos.1) →
      endsOkay (packReads (readAt (inlet B)) 104) = true)
    (ok : verifyLedger call blank = true) : PrefixCoverage := by
  let first := Std.HashSet.ofList [blank]
  let R := fun (k : Nat) (B : Pos → Bool) =>
    ∃ g ∈ BreadthFirst.frontier call first k, Rep g B ∧ Well g
  have initial : R 0 (fun _ => false) :=
    ⟨blank, Std.HashSet.mem_ofList.mpr (by simp), empty_rep, empty_valid⟩
  have shift (k B y) (even : y%2=0) (h : R k B) : R k (rowShift y B) := by
    obtain ⟨g,hg,hr,hw⟩ := h
    exact ⟨g,hg,shifted hw hr even,hw⟩
  have ret (k B len) (hk : k<12) (hb : R k B) (hl : len<104)
      (inside : ∀ i<len, 0 ≤ (run (inlet B) i).pos.1)
      (exit : (run (inlet B) len).pos.1 < 0) : R (k+1) (run (inlet B) len).board := by
    obtain ⟨g,hg,hr,_⟩ := hb
    obtain ⟨xs,hx,hall⟩ := BreadthFirst.successors ok hk hg
    obtain ⟨g',mem,rep,well⟩ := closed hx hr hl inside exit
    exact ⟨g',hall _ mem,rep,well⟩
  intro k st hist hk hd hp inside
  obtain ⟨g,hg,hr,_⟩ := short_returns_induction (R:=R) initial shift ret hist (by omega)
  obtain ⟨xs,hx⟩ := BreadthFirst.terminal ok (by omega) hg
  have same := terminal_right_view st hd hp inside
  have sim := terminal hx hr (fun i hi => by rw [(same i hi).1]; exact inside i hi)
  have agree (n : Nat) (hn : n ≤ 104) :
      packReads (readAt (inlet (masked .east 0 st.board))) n = packReads (readAt st) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [packReads,packReads,ih (by omega),(same n (by omega)).2.2]
  rw [agree _ (by decide)] at sim
  exact sim

end Highway.Census
