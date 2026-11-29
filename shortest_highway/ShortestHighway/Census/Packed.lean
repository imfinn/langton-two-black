import ShortestHighway.Census.Calls
import ShortestHighway.Census.LedgerSound

namespace Highway.Census.Packed
open Crossing Crossing.Prefix.Rows

/-- A leading sentinel distinguishes the empty list. Each 21-bit digit
    stores an x coordinate, a normalized row and an independent origin id.
    Unrepresentable keys cause verification to fail. -/
private def digit (q : Cell) : Nat := q.x.toNat + 64*(q.y.toNat + 2048*q.id)

def encode : Key → Option Nat
  | [] => some 1
  | q::qs =>
    if 0 ≤ q.x ∧ q.x < 64 ∧ 0 ≤ q.y ∧ q.y < 2048 ∧ q.id < 16 then
      (encode qs).map fun n => 2097152*n + digit q
    else none

def unpack (n : Nat) : Key :=
  if h : 2097152 ≤ n then
    {x := (n%64 : Nat), id := (n/131072)%16, y := ((n/64)%2048 : Nat)} :: unpack (n/2097152)
  else []
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem encode_sound {xs : Key} {n : Nat} (h : encode xs = some n) :
    0 < n ∧ unpack n = xs := by
  induction xs generalizing n with
  | nil => simp [encode] at h; subst n; exact ⟨by decide, by rw [unpack]; decide⟩
  | cons c cs ih =>
    simp only [encode] at h
    split at h
    · rename_i fit
      cases ht : encode cs with
      | none => simp [ht] at h
      | some t =>
        obtain ⟨pos,tail⟩ := ih ht
        simp [ht,digit] at h
        have big : 2097152 ≤ n := by omega
        have e : n/2097152 = t := by omega
        rw [unpack,dif_pos big,e,tail]
        refine ⟨by omega,congrArg (· :: cs) ?_⟩
        obtain ⟨cx,ci,cy⟩ := c
        simp only [Cell.mk.injEq] at *
        exact ⟨by omega,by omega,by omega⟩
    · contradiction

private def collect : List Key → Option (List Nat)
  | [] => some []
  | x::xs => do
    let h ← encode x
    let rest ← collect xs
    return h::rest

private theorem collect_mem {xs ns x} (h : collect xs = some ns) (mem : x ∈ xs) :
    ∃ n ∈ ns, unpack n = x := by
  induction xs generalizing ns with
  | nil => contradiction
  | cons a as ih =>
    cases ea : encode a <;> cases tail : collect as <;> simp [collect,ea,tail] at h
    rename_i n ns'
    subst ns
    cases List.mem_cons.mp mem with
    | inl e => exact ⟨n,by simp, (encode_sound ea).2.trans e.symm⟩
    | inr e =>
      obtain ⟨m,hm,hx⟩ := ih tail e
      exact ⟨m,by simp [hm],hx⟩

def packedCall (keep : Bool) (key : Nat) : Option (List Nat) :=
  (call keep (unpack key)).bind collect

def Well (key : Nat) : Prop := ∃ xs, unpack key = canon xs
def Rep (key : Nat) := Realizes (unpack key)

theorem packed_return {key B outs len} (ok : packedCall true key = some outs) (real : Rep key B)
    (short : len < 104) (inside : ∀ i<len, 0 ≤ (run (inlet B) i).pos.1)
    (outside : (run (inlet B) len).pos.1 < 0) :
    ∃ g ∈ outs, Rep g (run (inlet B) len).board ∧ Well g := by
  cases ec : call true (unpack key) with
  | none => simp [packedCall,ec] at ok
  | some ks =>
    have hk : collect ks = some outs := by simpa [packedCall,ec] using ok
    obtain ⟨x,mem,rep,shape⟩ := call_return ec real short inside outside
    obtain ⟨n,hm,eq⟩ := collect_mem hk mem
    exact ⟨n,hm,by simpa [Rep,eq] using rep,by simpa [Well,eq] using shape⟩

theorem packed_terminal {key B outs keep} (ok : packedCall keep key = some outs) (real : Rep key B)
    (inside : ∀ i≤104, 0 ≤ (run (inlet B) i).pos.1) :
    endsOkay (packReads (WordCriterion.readAt (inlet B)) 104) = true := by
  cases ec : call keep (unpack key) with
  | none => simp [packedCall,ec] at ok
  | some ks => exact call_terminal ec real inside

theorem coverage (verified : verifyLedger packedCall 1 = true) : PrefixCoverage := by
  apply coverage_of_ledger packedCall 1 Well Rep _ _ _ packed_return packed_terminal verified
  · exact ⟨[],by rw [unpack,canon_nil]; decide⟩
  · simpa [Rep,unpack] using empty_realizes
  · intro k B y well rep hy
    obtain ⟨xs,hxs⟩ := well
    simp only [Rep,hxs] at rep ⊢
    exact realizes_shift rep hy

end Highway.Census.Packed
