import ShortestHighway.Census.Packed

namespace Highway.Census.Packed

/-- The standard Nat hash truncates to its least significant 64 bits. Finite
boards with a common first few cells can therefore all share one hash bucket.
Fold all limbs once per output state; equality still compares the full code. -/
structure LedgerKey where
  code : Nat
  fingerprint : UInt64
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq

instance : Hashable LedgerKey := ⟨LedgerKey.fingerprint⟩

private def hashLimbs : Nat → Nat → UInt64 → UInt64
  | 0, _, h => h
  | steps+1, n, h => hashLimbs steps (n >>> 64) (mixHash h n.toUInt64)

def ledgerKey (code : Nat) : LedgerKey :=
  ⟨code, hashLimbs (code.log2/64+1) code 0x9e3779b97f4a7c15⟩

def hashCall (keep : Bool) (key : LedgerKey) : Option (List LedgerKey) :=
  (packedCall keep key.code).map (List.map ledgerKey)

theorem hashed_coverage (verified : verifyLedger hashCall (ledgerKey 1) = true) : PrefixCoverage := by
  apply coverage_of_ledger hashCall (ledgerKey 1) (fun k => Well k.code) (fun k => Rep k.code)
    ?_ ?_ ?_ ?_ ?_ verified
  · exact ⟨[],by simp [ledgerKey,unpack,Crossing.Prefix.Rows.canon_nil]⟩
  · simpa [Rep,unpack,ledgerKey] using Crossing.Prefix.Rows.empty_realizes
  · rintro k B y ⟨xs,hxs⟩ real even
    simp only [Rep,hxs] at real ⊢
    exact Crossing.Prefix.Rows.realizes_shift real even
  · intro k B outs len ok real short inside outside
    cases hp : packedCall true k.code with
    | none => simp [hashCall,hp] at ok
    | some xs =>
      have mapEq : xs.map ledgerKey = outs := by simpa only [hashCall,hp,Option.map_some,Option.some.injEq] using ok
      obtain ⟨g,mem,rep,well⟩ := packed_return hp real short inside outside
      exact ⟨ledgerKey g,mapEq ▸ List.mem_map_of_mem mem,rep,well⟩
  · intro keep k B outs ok real inside
    cases hp : packedCall keep k.code with
    | none => simp [hashCall,hp] at ok
    | some _ => exact packed_terminal hp real inside

end Highway.Census.Packed
