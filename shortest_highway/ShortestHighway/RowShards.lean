import ShortestHighway.OracleRows

namespace Highway.Crossing.Prefix.Rows

def shard (K : Nat) (depth : Int) : Nat → List Bool → Nat → Option (Cell × Dir) → List Cell → List Rel → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, path, k, none, xs, den =>
    if k = K then true else
      shard K depth fuel path (k+1) (some (⟨0,0,0⟩,.east)) (xs.map (liftCell shift)) (den.map (liftRel shift))
  | fuel+1, path, k, some (p,d), xs, den =>
    if depth ≤ p.x then false else
    match read den p xs with
    | .color b =>
      let d' := d.turn b
      let q := moved d' p
      shard K depth fuel path k (if q.x < 0 then none else some (q,d')) (toggle p xs) den
    | .ask e =>
      let f := merge e
      let den' := den.map (liftRel f)
      match path with
      | [] => (impossible den' || shard K depth fuel [] k (some (liftCell f p,d)) (xs.map (liftCell f)) den') &&
          shard K depth fuel [] k (some (p,d)) xs (e::den)
      | true::rest => impossible den' || shard K depth fuel rest k (some (liftCell f p,d)) (xs.map (liftCell f)) den'
      | false::rest => shard K depth fuel rest k (some (p,d)) xs (e::den)

theorem empty_shard (K depth fuel k pos xs den) :
    shard K depth fuel [] k pos xs den = check K depth fuel k pos xs den := by
  induction fuel generalizing k pos xs den with
  | zero => rfl
  | succ fuel ih =>
    cases pos with
    | none => simp only [shard,check,ih]
    | some pair =>
      obtain ⟨p,d⟩ := pair
      cases h : read den p xs <;> simp only [shard,check,h,ih]

theorem join_shards (K depth fuel path k pos xs den) :
    (shard K depth fuel (path++[true]) k pos xs den &&
      shard K depth fuel (path++[false]) k pos xs den) =
      shard K depth fuel path k pos xs den := by
  induction fuel generalizing path k pos xs den with
  | zero => rfl
  | succ fuel ih =>
    cases pos with
    | none =>
      by_cases h : k=K <;> simp [shard,h,ih]
    | some pair =>
      obtain ⟨p,d⟩ := pair
      by_cases h : depth ≤ p.x
      · simp [shard,h]
      cases hr : read den p xs with
      | color b => simp only [shard,h,ite_false,hr,ih]
      | ask e =>
        cases path with
        | nil => simp [shard,h,hr]
        | cons b rest =>
          cases b <;> simp only [List.cons_append,shard,h,ite_false,hr]
          · exact ih ..
          · cases he : impossible (den.map (liftRel (merge e))) <;> simp [ih]

theorem shard_pair {K depth fuel path k pos xs den}
    (l : shard K depth fuel (path++[true]) k pos xs den = true)
    (r : shard K depth fuel (path++[false]) k pos xs den = true) :
    shard K depth fuel path k pos xs den = true := by
  rw [← join_shards,l,r]; rfl

end Highway.Crossing.Prefix.Rows
