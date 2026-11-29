import ShortestHighway.Census.CallCore
import ShortestHighway.Census.Canonical

namespace Highway.Crossing.Prefix.Rows

/-- All short returns from the canonical configuration, with the length-104
continuations checked for admissible turn words. -/
def call (keep : Bool) (key : Key) : Option (List Key) :=
  (rawCall keep key).map (List.map canon)

theorem call_return {key B outs len}
    (ok : call true key = some outs) (real : Realizes key B) (short : len < 104)
    (inside : ∀ i<len, 0 ≤ (run (inlet B) i).pos.1) (outside : (run (inlet B) len).pos.1 < 0) :
    ∃ g ∈ outs, Realizes g (run (inlet B) len).board ∧ ∃ xs, g = canon xs := by
  obtain ⟨r, hu, h0, board⟩ := real
  cases hr : rawCall true key with
  | none => simp [call,hr] at ok
  | some raw =>
    simp [call,hr] at ok
    subst outs
    have stop : Stop (inlet B) len := ⟨by omega,inside,fun _ => outside,by omega⟩
    obtain ⟨xs,hm,r',hu',hb⟩ := (rawCall_sound hr stop rfl rfl board h0 hu).1 short rfl
    exact ⟨canon xs,List.mem_map.mpr ⟨xs,hm,rfl⟩, hb ▸ canon_sound xs r' hu',xs,rfl⟩

theorem call_terminal {key B outs keep} (ok : call keep key = some outs) (real : Realizes key B)
    (inside : ∀ i ≤ 104, 0 ≤ (run (inlet B) i).pos.1) :
    Census.endsOkay (Census.packReads (WordCriterion.readAt (inlet B)) 104) = true := by
  obtain ⟨r, hu, h0, board⟩ := real
  cases hr : rawCall keep key with
  | none => simp [call,hr] at ok
  | some raw =>
    have stop : Stop (inlet B) 104 :=
      ⟨by decide,fun i hi => inside i (by omega),by omega,fun _ => inside 104 (by decide)⟩
    exact (rawCall_sound hr stop rfl rfl board h0 hu).2 rfl

end Highway.Crossing.Prefix.Rows
