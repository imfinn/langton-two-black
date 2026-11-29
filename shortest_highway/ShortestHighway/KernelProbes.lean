import ShortestHighway.KernelShift

namespace Highway.Census.KernelMacro
open KernelContact

theorem layout_perm {tile a ps qs} (h : ps.Perm qs) :
    layout tile a ps = layout tile a qs := by
  induction h generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih
  | swap x y zs => simp only [layout]; rw [swap_groups]
  | trans h k ih jh => exact ih.trans jh

/-- The order of independent groups does not affect any realized board. -/
def CompleteP (tile : Nat → Board) (goal : Board → Prop) (a : Board) (groups : List Nat)
    (eligible : Piece → Prop) : Prop :=
  ∀ ps : List Piece, (ps.map Prod.fst).Perm groups →
    (∀ z ∈ ps, z.2%2=0 ∧ eligible z) → goal (layout tile a ps)

theorem CompleteP.complete {tile goal a gs eligible}
    (h : CompleteP tile goal a gs eligible) : Complete tile goal a gs eligible :=
  fun ps eq => h ps (eq ▸ List.Perm.refl _)

def probeGuard (prior : Piece → Prop) (probes : List Piece) (z : Piece) : Prop :=
  prior z ∧ z ∉ probes

/-- A generator may emit contact placements in any order. At the first listed
placement actually present, fix one copy and pass all skipped exclusions to the
child. When no listed placement is present the untouched groups miss the whole
read mask, as long as every still-eligible contact was listed. -/
theorem complete_probes {tile goal a gs eligible} (seen : Board) (probes : List Piece)
    (cover : ∀ z : Piece, z.1 ∈ gs → z.2%2=0 → eligible z →
      (∃ p, seen p=true ∧ placedGroup tile z p=true) → z ∈ probes)
    (miss : ∀ ps : List Piece, (ps.map Prod.fst).Perm gs → (∀ z ∈ ps, z.2%2=0 ∧ eligible z) →
      (∀ z ∈ ps, ∀ p, seen p=true → placedGroup tile z p=false) → goal (layout tile a ps))
    (branch : ∀ before z after, probes=before++z::after → z.1 ∈ gs →
      CompleteP tile goal (addGroup tile a z) (gs.erase z.1) (probeGuard eligible before)) :
    CompleteP tile goal a gs eligible := by
  intro ps keys legal
  by_cases existsHit : ∃ z ∈ probes, z ∈ ps
  · have split (ls : List Piece) : (∃ z ∈ ls, z ∈ ps) →
        ∃ before z after, ls=before++z::after ∧ z∈ps ∧ ∀ b∈before, b∉ps := by
      induction ls with
      | nil => simp
      | cons x xs ih =>
        intro hx
        by_cases has : x ∈ ps
        · exact ⟨[],x,xs,rfl,has,by simp⟩
        · obtain ⟨z,hz,hp⟩ := hx
          have tail : z ∈ xs := (List.mem_cons.mp hz).resolve_left (fun eq => has (eq ▸ hp))
          obtain ⟨bef,q,aft,eq,mem,avoids⟩ := ih ⟨z,tail,hp⟩
          exact ⟨x::bef,q,aft,by simp [eq],mem,by
            intro b hb; rcases List.mem_cons.mp hb with rfl|hb
            · exact has
            · exact avoids b hb⟩
    obtain ⟨bef,z,aft,eq,hz,skipped⟩ := split probes existsHit
    have gm : z.1 ∈ gs := keys.mem_iff.mp (List.mem_map_of_mem hz)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hz
    rw [layout_move]
    apply branch bef z aft eq gm (l++r)
    · have ph := ((List.perm_middle (a:=z) (l₁:=l) (l₂:=r)).map Prod.fst).symm.trans keys
      exact (ph.trans (List.perm_cons_erase gm)).cons_inv
    · intro x mem
      have full : x ∈ l++z::r := by
        rcases List.mem_append.mp mem with h|h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      exact ⟨(legal x full).1,(legal x full).2,fun former => skipped x former full⟩
  · apply miss ps keys legal
    intro z hz p hp
    cases h : placedGroup tile z p with
    | false => rfl
    | true => exact False.elim (existsHit ⟨z,cover z (keys.mem_iff.mp (List.mem_map_of_mem hz))
        (legal z hz).1 (legal z hz).2 ⟨p,hp,h⟩,hz⟩)

end Highway.Census.KernelMacro
