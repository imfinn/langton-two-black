import ShortestHighway.KernelTile

namespace Highway.Census.KernelMacro
open KernelContact

private theorem reorder {ps : List Piece} {gs : List Nat}
    (h : (ps.map Prod.fst).Perm gs) : ∃ qs, ps.Perm qs ∧ qs.map Prod.fst = gs := by
  induction gs generalizing ps with
  | nil =>
    have len := h.length_eq
    cases ps <;> simp_all
  | cons g gs ih =>
    have has : g ∈ ps.map Prod.fst := h.mem_iff.mpr (by simp)
    obtain ⟨z,hz,gEq⟩ := List.mem_map.mp has
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hz
    have moved := List.perm_middle (a:=z) (l₁:=l) (l₂:=r)
    have k := (moved.map Prod.fst).symm.trans h
    simp only [List.map_cons,gEq] at k
    obtain ⟨tail,p,eq⟩ := ih k.cons_inv
    exact ⟨z::tail,moved.trans (p.cons _), by simp [eq,gEq]⟩

theorem shapeRep_of_perm {tile ps key}
    (ids : (ps.map Prod.fst).Perm key) (even : ∀ z ∈ ps, z.2%2=0) :
    ShapeRep tile key (layout tile (fun _=>false) ps) := by
  obtain ⟨qs,perm,eq⟩ := reorder ids
  exact ⟨qs,eq,fun z hz => even z (perm.mem_iff.mpr hz),layout_perm perm⟩

/-- Validate the complete child key after a return. Its optional additional
group has exactly the normalized bitmap of the changed concrete board. -/
def returnsOK (compact : Nat → Nat) (cat : Catalog (List Nat)) (budget : Nat)
    (groups : List Nat) (after : Nat) (target : Option Nat) (delta : Int) (add : Option Nat) : Bool :=
  match target with
  | none => false
  | some i =>
    decide (i<cat.count ∧ cat.rank i≤budget) &&
      match add with
      | none => (after==0) && (cat.key i==groups)
      | some j =>
        let key := cat.key i
        let g := key[j]?.getD 0
        decide (j<key.length ∧ delta%2=0 ∧ -128≤delta ∧ delta≤96) &&
          ((key.erase g)==groups) && (slide (bitmap (compact g)) delta == after)

theorem returnsOK_sound {compact cat budget groups mask target d add ps}
    (ok : returnsOK compact cat budget groups mask target d add=true)
    (ids : (ps.map Prod.fst).Perm groups) (even : ∀ z ∈ ps, z.2%2=0) :
    ∃ key, cat.Member budget key ∧ ShapeRep (fun g => pixel (bitmap (compact g))) key
      (layout (fun g => pixel (bitmap (compact g))) (pixel mask) ps) := by
  cases target with
  | none => simp [returnsOK] at ok
  | some i =>
    refine ⟨cat.key i,?_,?_⟩
    · simp only [returnsOK,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact cat.member_at ok.1.1 ok.1.2 rfl
    · cases add with
      | none =>
        simp only [returnsOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        rw [←ok.2.2] at ids
        rw [ok.2.1,show pixel 0 = (fun _=>false) by funext p; simp]
        exact shapeRep_of_perm ids even
      | some j =>
        simp only [returnsOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        let g := ((cat.key i)[j]?).getD 0
        let z : Piece := (g,d)
        have has : g ∈ cat.key i := by
          have hj := ok.2.1.1.1
          simp only [g,List.getElem?_eq_getElem hj,Option.getD_some]
          exact List.getElem_mem ..
        have shift : pixel mask = addGroup (fun id => pixel (bitmap (compact id))) (fun _=>false) z := by
          rw [←ok.2.2]
          funext p
          exact (tile_slide _ ok.2.1.1.2.2.1 ok.2.1.1.2.2.2 p).trans (by simp [addGroup,placedGroup,g,z])
        rw [shift]
        change ShapeRep _ (cat.key i) (layout _ (fun _=>false) (z::ps))
        apply shapeRep_of_perm
        · simp only [List.map_cons]
          have perm := (List.perm_cons_erase has).symm
          have tail : (ps.map Prod.fst).Perm ((cat.key i).erase g) := by
            have eq : (cat.key i).erase g=groups := ok.2.1.2
            rw [eq]; exact ids
          exact (tail.cons _).trans perm
        · intro piece m; rcases List.mem_cons.mp m with rfl|m
          · exact ok.2.1.1.2.1
          · exact even _ m

end Highway.Census.KernelMacro
