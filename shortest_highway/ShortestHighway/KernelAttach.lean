import ShortestHighway.KernelMacro
import ShortestHighway.KernelContact

/-! Independently movable groups for the whole-excursion checker. An inlet board
is a concrete part and an XOR of groups with arbitrary even vertical offsets.
A complete concrete trace can be replayed as one unit when all remaining
groups miss its read footprint. If a group touches it, that group is placed and
the same argument is applied with one fewer unknown offset. -/

namespace Highway.Census.KernelMacro
open Crossing WordCriterion KernelContact

abbrev Piece := Nat × Int

def placedGroup (tile : Nat → Board) (z : Piece) (p : Pos) : Bool :=
  tile z.1 (p.1,p.2-z.2)

def addGroup (tile : Nat → Board) (a : Board) (z : Piece) : Board :=
  fun p => a p ^^ placedGroup tile z p

def layout (tile : Nat → Board) (a : Board) : List Piece → Board
  | [] => a
  | z::zs => layout tile (addGroup tile a z) zs

theorem swap_groups (tile a x y) :
    addGroup tile (addGroup tile a x) y = addGroup tile (addGroup tile a y) x := by
  funext p
  exact Bool.xor_right_comm ..

theorem layout_move (tile a z before after) :
    layout tile a (before ++ z :: after) = layout tile (addGroup tile a z) (before ++ after) := by
  induction before generalizing a with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append,layout,ih]; rw [swap_groups]

theorem layout_same (tile a ps p) (h : ∀ z ∈ ps, placedGroup tile z p = false) :
    layout tile a ps p = a p := by
  induction ps generalizing a with
  | nil => rfl
  | cons z zs ih => rw [layout, ih _ (fun x m => h x (by simp [m])),addGroup,h z (by simp)]; simp

theorem layout_xor (tile : Nat → Board) (a b : Board) (ps : List Piece) :
    layout tile (fun p => a p ^^ b p) ps = fun p => layout tile a ps p ^^ b p := by
  induction ps generalizing a with
  | nil => rfl
  | cons z zs ih =>
    simp only [layout]
    have eq : addGroup tile (fun p => a p ^^ b p) z = fun p => addGroup tile a z p ^^ b p := by
      funext p; exact Bool.xor_right_comm ..
    rw [eq,ih]

def ShapeRep (tile : Nat → Board) (gs : List Nat) (B : Board) : Prop :=
  ∃ ps : List Piece, ps.map Prod.fst = gs ∧ (∀ z ∈ ps, z.2%2=0) ∧ B = layout tile (fun _ => false) ps

def shiftedPiece (y : Int) (z : Piece) : Piece := (z.1,z.2-y)

theorem layout_shift (tile a ps y) : rowShift y (layout tile a ps) =
    layout tile (rowShift y a) (ps.map (shiftedPiece y)) := by
  induction ps generalizing a with
  | nil => rfl
  | cons z zs ih =>
    simp only [layout,List.map_cons,ih]
    congr 1
    funext p
    simp only [rowShift,addGroup,placedGroup,shiftedPiece]
    congr 3 <;> omega

theorem shapeRep_shift {tile gs B y} (h : ShapeRep tile gs B) (even : y%2=0) :
    ShapeRep tile gs (rowShift y B) := by
  obtain ⟨ps,eq,ev,rfl⟩ := h
  refine ⟨ps.map (shiftedPiece y),?_,?_,layout_shift ..⟩
  · simpa [List.map_map, shiftedPiece, Function.comp_def] using eq
  · intro z m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    have := ev x hx
    dsimp [shiftedPiece]; omega

/-- `allowed` records constraints learned from earlier contacts. -/
def Complete (tile : Nat → Board) (goal : Board → Prop) (a : Board) (gs : List Nat)
    (allowed : Piece → Prop) : Prop :=
  ∀ ps : List Piece, ps.map Prod.fst = gs → (∀ z ∈ ps, z.2%2=0 ∧ allowed z) → goal (layout tile a ps)

/-- The first group actually touching an observed cell can always be fixed at
its concrete offset. Other groups can retain arbitrary offsets. -/
theorem complete_contact {tile goal a gs allowed} (seen : Board)
    (miss : ∀ ps, ps.map Prod.fst = gs → (∀ z ∈ ps, z.2%2=0 ∧ allowed z) →
      (∀ z ∈ ps, ∀ p, seen p = true → placedGroup tile z p = false) → goal (layout tile a ps))
    (hit : ∀ l g r, gs=l++g::r → ∀ y : Int, y%2=0 → allowed (g,y) →
      (∃ p, seen p=true ∧ placedGroup tile (g,y) p=true) →
      Complete tile goal (addGroup tile a (g,y)) (l++r) allowed) :
    Complete tile goal a gs allowed := by
  intro ps keys ok
  by_cases contact : ∃ z ∈ ps, ∃ p, seen p = true ∧ placedGroup tile z p = true
  · obtain ⟨z,mem,touches⟩ := contact
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    rw [layout_move]
    apply hit (l.map Prod.fst) z.1 (r.map Prod.fst) (by simpa using keys.symm)
      z.2 (ok z (by simp)).1 (ok z (by simp)).2 touches
    · simp
    · intro x hx; exact ok x (by simpa using (List.mem_append.mp hx).imp_right (List.mem_cons_of_mem _))
  · apply miss ps keys ok
    intro z hz p hp
    cases h : placedGroup tile z p with
    | false => rfl
    | true => exact False.elim (contact ⟨z,hz,p,hp,h⟩)

def Effect (tile : Nat → Board) (next : List Nat → Prop) (keep : Prop) (B : Board) : Prop :=
  (∀ len, keep → len<104 → (∀ i<len, 0≤(run (inlet B) i).pos.1) →
    (run (inlet B) len).pos.1<0 → ∃ g, next g ∧ ShapeRep tile g (run (inlet B) len).board) ∧
  ((∀ i≤104, 0≤(run (inlet B) i).pos.1) → endsOkay (packReads (readAt (inlet B)) 104)=true)

theorem node_of_complete {tile next keep gs}
    (h : Complete tile (Effect tile next keep) (fun _ => false) gs (fun _ => True)) :
    Node (ShapeRep tile) next keep gs := by
  constructor
  · intro B len hk rep hl inside ex
    obtain ⟨ps,hm,hu,rfl⟩ := rep
    exact (h ps hm (fun z hz => ⟨hu z hz,trivial⟩)).1 len hk hl inside ex
  · intro B rep inside
    obtain ⟨ps,hm,hu,rfl⟩ := rep
    exact (h ps hm (fun z hz => ⟨hu z hz,trivial⟩)).2 inside

/-- Instantiate the no-contact outcome with a certified whole trace. The
unplaced groups may still contribute arbitrary paint outside the footprint. -/
theorem effect_of_miss {tile next keep a ps w n f}
    (checked : ∀ B, Accepts B f → Plays B w n f) (bound : n ≤ 104)
    (exits : n < 104 → f.pos.1 < 0) (reads : a &&& f.seen = f.black)
    (miss : ∀ z ∈ ps, ∀ p, pixel f.seen p=true → placedGroup tile z p=false)
    (ret : n<104 → keep → ∃ key, next key ∧
      ShapeRep tile key (layout tile (pixel (a ^^^ f.flips)) ps))
    (terminal : n=104 → 0≤f.pos.1 → w<2^104 ∧ endsOkay w=true) :
    Effect tile next keep (layout tile (pixel a) ps) := by
  have play := checked _ (accepts_of_and reads
    (fun p hp => layout_same tile (pixel a) ps p (fun z hz => miss z hz p hp)))
  have pos : (run (inlet (layout tile (pixel a) ps)) n).pos = f.pos := play.pos
  constructor
  · intro len hk hl inside outside
    have eq : len = n := by
      by_cases early : len<n
      · exact False.elim ((Int.not_le_of_gt outside) (play.inside len early))
      by_cases long : n<len
      · have prior := inside n long
        rw [pos] at prior
        have := exits (by omega); omega
      omega
    subst len
    obtain ⟨key,hkey,hrep⟩ := ret hl hk
    refine ⟨key,hkey,?_⟩
    have final : (run (inlet (layout tile (pixel a) ps)) n).board =
        layout tile (pixel (a ^^^ f.flips)) ps := by
      have base : pixel (a ^^^ f.flips) = fun p => pixel a p ^^ pixel f.flips p := by
        funext p; exact pixel_xor .. 
      rw [base,layout_xor]
      exact funext play.board
    simpa only [final] using hrep
  · intro inside
    have hp := inside n bound
    rw [pos] at hp
    have eq : n=104 := by
      by_cases small : n<104
      · have := exits small; omega
      omega
    subst n
    obtain ⟨small,ok⟩ := terminal rfl hp
    rw [packed_agrees play small,ok]

end Highway.Census.KernelMacro
