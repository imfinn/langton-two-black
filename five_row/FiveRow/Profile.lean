import FiveRow.Columns
import FiveRow.WordEquality

namespace FiveRow.Symbolic

abbrev Family := Nat → Nat → Col
def profile (f : Family) : Nat × Blocks Nat :=
  let base := f 0 0
  (base.1, ((base.2.zip (f 1 0).2).zip (f 0 1).2).map (fun (((w,k),(_,a)),(_,b)) =>
    (w,⟨k,a-k,b-k⟩)))

def realize (p : Nat × Blocks Nat) (u v : Nat) : Col :=
  (p.1,p.2.map (fun (w,e) => (w,e.val u v)))

def AffineFamily (f : Family) := ∀ u v, realize (profile f) u v = f u v

theorem records_realize (p : Nat × Blocks Nat) (u v : Nat)
    (h : stable p.1 p.2) :
    records (realize p u v) = expand u v (shape p.1 p.2).2 := by
  have he : word (realize p u v) = expand u v p.2 := by
    simp [word,realize,expand,List.flatMap_map,Function.comp_def]
  exact (congrArg Prod.snd (show replay p.1 (word (realize p u v)) = _ from
    he ▸ shape_sound p.1 p.2 u v h))

def edgeBlocks (r : Bool) (f : Family) : Blocks Nat :=
  let p := profile f
  edgeShape r (shape p.1 p.2).2

def valid (f : Family) := stable (profile f).1 (profile f).2

theorem edgeBlocks_sound (r : Bool) (f : Family) (ha : AffineFamily f)
    (hs : valid f) (u v : Nat) :
    (records (f u v)).flatMap (edgeEvent r) = expand u v (edgeBlocks r f) := by
  rw [← ha u v, records_realize _ _ _ hs, edgeShape_sound]
  rfl

def glueCheck (initial : List Nat) (f g : Family) : Bool :=
  valid f && valid g && eqCheck ((initial,one)::edgeBlocks true f) (edgeBlocks false g)

theorem glue_sound (initial : List Nat) (f g : Family)
    (hf : AffineFamily f) (hg : AffineFamily g) (h : glueCheck initial f g)
    (u v : Nat) :
    initial ++ rightEdge (records (f u v)) = leftEdge (records (g u v)) := by
  simp only [glueCheck,Bool.and_eq_true] at h
  unfold rightEdge leftEdge
  rw [edgeBlocks_sound _ _ hf h.1.1,edgeBlocks_sound _ _ hg h.1.2]
  simpa [expand,one,Aff.val] using eqCheck_sound h.2 u v

/-- Unprefixed form keeps the kernel from unfolding long initial word prefixes
when comparing the result of the certificate with a concrete column pair. -/
theorem ordinary_glue (f g : Family) (hf : AffineFamily f) (hg : AffineFamily g)
    (h : glueCheck [] f g) (u v : Nat) :
    rightEdge (records (f u v)) = leftEdge (records (g u v)) :=
  glue_sound [] f g hf hg h u v

end FiveRow.Symbolic
