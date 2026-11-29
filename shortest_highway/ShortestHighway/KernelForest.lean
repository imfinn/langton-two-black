import ShortestHighway.KernelReturn
import ShortestHighway.KernelProjection
import ShortestHighway.KernelMacroNode
import ShortestHighway.KernelMacroTable

namespace Highway.Census.KernelMacro
open KernelContact

/-- Boolean checker parameters. The mathematical hypotheses for interpreting
the word lookup and terminal callback are explicit in `checkTree_sound`. -/
structure Forest where
  compact : Nat → Nat
  catalog : Catalog (List Nat)
  word : Nat → Entry
  wordCount : Nat
  terminal : Nat → Bool

def Forest.tile (s : Forest) (g : Nat) := pixel (bitmap (s.compact g))

abbrev Edge := Nat × Int × MacroNode

def edgePiece (gs : List Nat) (e : Edge) : Piece := (gs[e.1]?.getD 0,e.2.1)

def statusOK (s : Forest) (budget : Nat) (i : Nat) (a : Nat) (gs : List Nat)
    (next : Option Nat) (d : Int) (add : Option Nat) : Bool :=
  let e := s.word i
  decide (i<s.wordCount ∧ e.start=(0,0) ∧ e.heading=.east ∧ e.length≤104) &&
    ((a &&& e.frame.seen)==e.frame.black) &&
    (if e.length=104 then (decide (e.frame.pos.1<0) || (decide (e.word<2^104) && s.terminal i)) else
      decide (e.frame.pos.1<0) &&
        (!decide (budget<13) || returnsOK s.compact s.catalog budget gs (a ^^^ e.frame.flips) next d add))

def checkTree (s : Forest) (budget : Nat) : Nat → MacroNode → Nat → List Nat → List Piece → Bool
  | 0, _, _, _, _ => false
  | fuel+1, .mk i next d add children, a, groups, denied =>
    let probes := children.map (edgePiece groups)
    statusOK s budget i a groups next d add &&
      Project.hybrid (s.word i).frame.seen s.compact groups denied probes &&
      (List.range children.length).all fun j =>
        let e := children[j]?.getD default
        let z := edgePiece groups e
        decide (e.1<groups.length ∧ -128≤z.2 ∧ z.2≤96) &&
          checkTree s budget fuel e.2.2 (a ^^^ slide (bitmap (s.compact z.1)) z.2)
            (groups.erase z.1) ((probes.take j)++denied)

theorem checkTree_sound (s : Forest) (valid : ∀ i<s.wordCount, (s.word i).Valid)
    (terminal : ∀ i, s.terminal i=true → endsOkay (s.word i).word=true)
    {budget fuel tree a groups denied} (ok : checkTree s budget fuel tree a groups denied=true) :
    CompleteP s.tile (Effect s.tile (s.catalog.Member budget) (budget<13))
      (pixel a) groups (fun z => z ∉ denied) := by
  induction fuel generalizing tree a groups denied with
  | zero => simp [checkTree] at ok
  | succ fuel ih =>
    cases tree with
    | mk i next d added children =>
      let e := s.word i
      let probes := children.map (edgePiece groups)
      simp only [checkTree,Bool.and_eq_true] at ok
      have status := ok.1.1
      simp only [statusOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at status
      obtain ⟨⟨⟨wi,start,dir,bound⟩,reads⟩,stop⟩ := status
      have player (B : Board) (h : Accepts B e.frame) : Plays B e.word e.length e.frame := by
        have hv := valid i wi B h
        simpa only [e,start,dir] using hv
      refine complete_probes (tile:=s.tile) (goal:=Effect s.tile (s.catalog.Member budget) (budget<13)) (a:=pixel a) (gs:=groups) (eligible:=fun z => z ∉ denied) (pixel e.frame.seen) probes ?_ ?_ ?_
      · intro z mem even eligible hit
        exact Project.hybrid_cover ok.1.2 mem even eligible hit
      · intro ps keys allowed miss
        refine effect_of_miss player bound ?_ reads miss ?_ ?_
        · intro hn
          change (s.word i).length<104 at hn
          simp only [Nat.ne_of_lt hn,ite_false,Bool.and_eq_true,decide_eq_true_eq] at stop
          exact stop.1
        · intro n keep
          change (s.word i).length<104 at n
          simp only [Nat.ne_of_lt n,ite_false,Bool.and_eq_true,decide_eq_true_eq,
            keep,decide_true,Bool.not_true,Bool.false_or] at stop
          exact returnsOK_sound stop.2 keys (fun z hz => (allowed z hz).1)
        · intro n hp
          change e.length=104 at n
          change 0≤(s.word i).frame.pos.1 at hp
          change (if e.length=104 then _ else _) = true at stop
          simp only [n,ite_true,Int.not_lt.mpr hp,decide_false,Bool.false_or,
            Bool.and_eq_true,decide_eq_true_eq] at stop
          exact ⟨stop.1,terminal i stop.2⟩
      · intro bef z aft ctx gh
        let j := bef.length
        have eq : probes=bef++z::aft := ctx
        have hj : j<children.length := by
          have len := congrArg List.length eq
          simp only [probes,List.length_map,List.length_append,List.length_cons] at len
          dsimp [j]; omega
        let child := children[j]
        have haveChild := List.all_eq_true.mp ok.2 j (List.mem_range.mpr hj)
        simp only [List.getElem?_eq_getElem hj,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at haveChild
        have pindex : probes[j]? = some z := by simp [eq,j]
        have found : edgePiece groups child=z := by
          simpa only [probes,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,
            Option.some.injEq,child] using pindex
        have take : probes.take j=bef := by simp [eq,j]
        have guard : -128≤z.2 ∧ z.2≤96 := by simpa only [←found] using haveChild.1.2
        have result := ih haveChild.2
        change CompleteP s.tile _ (pixel (a ^^^ slide _ (edgePiece groups child).2))
          (groups.erase (edgePiece groups child).1) (fun z => z ∉ probes.take j ++ denied) at result
        rw [found,take] at result
        have board : pixel (a ^^^ slide (bitmap (s.compact z.1)) z.2) = addGroup s.tile (pixel a) z := by
          funext p
          simp only [pixel_xor,tile_slide _ guard.1 guard.2]
          exact rfl
        rw [board] at result
        intro ps shape legal
        apply result ps shape
        intro x hx
        obtain ⟨even,original,prior⟩ := legal x hx
        exact ⟨even,fun h => (List.mem_append.mp h).elim prior original⟩

end Highway.Census.KernelMacro
