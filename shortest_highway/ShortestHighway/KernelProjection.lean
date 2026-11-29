import ShortestHighway.KernelLanes

namespace Highway.Census.KernelMacro.Project

/-- Read one cell of an expanded, normalized group directly from its compact column. -/
private theorem column_bit {k n x y : Nat} (small : y<32)
    (bit : (columns k n).testBit (256*x+128+y)=true) :
    n.testBit (32*x+y)=true := by
  induction k generalizing n x with
  | zero => simp [columns] at bit
  | succ k ih =>
    simp only [columns,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bit
    cases x with
    | zero =>
      simp at bit ⊢
      rcases bit with low|high
      · exact low.2
      · omega
    | succ x =>
      rcases bit with low|high
      · omega
      · have a : 256*(x+1)+128+y-256=256*x+128+y := by omega
        rw [a] at high
        have h := ih high.2
        simpa only [Nat.testBit_shiftRight,show 32+(32*x+y)=32*(x+1)+y by omega] using h

/-- Column number and the distance of the cell below row 24. -/
abbrev Spot := Nat × Nat

def shape : List Spot → Nat
  | [] => 0
  | (x,j)::more => if j≤46 then 2^(256*x+(152-j)) ||| shape more else shape more

private theorem spot_of_hit {pts p} (hp : pixel (shape pts) p=true) :
    ∃ z ∈ pts, p.1=(z.1:Nat) ∧ p.2=(24:Int)-(z.2:Nat) ∧ z.2≤46 := by
  obtain ⟨fit,bit⟩ := Bool.and_eq_true_iff.mp hp
  simp only [fits,decide_eq_true_eq] at fit
  clear hp
  induction pts with
  | nil => simp [shape] at bit
  | cons z zs ih =>
    obtain ⟨x,j⟩ := z
    simp only [shape] at bit
    by_cases bound : j≤46
    · simp only [ite_eq_left bound,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      rcases bit with same|later
      · refine ⟨(x,j),List.mem_cons_self,?_,?_,bound⟩ <;> simp only [addr] at same <;> dsimp <;> omega
      · obtain ⟨p,h,e,f,b⟩ := ih later
        exact ⟨p,List.mem_cons_of_mem _ h,e,f,b⟩
    · simp only [ite_eq_right bound] at bit
      obtain ⟨p,h,e,f,b⟩ := ih bit
      exact ⟨p,List.mem_cons_of_mem _ h,e,f,b⟩

def projected (code : Nat) : List Spot → Nat
  | [] => 0
  | (x,j)::more => (((code >>> (32*x))%2^32) <<< j) ||| projected code more

private theorem projected_bit {code pts x j y} (member : (x,j) ∈ pts) (small : y<32)
    (bit : code.testBit (32*x+y)=true) : (projected code pts).testBit (j+y)=true := by
  induction pts with
  | nil => simp at member
  | cons z zs ih =>
    rcases List.mem_cons.mp member with same|later
    · subst z
      simp only [projected,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight,Nat.add_sub_cancel_left,Nat.le_add_right,decide_true,Bool.true_and,Bool.or_eq_true]
      apply Or.inl
      rw [decide_eq_true small,Bool.true_and]
      exact bit
    · obtain ⟨a,b⟩ := z
      exact (Bool.or_eq_true_iff.mpr (Or.inr (ih later)) : (_ || _) = true) |> Eq.trans (Nat.testBit_or ..)

def allowed (g : Nat) : List Piece → Nat
  | [] => 0
  | (h,d)::more => if g=h ∧ d≤24 then 2^(24-d).toNat ||| allowed g more else allowed g more

private theorem allowed_mem {g ps j} (b : (allowed g ps).testBit j=true) : (g,24-(j:Int)) ∈ ps := by
  induction ps with
  | nil => simp [allowed] at b
  | cons z zs ih =>
    obtain ⟨h,d⟩ := z
    simp only [allowed] at b
    split at b
    · rename_i cond
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at b
      rcases b with same|later
      · obtain ⟨rfl,le⟩ := cond
        exact List.mem_cons.mpr (Or.inl (Prod.ext rfl (by dsimp; omega)))
      · exact List.mem_cons_of_mem _ (ih later)
    · exact List.mem_cons_of_mem _ (ih b)

def evens : Nat := 0x55555555555555555555
private theorem even_set {j : Nat} (le : j<80) (e : j%2=0) : evens.testBit j=true := by
  have Check : ∀ t : Fin 80, t.val%2=0 → evens.testBit t.val=true := by decide +kernel
  exact Check ⟨j,le⟩ e

def offsets (pts : List Spot) (compact : Nat → Nat) (gs : List Nat) (ps : List Piece) : Bool :=
  gs.all fun g =>
    let hits := projected (compact g) pts &&& evens
    (hits &&& allowed g ps) == hits

theorem offsets_cover {pts compact gs denied probes} (ok : offsets pts compact gs (denied++probes)=true)
    {z : Piece} (mem : z.1 ∈ gs) (even : z.2%2=0) (eligible : z ∉ denied)
    (hit : ∃ p, pixel (shape pts) p=true ∧ placedGroup (fun g => pixel (bitmap (compact g))) z p=true) :
    z ∈ probes := by
  obtain ⟨p,hs,hg⟩ := hit
  obtain ⟨⟨x,j⟩,member,xEq,yEq,small⟩ := spot_of_hit hs
  dsimp only at xEq yEq small
  have gy := tile_key (p:=(p.1,p.2-z.2)) hg
  obtain ⟨_,gb⟩ := Bool.and_eq_true_iff.mp hg
  let y := (p.2-z.2).toNat
  dsimp only at gy
  have row : y<32 := by dsimp [y]; omega
  have addrEq : addr (p.1,p.2-z.2)=256*x+128+y := by simp only [addr,xEq,Int.toNat_natCast]; dsimp [y]; omega
  change (bitmap (compact z.1)).testBit (addr (p.1,p.2-z.2))=true at gb
  rw [addrEq] at gb
  have pb := projected_bit member row (column_bit row gb)
  have eq : z.2=24-((j+y:Nat):Int) := by dsimp [y]; omega
  have evenBit := even_set (j:=j+y) (by dsimp [y]; omega) (by omega)
  have hits : (projected (compact z.1) pts &&& evens).testBit (j+y)=true := by simp [Nat.testBit_and,pb,evenBit]
  have c := beq_iff_eq.mp (List.all_eq_true.mp ok _ mem)
  have b := congrArg (fun n : Nat => n.testBit (j+y)) c
  change ((projected (compact z.1) pts &&& evens) &&& allowed z.1 (denied++probes)).testBit (j+y)=_ at b
  simp only [Nat.testBit_and,hits,Bool.true_and] at b
  have m := allowed_mem b
  have zEq : (z.1,24-((j+y:Nat):Int))=z := Prod.ext rfl eq.symm
  rw [zEq] at m
  exact (List.mem_append.mp m).resolve_left eligible


structure Stencil where
  mask : Nat
  points : List Spot
  project : Nat → Nat
  exactMask : shape points = mask
  exactProject : ∀ code, projected code points=project code

private def stencil0 : Stencil :=
  ⟨0x180000000000000000000000000000000,[(0,24),(0,25)],fun code =>
    let col0 := code % 4294967296
    (col0 <<< 24) ||| ((col0 <<< 25) ||| (0)),by decide +kernel,fun _ => rfl⟩
private def stencil1 : Stencil :=
  ⟨0x300000000000000000000000000000000,[(0,23),(0,24)],fun code =>
    let col0 := code % 4294967296
    (col0 <<< 23) ||| ((col0 <<< 24) ||| (0)),by decide +kernel,fun _ => rfl⟩
private def stencil2 : Stencil :=
  ⟨0xc000000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000,[(0,24),(0,25),(0,26),(0,27),(1,25),(1,26)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    (col0 <<< 24) ||| ((col0 <<< 25) ||| ((col0 <<< 26) ||| ((col0 <<< 27) ||| ((col1 <<< 25) ||| ((col1 <<< 26) ||| (0)))))),by decide +kernel,fun _ => rfl⟩
private def stencil3 : Stencil :=
  ⟨0x1800000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000,[(0,24),(0,25),(1,24),(1,25)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    (col0 <<< 24) ||| ((col0 <<< 25) ||| ((col1 <<< 24) ||| ((col1 <<< 25) ||| (0)))),by decide +kernel,fun _ => rfl⟩
private def stencil124 : Stencil :=
  ⟨0x1e000000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000,[(0,24),(0,25),(0,26),(0,27),(1,24),(1,25),(1,26),(1,27)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    (col0 <<< 24) ||| ((col0 <<< 25) ||| ((col0 <<< 26) ||| ((col0 <<< 27) ||| ((col1 <<< 24) ||| ((col1 <<< 25) ||| ((col1 <<< 26) ||| ((col1 <<< 27) ||| (0)))))))),by decide +kernel,fun _ => rfl⟩
private def stencil4 : Stencil :=
  ⟨0x3000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000,[(0,23),(0,24),(1,23),(1,24)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    (col0 <<< 23) ||| ((col0 <<< 24) ||| ((col1 <<< 23) ||| ((col1 <<< 24) ||| (0)))),by decide +kernel,fun _ => rfl⟩
private def stencil5 : Stencil :=
  ⟨0x6000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000,[(0,21),(0,22),(0,23),(0,24),(1,22),(1,23)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    (col0 <<< 21) ||| ((col0 <<< 22) ||| ((col0 <<< 23) ||| ((col0 <<< 24) ||| ((col1 <<< 22) ||| ((col1 <<< 23) ||| (0)))))),by decide +kernel,fun _ => rfl⟩
private def stencil422 : Stencil :=
  ⟨0xf000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000,[(0,21),(0,22),(0,23),(0,24),(1,21),(1,22),(1,23),(1,24)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    (col0 <<< 21) ||| ((col0 <<< 22) ||| ((col0 <<< 23) ||| ((col0 <<< 24) ||| ((col1 <<< 21) ||| ((col1 <<< 22) ||| ((col1 <<< 23) ||| ((col1 <<< 24) ||| (0)))))))),by decide +kernel,fun _ => rfl⟩
private def stencil10 : Stencil :=
  ⟨0x18000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000,[(0,24),(0,25),(1,24),(1,25),(2,24),(2,25)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    let col2 := (code >>> 64) % 4294967296
    (col0 <<< 24) ||| ((col0 <<< 25) ||| ((col1 <<< 24) ||| ((col1 <<< 25) ||| ((col2 <<< 24) ||| ((col2 <<< 25) ||| (0)))))),by decide +kernel,fun _ => rfl⟩
private def stencil15 : Stencil :=
  ⟨0x30000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000,[(0,23),(0,24),(1,23),(1,24),(2,23),(2,24)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    let col2 := (code >>> 64) % 4294967296
    (col0 <<< 23) ||| ((col0 <<< 24) ||| ((col1 <<< 23) ||| ((col1 <<< 24) ||| ((col2 <<< 23) ||| ((col2 <<< 24) ||| (0)))))),by decide +kernel,fun _ => rfl⟩
private def stencil16 : Stencil :=
  ⟨0x60000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000,[(0,21),(0,22),(0,23),(0,24),(1,22),(1,23),(2,22),(2,23)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    let col2 := (code >>> 64) % 4294967296
    (col0 <<< 21) ||| ((col0 <<< 22) ||| ((col0 <<< 23) ||| ((col0 <<< 24) ||| ((col1 <<< 22) ||| ((col1 <<< 23) ||| ((col2 <<< 22) ||| ((col2 <<< 23) ||| (0)))))))),by decide +kernel,fun _ => rfl⟩
private def stencil440 : Stencil :=
  ⟨0x6000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000,[(0,21),(0,22),(0,23),(0,24),(1,21),(1,22),(1,23),(2,22),(2,23)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    let col2 := (code >>> 64) % 4294967296
    (col0 <<< 21) ||| ((col0 <<< 22) ||| ((col0 <<< 23) ||| ((col0 <<< 24) ||| ((col1 <<< 21) ||| ((col1 <<< 22) ||| ((col1 <<< 23) ||| ((col2 <<< 22) ||| ((col2 <<< 23) ||| (0))))))))),by decide +kernel,fun _ => rfl⟩
private def stencil65 : Stencil :=
  ⟨0x300000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000,[(0,23),(0,24),(1,23),(1,24),(2,23),(2,24),(3,23),(3,24)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    let col2 := (code >>> 64) % 4294967296
    let col3 := (code >>> 96) % 4294967296
    (col0 <<< 23) ||| ((col0 <<< 24) ||| ((col1 <<< 23) ||| ((col1 <<< 24) ||| ((col2 <<< 23) ||| ((col2 <<< 24) ||| ((col3 <<< 23) ||| ((col3 <<< 24) ||| (0)))))))),by decide +kernel,fun _ => rfl⟩
private def stencil1805 : Stencil :=
  ⟨0x30000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000f80000000000000000000000000000000,[(0,21),(0,22),(0,23),(0,24),(0,25),(1,21),(1,22),(1,23),(1,24),(1,25),(2,22),(2,23),(2,24),(3,23),(3,24)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    let col2 := (code >>> 64) % 4294967296
    let col3 := (code >>> 96) % 4294967296
    (col0 <<< 21) ||| ((col0 <<< 22) ||| ((col0 <<< 23) ||| ((col0 <<< 24) ||| ((col0 <<< 25) ||| ((col1 <<< 21) ||| ((col1 <<< 22) ||| ((col1 <<< 23) ||| ((col1 <<< 24) ||| ((col1 <<< 25) ||| ((col2 <<< 22) ||| ((col2 <<< 23) ||| ((col2 <<< 24) ||| ((col3 <<< 23) ||| ((col3 <<< 24) ||| (0))))))))))))))),by decide +kernel,fun _ => rfl⟩
private def stencil9243 : Stencil :=
  ⟨0xc000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000003e000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000000,[(0,19),(0,20),(0,21),(0,22),(0,23),(0,24),(1,19),(1,20),(1,21),(1,22),(1,23),(2,20),(2,21),(2,22),(2,23),(3,21),(3,22)],fun code =>
    let col0 := code % 4294967296
    let col1 := (code >>> 32) % 4294967296
    let col2 := (code >>> 64) % 4294967296
    let col3 := (code >>> 96) % 4294967296
    (col0 <<< 19) ||| ((col0 <<< 20) ||| ((col0 <<< 21) ||| ((col0 <<< 22) ||| ((col0 <<< 23) ||| ((col0 <<< 24) ||| ((col1 <<< 19) ||| ((col1 <<< 20) ||| ((col1 <<< 21) ||| ((col1 <<< 22) ||| ((col1 <<< 23) ||| ((col2 <<< 20) ||| ((col2 <<< 21) ||| ((col2 <<< 22) ||| ((col2 <<< 23) ||| ((col3 <<< 21) ||| ((col3 <<< 22) ||| (0))))))))))))))))),by decide +kernel,fun _ => rfl⟩

private def guess (s : Nat) : Stencil :=
  if s=stencil1.mask then stencil1 else if s=stencil0.mask then stencil0 else if s=stencil4.mask then stencil4 else
  if s<stencil422.mask then (if s<stencil3.mask then (if s<stencil1.mask then (stencil0) else (if s<stencil2.mask then (stencil1) else (stencil2))) else (if s<stencil4.mask then (if s<stencil124.mask then (stencil3) else (stencil124)) else (if s<stencil5.mask then (stencil4) else (stencil5)))) else (if s<stencil440.mask then (if s<stencil15.mask then (if s<stencil10.mask then (stencil422) else (stencil10)) else (if s<stencil16.mask then (stencil15) else (stencil16))) else (if s<stencil1805.mask then (if s<stencil65.mask then (stencil440) else (stencil65)) else (if s<stencil9243.mask then (stencil1805) else (stencil9243))))

/-- For common short read footprints, project each tile column directly onto
its possible vertical displacements. Other footprints use the lane checker. -/
def hybrid (s : Nat) (compact : Nat → Nat) (gs : List Nat) (denied probes : List Piece) : Bool :=
  if gs.isEmpty then true else
    let stencil := guess s
    if s=stencil.mask then
      gs.all fun g =>
        let hits := stencil.project (compact g) &&& evens
        (hits &&& allowed g (denied++probes)) == hits
    else Lanes.offsetsWide s compact gs denied probes

theorem hybrid_cover {s compact gs denied probes} (ok : hybrid s compact gs denied probes=true)
    {z : Piece} (mem : z.1 ∈ gs) (even : z.2%2=0) (eligible : z ∉ denied)
    (hit : ∃ p, pixel s p=true ∧ placedGroup (fun g => pixel (bitmap (compact g))) z p=true) :
    z ∈ probes := by
  have nonempty : gs.isEmpty=false := List.isEmpty_eq_false_iff.mpr (fun eq => by simp [eq] at mem)
  simp only [hybrid, nonempty, Bool.false_eq_true, ite_false] at ok
  split at ok
  · rename_i selected
    have res : offsets (guess s).points compact gs (denied++probes)=true := by
      simpa only [offsets,(guess s).exactProject] using ok
    apply offsets_cover res mem even eligible
    simpa only [(guess s).exactMask,← selected] using hit
  · exact Lanes.offsetsWide_cover ok mem even eligible hit

end Highway.Census.KernelMacro.Project
