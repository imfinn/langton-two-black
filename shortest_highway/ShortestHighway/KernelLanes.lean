import ShortestHighway.KernelTile

namespace Highway.Census.KernelMacro.Lanes

/-- Repeat a natural number as a bit pattern in each of 2^n lanes. Setting
more than one bit in an overlapping position preserves it. -/
def copies (gap : Nat) : Nat → Nat → Nat
  | 0, v => v
  | n+1, v =>
    let h := copies gap n v
    h ||| (h <<< (2^n*gap))

theorem copies_hit {v i j n} (bit : v.testBit i=true) (bound : j<2^n) (gap : Nat) :
    (copies gap n v).testBit (gap*j+i) = true := by
  induction n generalizing j with
  | zero => have eq : j=0 := by simpa using bound
            simpa [copies,eq] using bit
  | succ n ih =>
    rw [copies,Nat.testBit_or,Bool.or_eq_true]
    by_cases low : j<2^n
    · exact Or.inl (ih low)
    · right
      let k := j-2^n
      have jEq : j=2^n+k := by dsimp [k]; omega
      have sm : k<2^n := by rw [Nat.pow_succ] at bound; omega
      rw [jEq,Nat.mul_add,Nat.testBit_shiftLeft,Bool.and_eq_true]
      have same : gap*2^n = 2^n*gap := Nat.mul_comm .. 
      exact ⟨decide_eq_true (by omega), by simpa [same,Nat.add_assoc] using ih sm⟩

private abbrev width : Nat := 3072

def perm (g : Nat) : List Piece → Nat
  | [] => 0
  | (h,d)::rest =>
    if g=h ∧ d%2=0 ∧ -52≤d ∧ d≤24 then
      ((2^width-1) <<< (width*((d+52)/2).toNat)) ||| perm g rest
    else perm g rest

private theorem perm_mem {g j k ps} (hk : k<width)
    (hit : (perm g ps).testBit (width*j+k)=true) :
    (g,2*(j:Int)-52) ∈ ps := by
  induction ps with
  | nil => simp [perm] at hit
  | cons x xs ih =>
    obtain ⟨h,d⟩ := x
    simp only [perm] at hit
    split at hit
    · rename_i guard
      rcases Bool.or_eq_true_iff.mp (Nat.testBit_or .. ▸ hit) with here|later
      · simp only [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
          Bool.and_eq_true,decide_eq_true_eq] at here
        have e : j=((d+52)/2).toNat := by dsimp only [width] at hk here; omega
        have dy : 2*(j:Int)-52=d := by omega
        simp [guard.1,dy]
      · exact List.mem_cons_of_mem _ (ih later)
    · exact List.mem_cons_of_mem _ (ih hit)

/-- Check all even row offsets at once. At slot j we place the tile shifted
by 2j-52 rows and the original read footprint. Every possible overlap in that
slot must be covered by the permission mask. -/
def covers (s t : Nat) (g : Nat) (ps : List Piece) : Bool :=
  let overlaps := copies (width+2) 6 (t >>> 52) &&& copies width 6 s
  let low := overlaps % (2^(39*width))
  low &&& perm g ps == low

theorem covers_sound {s t g ps j k i} (ok : covers s t g ps=true) (hj : j<39)
    (hk : k<width) (lo : 52≤i) (eq : k=i-52+2*j)
    (bs : s.testBit k=true) (bt : t.testBit i=true) :
    (g,2*(j:Int)-52) ∈ ps := by
  have short : j<2^6 := by omega
  have ht : (t >>> 52).testBit (i-52)=true := by
    rw [Nat.testBit_shiftRight,show 52+(i-52)=i by omega,bt]
  have tileHit := copies_hit ht short (width+2)
  have eyeHit := copies_hit bs short width
  have ix : (width+2)*j+(i-52)=width*j+k := by rw [Nat.add_mul]; omega
  rw [ix] at tileHit
  let low := (copies (width+2) 6 (t >>> 52) &&& copies width 6 s) % (2^(39*width))
  have inLow : low.testBit (width*j+k)=true := by
    dsimp only [low]
    simp [Nat.testBit_mod_two_pow,show width*j+k<39*width by dsimp only [width] at hk ⊢; omega,Nat.testBit_and,tileHit,eyeHit]
  have ident : low &&& perm g ps = low := beq_iff_eq.mp ok
  have cond := congrArg (fun v : Nat => v.testBit (width*j+k)) ident
  exact perm_mem hk (by simpa only [Nat.testBit_and,inLow,Bool.true_and] using cond)

def offsetsWide (s : Nat) (compact : Nat → Nat) (gs : List Nat) (denied probes : List Piece) : Bool :=
  if gs.isEmpty then true else
    decide (s<2^3072) && (s &&& stripes 106 153 12 == s) &&
    gs.all fun g => covers s (bitmap (compact g)) g (denied++probes)

theorem offsetsWide_cover {s compact gs denied probes} (ok : offsetsWide s compact gs denied probes=true)
    {z : Piece} (mem : z.1 ∈ gs) (even : z.2%2=0) (eligible : z ∉ denied)
    (hit : ∃ p, pixel s p=true ∧ placedGroup (fun g => pixel (bitmap (compact g))) z p=true) :
    z ∈ probes := by
  have nonempty : gs.isEmpty=false := List.isEmpty_eq_false_iff.mpr (fun eq => by simp [eq] at mem)
  simp only [offsetsWide,nonempty,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨p,hp,hg⟩ := hit
  obtain ⟨fitS,bitS⟩ := Bool.and_eq_true_iff.mp hp
  have gy := tile_key (p:=(p.1,p.2-z.2)) hg
  obtain ⟨fitG,bitG⟩ := Bool.and_eq_true_iff.mp hg
  change (bitmap (compact z.1)).testBit (addr (p.1,p.2-z.2))=true at bitG
  have eqbit := congrArg (fun a : Nat => a.testBit (addr p)) ok.1.2
  simp only [Nat.testBit_and,bitS,Bool.true_and] at eqbit
  have band := stripes_rows (by decide : 153≤256) eqbit
  have hpos : -22≤p.2 ∧ p.2≤24 := by
    simp only [fits,decide_eq_true_eq] at fitS
    simp only [addr] at band
    omega
  have hlt : addr p < width := by
    apply Nat.lt_of_not_ge
    intro h
    have power := Nat.pow_le_pow_right (by decide : 0<2) h
    have sm := ok.1.1
    change s<2^width at sm
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sm power)
    simp_all
  let j := ((z.2+52)/2).toNat
  dsimp only at gy
  have hj : j<39 := by dsimp [j]; omega
  have e : 2*(j:Int)-52=z.2 := by dsimp [j]; omega
  have fit' : fits (p.1,p.2-z.2)=true := fitG
  have lo : 52≤addr (p.1,p.2-z.2) := by
    simp only [addr]; omega
  have place : addr p=addr (p.1,p.2-z.2)-52+2*j := by
    simp only [addr]; omega
  have memAll := covers_sound (List.all_eq_true.mp ok.2 z.1 mem) hj hlt lo place bitS bitG
  rw [e] at memAll
  exact (List.mem_append.mp memAll).resolve_left eligible

end Highway.Census.KernelMacro.Lanes
