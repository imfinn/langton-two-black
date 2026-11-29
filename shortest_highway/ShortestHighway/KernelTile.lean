import ShortestHighway.KernelProbes

namespace Highway.Census.KernelMacro

/-- A compact tile has eleven 32-bit columns. The lower row in each column is
physical row zero. Move them into the 256-bit, row-biased word-mask format. -/
def columns : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => ((n%2^32) <<< 128) ||| ((columns k (n >>> 32)) <<< 256)

def bitmap (code : Nat) : Nat := columns 11 code

theorem column_rows {n i : Nat} (k : Nat) (h : (columns k n).testBit i = true) :
    128 ≤ i%256 ∧ i%256 < 160 := by
  induction k generalizing n i with
  | zero => simp [columns] at h
  | succ k ih =>
    simp only [columns,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with low|high
    · have eq : i%256=i := Nat.mod_eq_of_lt (by omega); omega
    · have := ih high.2; omega

theorem tile_slide (code : Nat) {d : Int} (lo : -128≤d) (hi : d≤96) (p : Pos) :
    pixel (slide (bitmap code) d) p = pixel (bitmap code) (p.1,p.2-d) := by
  apply pixel_slide
  intro i h
  have := column_rows 11 h
  omega

theorem tile_key {code : Nat} {p : Pos} (h : pixel (bitmap code) p=true) :
    0≤p.2 ∧ p.2<32 := by
  obtain ⟨fit,bit⟩ := Bool.and_eq_true_iff.mp h
  have l := column_rows 11 bit
  simp only [fits,decide_eq_true_eq] at fit
  simp only [addr] at l
  omega

private theorem seen_rows {s p} (h : s &&& stripes 106 153 12 = s) (hp : pixel s p=true) :
    -22≤p.2 ∧ p.2≤24 := by
  obtain ⟨fit,bit⟩ := Bool.and_eq_true_iff.mp hp
  have eq := congrArg (fun k : Nat => k.testBit (addr p)) h
  simp only [Nat.testBit_and,bit,Bool.true_and] at eq
  have lim := stripes_rows (by decide : 153≤256) eq
  simp only [fits,decide_eq_true_eq] at fit
  simp only [addr] at lim
  omega

def offsets (s : Nat) (compact : Nat → Nat) (gs : List Nat) (denied probes : List Piece) : Bool :=
  if gs.isEmpty then true else
    ((s &&& stripes 106 153 12) == s) &&
    gs.all fun g =>
      (List.range 39).all fun i =>
        let d : Int := 2*(i:Int)-52
        (slide (bitmap (compact g)) d &&& s == 0) ||
          probes.contains (g,d) || denied.contains (g,d)

theorem offsets_cover {s compact gs denied probes} (ok : offsets s compact gs denied probes=true)
    {z : Piece} (mem : z.1 ∈ gs) (even : z.2%2=0) (eligible : z ∉ denied)
    (hit : ∃ p, pixel s p=true ∧ placedGroup (fun g => pixel (bitmap (compact g))) z p=true) :
    z ∈ probes := by
  have nonempty : gs.isEmpty=false := List.isEmpty_eq_false_iff.mpr (fun eq => by simp [eq] at mem)
  simp only [offsets,nonempty,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨p,hp,hg⟩ := hit
  have sy := seen_rows ok.1 hp
  have gy := tile_key (p:=(p.1,p.2-z.2)) hg
  dsimp only at gy
  let j := ((z.2+52)/2).toNat
  have bound : j<39 := by dsimp [j]; omega
  have equal : 2*(j:Int)-52=z.2 := by dsimp [j]; omega
  have listed := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ mem) j (List.mem_range.mpr bound)
  rw [equal] at listed
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at listed
  have nz : (slide (bitmap (compact z.1)) z.2 &&& s) ≠ 0 := by
    obtain ⟨_,_,_,h⟩ := contact_offset (tiles:=fun g => bitmap (compact g)) even ⟨p,hp,hg⟩
    exact h
  rcases listed with (bad|good)|denied
  · contradiction
  · exact good
  · contradiction

end Highway.Census.KernelMacro
