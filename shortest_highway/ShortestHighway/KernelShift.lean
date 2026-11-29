import ShortestHighway.KernelAttach

/-! Kernel arithmetic for placing an independently shifted bitmap and reducing
infinitely many possible row offsets to the even offsets that can touch the
current finite read mask. -/
namespace Highway.Census.KernelMacro

def slide (m : Nat) (d : Int) : Nat :=
  if 0 ≤ d then m <<< d.toNat else m >>> (-d).toNat

theorem slide_bit (m : Nat) (d : Int) (i j : Nat) (same : (j:Int) = (i:Int)+d) :
    (slide m d).testBit j = m.testBit i := by
  unfold slide
  split
  · rename_i pos
    have a : d.toNat ≤ j := by omega
    have b : j-d.toNat=i := by omega
    simp [a,b]
  · have h : (-d).toNat+j=i := by omega
    simp [h]

private theorem source_of_slide {m d j} (h : (slide m d).testBit j=true) :
    ∃ i : Nat, m.testBit i=true ∧ (j:Int)=(i:Int)+d := by
  unfold slide at h
  split at h
  · rename_i pos
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨j-d.toNat,h.2,by omega⟩
  · exact ⟨(-d).toNat+j, by simpa using h, by omega⟩

def SafeShift (m : Nat) (d : Int) : Prop :=
  ∀ i : Nat, m.testBit i=true → 0 ≤ ((i%256:Nat):Int)+d ∧ ((i%256:Nat):Int)+d < 256

private theorem addr_int {p : Pos} (h : fits p = true) :
    (addr p:Int) = p.1*256 + p.2 + 128 := by
  simp only [fits,decide_eq_true_eq] at h
  simp only [addr,Int.natCast_add,Int.natCast_mul]
  omega

private theorem addr_y {p : Pos} (h : fits p = true) :
    ((addr p % 256 : Nat) : Int) = p.2+128 := by
  have eq := addr_int h
  simp only [fits,decide_eq_true_eq] at h
  omega

theorem pixel_slide {m d} (safe : SafeShift m d) (p : Pos) :
    pixel (slide m d) p = pixel m (p.1,p.2-d) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨hp,hm⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,hi,e⟩ := source_of_slide hm
    have guard := safe i hi
    have ay := addr_y hp
    have xeq : ((i%256:Nat):Int)+d=p.2+128 := by omega
    have hq : fits (p.1,p.2-d)=true := by
      simp only [fits,decide_eq_true_eq] at hp ⊢
      omega
    have aq := addr_int hq
    have ap := addr_int hp
    have idx : addr (p.1,p.2-d)=i := by dsimp only at aq; omega
    exact Bool.and_eq_true_iff.mpr ⟨hq,by simpa [idx] using hi⟩
  · intro h
    obtain ⟨hq,bit⟩ := Bool.and_eq_true_iff.mp h
    have ay := addr_y hq
    have guard := safe _ bit
    have hp : fits p = true := by
      simp only [fits,decide_eq_true_eq] at hq ⊢
      dsimp only at ay
      omega
    have eq1 := addr_int hp
    have eq2 := addr_int hq
    exact Bool.and_eq_true_iff.mpr ⟨hp,by
      rw [slide_bit _ _ (addr (p.1,p.2-d)) _ (by dsimp only at eq2; omega)]
      exact bit⟩

/-- A repeated band in the 256-bit columns. One bitwise inclusion tests all
occupied rows of a deposited bitmap at once. -/
def stripes (lo hi : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (((2^(hi-lo)-1) <<< lo) ||| (stripes lo hi n <<< 256))

theorem stripes_rows {lo hi n i} (cap : hi≤256) (h : (stripes lo hi n).testBit i=true) :
    lo ≤ i%256 ∧ i%256 < hi := by
  induction n generalizing i with
  | zero => simp [stripes] at h
  | succ n ih =>
    simp only [stripes,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with first|next
    · have eq : i%256=i := Nat.mod_eq_of_lt (by omega)
      omega
    · obtain ⟨bound,bit⟩ := next
      have limits := ih bit
      omega

theorem safeShift_of_band {m lo hi n d} (cap : hi ≤ 256)
    (occupied : m &&& stripes lo hi n = m) (lower : 0 ≤ (lo:Int)+d)
    (upper : (hi:Int)+d ≤ 256) : SafeShift m d := by
  intro i bit
  have eq := congrArg (fun a : Nat => a.testBit i) occupied
  simp only [Nat.testBit_and,bit,Bool.true_and] at eq
  have limits := stripes_rows cap eq
  omega

/-- Even offsets outside this interval cannot contact a 256-row read mask. -/
theorem contact_offset {tiles : Nat → Nat} {g : Nat} {y : Int} {seen : Nat}
    (even : y%2=0) (hit : ∃ p, pixel seen p=true ∧ placedGroup (fun id => pixel (tiles id)) (g,y) p=true) :
    ∃ i : Nat, i<255 ∧ y=2*(i:Int)-254 ∧ (slide (tiles g) y &&& seen) ≠ 0 := by
  obtain ⟨p,hs,hg⟩ := hit
  obtain ⟨fit,rb⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨fitG,gb⟩ := Bool.and_eq_true_iff.mp hg
  change fits (p.1,p.2-y)=true at fitG
  change (tiles g).testBit (addr (p.1,p.2-y))=true at gb
  have pa := addr_int fit
  have qa := addr_int fitG
  dsimp only at qa
  simp only [fits,decide_eq_true_eq] at fit fitG
  refine ⟨((y+254)/2).toNat,by omega,by omega,?_⟩
  intro no
  have eq := congrArg (fun n : Nat => n.testBit (addr p)) no
  simp only [Nat.testBit_and,rb,Bool.and_true,Nat.zero_testBit] at eq
  rw [slide_bit _ _ (addr (p.1,p.2-y)) _ (by omega),gb] at eq
  contradiction

end Highway.Census.KernelMacro
