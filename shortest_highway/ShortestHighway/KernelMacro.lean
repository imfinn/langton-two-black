import ShortestHighway.Census.Goal

/-! Replay of a finite read word into its requirements on the entry board.
Coordinates use a 256-bit column, with the inlet row biased by 128. -/
namespace Highway.Census.KernelMacro
open Crossing WordCriterion

def fits (p : Pos) : Bool :=
  decide (0 ≤ p.1 ∧ -128 ≤ p.2 ∧ p.2 < 128)

def addr (p : Pos) : Nat := p.1.toNat*256 + (p.2+128).toNat

def pixel (m : Nat) (p : Pos) : Bool := fits p && m.testBit (addr p)

theorem addr_inj {p q : Pos} (hp : fits p = true) (hq : fits q = true) :
    addr p = addr q ↔ p = q := by
  constructor
  · intro h
    simp only [fits, decide_eq_true_eq] at hp hq
    unfold addr at h
    apply Prod.ext <;> omega
  · rintro rfl; rfl

private theorem one_pixel {p : Pos} (hp : fits p = true) (q : Pos) :
    pixel (2^addr p) q = decide (q=p) := by
  by_cases fq : fits q = true
  · simp only [pixel,fq,Bool.true_and,Nat.testBit_two_pow]
    by_cases e : q=p
    · subst q; simp
    · have hne : addr q ≠ addr p := fun eq => e ((addr_inj fq hp).mp eq)
      simp [e, Ne.symm hne]
  · have h : q ≠ p := by rintro rfl; contradiction
    simp_all [pixel]

@[simp] theorem pixel_or (a b : Nat) (p : Pos) :
    pixel (a ||| b) p = (pixel a p || pixel b p) := by
  cases h : fits p <;> simp [pixel,h,Nat.testBit_or]

@[simp] theorem pixel_xor (a b : Nat) (p : Pos) :
    pixel (a ^^^ b) p = (pixel a p ^^ pixel b p) := by
  cases h : fits p <;> simp [pixel,h,Nat.testBit_xor]

@[simp] theorem pixel_zero (p : Pos) : pixel 0 p = false := by simp [pixel]

structure Frame where
  pos : Pos := (0,0)
  dir : Dir := .east
  seen : Nat := 0
  black : Nat := 0
  flips : Nat := 0
  deriving DecidableEq, Repr

/-- Advance one requested read. A repeated cell must see the colour forced by
its first read and intervening toggles. Every update must start inside the strip. -/
def extend (f : Frame) (b : Bool) : Option Frame :=
  let ix := addr f.pos
  let old := b ^^ f.flips.testBit ix
  if fits f.pos && (!f.seen.testBit ix || f.black.testBit ix == old) then
    let singleton := 2^ix
    let dir := f.dir.turn b
    some ⟨dir.move f.pos,dir,f.seen ||| singleton,
      if f.black.testBit ix == old then f.black else f.black ^^^ singleton,
      f.flips ^^^ singleton⟩
  else none

def traceFrom (p : Pos) (d : Dir) (w : Nat) : Nat → Option Frame
  | 0 => some {pos := p, dir := d}
  | n+1 => (traceFrom p d w n).bind fun f => extend f (w.testBit n)

abbrev trace := traceFrom (0,0) .east

/-- An entrance board is free on every square outside the certified footprint. -/
def Accepts (B : Pos → Bool) (f : Frame) : Prop :=
  ∀ p, pixel f.seen p = true → B p = pixel f.black p

private theorem extend_facts {f g b} (h : extend f b = some g) :
    ∃ (old : Bool), fits f.pos = true ∧ old = (b ^^ pixel f.flips f.pos) ∧
    (pixel f.seen f.pos = true → pixel f.black f.pos = old) ∧
    g.pos = (f.dir.turn b).move f.pos ∧ g.dir = f.dir.turn b ∧
    (∀ q, pixel g.seen q = (pixel f.seen q || decide (q=f.pos))) ∧
    (∀ q, pixel g.black q = (if q=f.pos then old else pixel f.black q)) ∧
    (∀ q, pixel g.flips q = (pixel f.flips q ^^ decide (q=f.pos))) := by
  simp only [extend] at h
  split at h
  · rename_i ok
    obtain ⟨fit,test⟩ := Bool.and_eq_true_iff.mp ok
    cases h
    let old := b ^^ f.flips.testBit (addr f.pos)
    refine ⟨old,fit,by simp [old,pixel,fit],?_,rfl,rfl,?_,?_,?_⟩
    · intro hs
      simp only [pixel,fit,Bool.true_and] at hs ⊢
      simpa [hs,old] using test
    · intro q; simp only [pixel_or,one_pixel fit]
    · intro q
      by_cases same : q = f.pos
      · subst q
        cases b <;> cases a : f.black.testBit (addr f.pos) <;> cases c : f.flips.testBit (addr f.pos) <;>
          simp [pixel,fit,a,c,old,Nat.testBit_xor]
      · split <;> simp [same,one_pixel fit]
    · intro q; simp only [pixel_xor,one_pixel fit]
  · contradiction

structure Segment (p : Pos) (d : Dir) (B : Pos → Bool) (w n : Nat) (f : Frame) : Prop where
  pos : (run (⟨p,d,B⟩ : State) n).pos = f.pos
  dir : (run (⟨p,d,B⟩ : State) n).dir = f.dir
  board : ∀ q, (run (⟨p,d,B⟩ : State) n).board q = (B q ^^ pixel f.flips q)
  reads : ∀ i<n, readAt (⟨p,d,B⟩ : State) i = w.testBit i
  inside : ∀ i<n, 0 ≤ (run (⟨p,d,B⟩ : State) i).pos.1

/-- A checked trace proves the same behaviour on *every* physical entrance
board satisfying its local mask, including arbitrary extra paint off the mask. -/
theorem traceFrom_sound {p d B w n f} (checked : traceFrom p d w n = some f) (board : Accepts B f) :
    Segment p d B w n f := by
  induction n generalizing f with
  | zero =>
    simp only [traceFrom, Option.some.injEq] at checked
    subst f
    exact ⟨rfl,rfl,fun q => by simp [run],by omega,by omega⟩
  | succ n ih =>
    cases hf : traceFrom p d w n with
    | none => simp [traceFrom,hf] at checked
    | some prev =>
      simp only [traceFrom,hf,Option.bind_some] at checked
      obtain ⟨old,hp,oldEq,prevRead,nextPos,nextDir,seen,black,flips⟩ := extend_facts checked
      have prior : Accepts B prev := by
        intro q hq
        have hb := board q (by simp [seen,hq])
        rw [black] at hb
        by_cases same : q=prev.pos
        · subst q; simpa [prevRead hq] using hb
        · simpa [same] using hb
      have h := ih hf prior
      have cur : B prev.pos = old := by
        have hb := board prev.pos (by simp [seen])
        simpa only [black,ite_true] using hb
      have bit : readAt (⟨p,d,B⟩ : State) n = w.testBit n := by
        simp only [readAt,h.pos,h.board,cur,oldEq,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
      have poseDir : (run (⟨p,d,B⟩ : State) (n+1)).dir = prev.dir.turn (w.testBit n) := by
        change (run (⟨p,d,B⟩ : State) n).dir.turn (readAt (⟨p,d,B⟩ : State) n) = _
        rw [h.dir,bit]
      refine ⟨?_,poseDir.trans nextDir.symm,?_,?_,?_⟩
      · change (run (⟨p,d,B⟩ : State) (n+1)).dir.move (run (⟨p,d,B⟩ : State) n).pos = _
        rw [poseDir,h.pos,nextPos]
      · intro q
        change (if q = _ then !((run (⟨p,d,B⟩ : State) n).board q) else (run (⟨p,d,B⟩ : State) n).board q) = _
        rw [h.pos,h.board,flips]
        by_cases eq : q = prev.pos <;> cases B q <;> cases pixel prev.flips q <;> simp_all
      · intro i hi
        by_cases eq : i=n
        · simpa [eq] using bit
        · exact h.reads i (by omega)
      · intro i hi
        by_cases eq : i=n
        · rw [eq,h.pos]; exact (of_decide_eq_true hp).1
        · exact h.inside i (by omega)

abbrev Plays := Segment (0,0) .east

theorem trace_sound {B w n f} (checked : trace w n = some f) (board : Accepts B f) :
    Plays B w n f := traceFrom_sound checked board

theorem packed_agrees {B w f} (h : Plays B w 104 f) (small : w < 2^104) :
    packReads (readAt (inlet B)) 104 = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [packReads_bit]
  by_cases lt : i < 104
  · simpa [lt,inlet] using h.reads i lt
  · have eq : w % 2^104 = w := Nat.mod_eq_of_lt small
    rw [←eq,Nat.testBit_mod_two_pow]
    simp [lt]

/-- Check board agreement using one bitwise intersection for a concrete bitmap. -/
theorem accepts_of_and {B : Pos → Bool} {f : Frame} {a : Nat}
    (same : a &&& f.seen = f.black)
    (outside : ∀ q, pixel f.seen q = true → B q = pixel a q) : Accepts B f := by
  intro q h
  rw [outside q h,←same]
  cases eq : fits q <;> simp [pixel,eq,Nat.testBit_and] at h ⊢
  exact fun _ => h

end Highway.Census.KernelMacro
