import ShortestHighway.KernelMacro

namespace Highway.Census.KernelMacro

@[simp] theorem pixel_and (a b : Nat) (p : Pos) :
    pixel (a &&& b) p = (pixel a p && pixel b p) := by
  cases h : fits p <;> simp [pixel,h,Nat.testBit_and]

structure Entry where
  start : Pos
  heading : Dir
  length : Nat
  word : Nat
  frame : Frame
  deriving DecidableEq

def Entry.Valid (e : Entry) : Prop :=
  ∀ B, Accepts B e.frame → Segment e.start e.heading B e.word e.length e.frame

def atomic (e : Entry) : Bool := decide (traceFrom e.start e.heading e.word e.length = some e.frame)

theorem atomic_sound {e : Entry} (ok : atomic e = true) : e.Valid :=
  fun _ => traceFrom_sound (of_decide_eq_true ok)

/-- All tests use the original, fixed coordinate system. Words are packed
chronologically with the earliest read in bit zero. -/
def joins (a b e : Entry) : Prop :=
  e.start = a.start ∧ e.heading = a.heading ∧
  b.start = a.frame.pos ∧ b.heading = a.frame.dir ∧
  e.length = a.length+b.length ∧ e.word%2^a.length = a.word ∧ e.word >>> a.length = b.word ∧
  e.frame.pos = b.frame.pos ∧ e.frame.dir = b.frame.dir ∧
  e.frame.seen = a.frame.seen ||| b.frame.seen ∧
  e.frame.black &&& a.frame.seen = a.frame.black ∧
  (e.frame.black ^^^ a.frame.flips) &&& b.frame.seen = b.frame.black ∧
  e.frame.flips = a.frame.flips ^^^ b.frame.flips

instance (a b e : Entry) : Decidable (joins a b e) := inferInstanceAs (Decidable (_ ∧ _))

theorem joins_sound {a b e : Entry} (av : a.Valid) (bv : b.Valid) (ok : joins a b e) : e.Valid := by
  obtain ⟨start,heading,connP,connD,len,low,high,ep,ed,seen,blackA,blackB,flips⟩ := ok
  intro B accept
  let s : State := ⟨a.start,a.heading,B⟩
  have acceptA : Accepts B a.frame := by
    intro q h
    have eq := accept q (by simp [seen,h])
    rw [←blackA,pixel_and,h,Bool.and_true,eq]
  have ar := av B acceptA
  let u := run s a.length
  have acceptB : Accepts u.board b.frame := by
    intro q h
    have eq := accept q (by simp [seen,h])
    change (run (⟨a.start,a.heading,B⟩ : State) a.length).board q = _
    rw [ar.board,←blackB,pixel_and,pixel_xor,h,Bool.and_true,eq]
  have bRun := bv u.board acceptB
  have uEq : (⟨b.start,b.heading,u.board⟩ : State) = u := by
    have pu : u.pos = a.frame.pos := ar.pos
    have du : u.dir = a.frame.dir := ar.dir
    rw [connP,connD,←pu,←du]
  obtain ⟨bp,bd,bb,br,bi⟩ := bRun
  rw [uEq] at bp bd bb br bi
  have poses (i : Nat) : run s (a.length+i) = run u i := run_add .. 
  change Segment _ _ B _ _ _
  rw [start,heading,len]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (congrArg State.pos (poses _)).trans (bp.trans ep.symm)
  · exact (congrArg State.dir (poses _)).trans (bd.trans ed.symm)
  · intro q
    change (run s _).board q = _
    rw [poses,bb,flips,pixel_xor]
    exact congrArg (fun bit => bit ^^ pixel b.frame.flips q) (ar.board q) |>.trans (Bool.xor_assoc ..)
  · intro i hi
    by_cases first : i < a.length
    · have h := congrArg (fun z : Nat => z.testBit i) low
      simp only [Nat.testBit_mod_two_pow,first,decide_true,Bool.true_and] at h
      exact (ar.reads i first).trans h.symm
    · let j := i-a.length
      have eq : i=a.length+j := by dsimp [j]; omega
      have small : j<b.length := by omega
      have bit := congrArg (fun z : Nat => z.testBit j) high
      simp only [Nat.testBit_shiftRight] at bit
      change WordCriterion.readAt s i = _
      rw [eq,WordCriterion.readAt,poses]
      exact (br _ small).trans (by simpa [Nat.add_comm] using bit.symm)
  · intro i hi
    by_cases first : i < a.length
    · exact ar.inside i first
    · let j := i-a.length
      have eq : i=a.length+j := by dsimp [j]; omega
      change 0 ≤ (run s i).pos.1
      rw [eq,poses]
      exact bi _ (by omega)

end Highway.Census.KernelMacro

namespace Highway.Census.KernelMacro

/-- Insert three empty 64-bit lanes after each compact column. The numerical
decoder is only a representation choice. All decoded masks undergo the same
semantic checks as directly supplied masks. -/
private def spreadStage (value mask shift : Nat) : Nat :=
  (value ||| (value <<< shift)) &&& mask

def expand (v : Nat) : Nat :=
  let v := spreadStage v 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1536
  let v := spreadStage v 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 768
  let v := spreadStage v 0xffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff 384
  let v := spreadStage v 0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff 192
  v <<< 96

def headingOf (n : Nat) : Dir :=
  match n%4 with | 0 => .north | 1 => .east | 2 => .south | _ => .west

def locus (u : Nat) : Pos := (((u/64 : Nat) : Int)-1, ((u%64 : Nat) : Int)-32)

def field (v width i : Nat) : Nat := (v >>> (width*i)) % (2^width)

structure AtlasPage where
  bitmapWidth : Nat
  wordWidth : Nat
  poses : Nat
  words : Nat
  seen : Nat
  black : Nat
  flips : Nat

def AtlasPage.entry (p : AtlasPage) (i : Nat) : Entry :=
  let s := field p.poses 34 i
  let start := field s 13 0
  let stop := field s 13 1
  ⟨locus (start/4), headingOf start, s >>> 26, field p.words p.wordWidth i,
   ⟨locus (stop/4),headingOf stop,expand (field p.seen p.bitmapWidth i),
    expand (field p.black p.bitmapWidth i),expand (field p.flips p.bitmapWidth i)⟩⟩

inductive Atlas where
  | page (a : AtlasPage) (n : Nat)
  | join (cut : Nat) (left right : Atlas)

def Atlas.at (t : Atlas) (i : Nat) : Entry :=
  match t with
  | .page p _ => p.entry i
  | .join k l r => if i<k then l.at i else r.at (i-k)

def Atlas.size : Atlas → Nat
  | .page _ n => n
  | .join k _ r => k+r.size

def Atlas.Valid (a : Atlas) : Prop := ∀ i < a.size, (a.at i).Valid

theorem valid_join {l r} (lv : l.Valid) (rv : r.Valid) :
    (Atlas.join l.size l r).Valid := by
  intro i h
  by_cases lt : i<l.size
  · simpa [Atlas.at,lt] using lv i lt
  · simp only [Atlas.size] at h
    simpa only [Atlas.at,lt,ite_false] using rv (i-l.size) (by omega)

def checkedAtom (p : AtlasPage) (n : Nat) :=
  (List.range n).all fun i => atomic (p.entry i)

theorem page_atomic {p n} (ok : checkedAtom p n = true) : (Atlas.page p n).Valid := by
  intro i hi
  exact atomic_sound (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

/-- Child references are untrusted indices. A checked join validates both
subtraces against the proposed longer trace. -/
def checkedLinks (lower : Atlas) (p : AtlasPage) (n width refs : Nat) : Bool :=
  (List.range n).all fun i =>
    let a := field refs width (2*i)
    let b := field refs width (2*i+1)
    decide (a<lower.size ∧ b<lower.size ∧ joins (lower.at a) (lower.at b) (p.entry i))

theorem page_links {lower p n width refs} (base : lower.Valid)
    (ok : checkedLinks lower p n width refs = true) : (Atlas.page p n).Valid := by
  intro i hi
  have h := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  exact joins_sound (base _ h.1) (base _ h.2.1) h.2.2

end Highway.Census.KernelMacro
