import Std

/-! The finite breadth-first verifier. Only the current and next admission
levels are retained during execution. Failure of any one-call check fails the
whole verification. Hash collisions use key equality in Lean's HashSet. -/
namespace Highway.Census.BreadthFirst

variable {α : Type} [BEq α] [Hashable α]

abbrev SetOf (α : Type) [BEq α] [Hashable α] := Std.HashSet α
abbrev Call (α : Type) := Bool → α → Option (List α)

def gather (call : Call α) (keep : Bool) : List α → SetOf α → Option (SetOf α)
  | [], acc => some acc
  | key::keys, acc =>
    match call keep key with
    | none => none
    | some returned => gather call keep keys (acc.insertMany returned)

/-- Keeping the join out of line forces both jobs to be started before
either result is demanded by the compiled program. -/
@[noinline] private def joinWorkers (left right : Task (Option (SetOf α))) : Option (SetOf α) :=
  match left.get,right.get with
  | some l,some r => some (l ∪ r)
  | _,_ => none

/-- Independent workers start with empty output sets and merge by full key
equality. Eight workers are used only when there is sufficient work. -/
def parallelGather (call : Call α) (keep : Bool) : Nat → List α → Option (SetOf α)
  | 0, work => gather call keep work ∅
  | n+1, work =>
    if work.length < 1024 then gather call keep work ∅ else
    let cut := work.length/2
    let left := Task.spawn (fun _ => parallelGather call keep n (work.take cut)) .dedicated
    let right := Task.spawn (fun _ => parallelGather call keep n (work.drop cut)) .dedicated
    joinWorkers left right

/-- The last call needs only the terminal checks; no thirteenth return is used. -/
def verify (call : Call α) : Nat → SetOf α → Bool
  | 0, _ => true
  | n+1, current =>
    match parallelGather call (decide (0<n)) 3 current.toList with
    | none => false
    | some next => verify call n next

/-- Logical names for intermediate sets. The compiled verifier above computes
each level once and discards it as soon as the next one is available. -/
def frontier (call : Call α) (initial : SetOf α) : Nat → SetOf α
  | 0 => initial
  | n+1 => (parallelGather call true 3 (frontier call initial n).toList).getD ∅

section Correctness

variable [LawfulBEq α]

private theorem gather_spec {call : Call α} {keep : Bool} {work : List α} {acc out : SetOf α}
    (h : gather call keep work acc = some out) :
    (∀ a ∈ acc, a ∈ out) ∧
    ∀ a ∈ work, ∃ xs, call keep a = some xs ∧ ∀ b ∈ xs, b ∈ out := by
  induction work generalizing acc with
  | nil =>
    change some acc = some out at h
    cases h; simp
  | cons a work ih =>
    cases hc : call keep a with
    | none => simp [gather,hc] at h
    | some xs =>
      simp only [gather,hc] at h
      have ⟨mono,covers⟩ := ih h
      refine ⟨fun b hb => mono b (Std.HashSet.mem_insertMany_list.mpr (Or.inl hb)),?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨xs,hc,fun x hx => mono x (Std.HashSet.mem_insertMany_list.mpr
          (Or.inr (List.contains_iff_mem.mpr hx)))⟩
      · exact covers b hb

private theorem parallel_spec {call : Call α} {keep : Bool} {work : List α} {out : SetOf α}
    {n : Nat} (h : parallelGather call keep n work = some out) :
    ∀ a ∈ work, ∃ xs, call keep a = some xs ∧ ∀ b ∈ xs, b ∈ out := by
  induction n generalizing work out with
  | zero => exact (gather_spec h).2
  | succ n ih =>
    unfold parallelGather at h
    split at h
    · exact (gather_spec h).2
    · let cut := work.length/2
      cases hl : parallelGather call keep n (work.take cut) with
      | none => simp only [cut] at hl; simp [joinWorkers,Task.spawn,hl] at h
      | some l =>
        cases hr : parallelGather call keep n (work.drop cut) with
        | none => simp only [cut] at hl hr; simp [joinWorkers,Task.spawn,hl,hr] at h
        | some r =>
          have hout : l ∪ r = out := by
            simp only [cut] at hl hr
            simpa only [joinWorkers,Task.spawn,hl,hr,Option.some.injEq] using h
          subst out
          intro a ha
          rw [←List.take_append_drop cut work] at ha
          rcases List.mem_append.mp ha with hleft|hright
          · obtain ⟨xs,hc,hs⟩ := ih hl a hleft
            exact ⟨xs,hc,fun b hb => Std.HashSet.mem_union_of_left (hs b hb)⟩
          · obtain ⟨xs,hc,hs⟩ := ih hr a hright
            exact ⟨xs,hc,fun b hb => Std.HashSet.mem_union_of_right (hs b hb)⟩

omit [LawfulBEq α] in
private theorem at_depth {call : Call α} {initial : SetOf α}
    (ok : verify call 13 initial = true) (j : Nat) (hj : j ≤ 12) :
    verify call (13-j) (frontier call initial j) = true := by
  induction j with
  | zero => exact ok
  | succ j ih =>
    specialize ih (by omega)
    let n := 12-j
    have hn : 13-j=n+1 := by dsimp [n]; omega
    have hn' : 13-(j+1)=n := by dsimp [n]; omega
    have hn0 : 0<n := by dsimp [n]; omega
    rw [hn,verify] at ih
    simp only [hn0,decide_true] at ih
    rw [hn']
    unfold frontier
    cases he : parallelGather call true 3 (frontier call initial j).toList with
    | none => simp [he] at ih
    | some next => simpa only [he,Option.getD_some] using ih

theorem terminal {call : Call α} {initial : SetOf α}
    (ok : verify call 13 initial = true) {j : Nat} (hj : j ≤ 12)
    {a : α} (mem : a ∈ frontier call initial j) :
    ∃ xs, call (decide (j<12)) a = some xs := by
  have pass := at_depth ok j hj
  rw [show 13-j=(12-j)+1 by omega,verify] at pass
  have flag : decide (0<12-j) = decide (j<12) := by
    by_cases h : j<12 <;> simp [h] <;> omega
  rw [flag] at pass
  cases he : parallelGather call (decide (j<12)) 3 (frontier call initial j).toList with
  | none => simp [he] at pass
  | some next =>
    obtain ⟨xs,hc,_⟩ := parallel_spec he _ (Std.HashSet.mem_toList.mpr mem)
    exact ⟨xs,hc⟩

theorem successors {call : Call α} {initial : SetOf α}
    (ok : verify call 13 initial = true) {j : Nat} (hj : j < 12)
    {a : α} (mem : a ∈ frontier call initial j) :
    ∃ xs, call true a = some xs ∧ ∀ b ∈ xs, b ∈ frontier call initial (j+1) := by
  have pass := at_depth ok j (by omega)
  rw [show 13-j=(12-j)+1 by omega,verify] at pass
  simp only [show 0<12-j by omega,decide_true] at pass
  cases he : parallelGather call true 3 (frontier call initial j).toList with
  | none => simp [he] at pass
  | some next =>
    obtain ⟨xs,hc,closed⟩ := parallel_spec he _ (Std.HashSet.mem_toList.mpr mem)
    exact ⟨xs,hc,fun b hb => by simpa only [frontier,he,Option.getD_some] using closed b hb⟩

end Correctness
end Highway.Census.BreadthFirst
