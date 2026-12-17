import Langton.B92SourceMotion
import Langton.B92Blocks
import Mathlib.Data.Nat.Nth

/-!
# B92. Selecting repeated copies of one tilted source

Choose one call at column zero on each separated source. Thin first by
the finite motion palette, then by height modulo its vertical drift.
The remaining quotients either repeat a value infinitely often or have
a subsequence with arbitrarily large prescribed gaps.
-/

namespace Langton.F63.B92
open Finset

private theorem thin {α : Type} [Finite α] (f : ℕ → α) :
    ∃ (u : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i, f (φ i) = u := by
  obtain ⟨u,inf⟩ := Finite.exists_infinite_fiber f
  have h : {n | f n = u}.Infinite := Set.infinite_coe_iff.mp inf
  exact ⟨u,_,Nat.nth_strictMono h,Nat.nth_mem_of_infinite h⟩

private theorem thin_heights (f : ℕ → ℤ) (d : ℤ) (hd : d ≠ 0) :
    ∃ (φ : ℕ → ℕ) (r : ℤ) (a : ℕ → ℤ), StrictMono φ ∧ ∀ i, f (φ i) = r + a i * d := by
  let A := Set.Ico (0:ℤ) (d.natAbs:ℤ)
  letI : Finite A := Set.finite_coe_iff.mpr (Set.finite_Ico _ _)
  let color : ℕ → A := fun i => ⟨f i % d,Int.emod_nonneg _ hd,Int.emod_lt _ hd⟩
  obtain ⟨u,φ,mono,hu⟩ := thin color
  refine ⟨φ,u.val,(fun i => f (φ i) / d),mono,fun i => ?_⟩
  have eq : f (φ i) % d = u.val := congrArg Subtype.val (hu i)
  rw [←eq,mul_comm,Int.emod_def,sub_add_cancel]

private theorem thin_spread (a : ℕ → ℤ) (M : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∀ j, a (φ j) = a (φ 0)) ∨
      ∀ j l, j ≠ l → M < (a (φ j) - a (φ l)).natAbs) := by
  by_cases bdd : ∃ b, ∀ n, (a n).natAbs ≤ b
  · obtain ⟨b,hb⟩ := bdd
    let B := Set.Icc (-(b:ℤ)) (b:ℤ)
    letI : Finite B := Set.finite_coe_iff.mpr (Set.finite_Icc _ _)
    let color : ℕ → B := fun i => ⟨a i,by have := hb i; constructor <;> omega⟩
    obtain ⟨u,φ,mono,hu⟩ := thin color
    exact ⟨φ,mono,Or.inl (fun i => congrArg Subtype.val ((hu i).trans (hu 0).symm))⟩
  push_neg at bdd
  have step (n : ℕ) : ∃ l : ℕ, n < l ∧ (a n).natAbs + M < (a l).natAbs := by
    let b := (range (n+1)).sup (fun i => (a i).natAbs)
    have le (i : ℕ) (e : i ≤ n) : (a i).natAbs ≤ b :=
      le_sup (f := fun i => (a i).natAbs) (mem_range.mpr (by omega))
    obtain ⟨l,hl⟩ := bdd (b+M)
    refine ⟨l,?_,lt_of_le_of_lt (Nat.add_le_add_right (le n le_rfl) M) hl⟩
    by_contra! h
    have := le l h
    omega
  choose next hn using step
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ n => next n)
  have mono : StrictMono φ := strictMono_nat_of_lt_succ (fun i => (hn (φ i)).1)
  have grow (i : ℕ) : (a (φ i)).natAbs + M < (a (φ (i+1))).natAbs := (hn (φ i)).2
  have inc : StrictMono (fun i => (a (φ i)).natAbs) :=
    strictMono_nat_of_lt_succ (fun i => lt_of_le_of_lt (Nat.le_add_right _ _) (grow i))
  have gt (i j : ℕ) (lt : i < j) : (a (φ i)).natAbs + M < (a (φ j)).natAbs :=
    (grow i).trans_le (inc.monotone lt)
  refine ⟨φ,mono,Or.inr fun i j ne => ?_⟩
  rcases lt_or_gt_of_ne ne with l|r
  · have := gt i j l
    omega
  · have := gt j i r
    omega


namespace Replay
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

/-- Choose registrations of one common motion, all at column zero. -/
private theorem same_sources (p : h.Priority) (esc : Escapes x)
    (cof : ∀ t : h.Role, ∃ s, t < s ∧ h.Source s) :
    ∃ (U : Motion) (u : ℕ → Word), U.P ≤ Q R k ∧
      (∀ i, h.Source (h.role (u i))) ∧ (∀ i, CopyAt x U (u i)) ∧
      (∀ i, (pos x (u i)).1 = 0) ∧ h.Separate (fun i => h.role (u i)) := by
  obtain ⟨s,pure,sp⟩ := h.separated_sources p cof
  choose v role col _ using fun i => h.touches esc (s i) 0
  have src (i : ℕ) : h.Source (h.role (v i)) := (role i).symm ▸ pure i
  let T := {U : Motion | U.P ≤ Q R k}
  letI : Finite T := Set.finite_coe_iff.mpr (finite_palette _)
  have ex (i : ℕ) : ∃ U : T, CopyAt x U.val (v i) := by
    obtain ⟨U,hq,cp⟩ := h.motion esc (v i) (src i)
    exact ⟨⟨U,hq⟩,cp⟩
  choose color copies using ex
  obtain ⟨U,φ,mono,eq⟩ := thin color
  refine ⟨U.val,v ∘ φ,U.property,(fun i => src _),?_,(fun i => col _),?_⟩
  · intro i
    rw [←eq i]
    exact copies _
  · intro i j lt
    simp only [Function.comp_apply,role]
    exact sp _ _ (mono lt)

/-- Any prescribed number of disjoint registrations with common phase
and either identical base sites or separated vertical translations. -/
theorem blocks (p : h.Priority) (esc : Escapes x)
    (cof : ∀ t : h.Role, ∃ s, t < s ∧ h.Source s) (m M : ℕ) :
    ∃ U : Motion, U.P ≤ Q R k ∧ Nonempty (h.Blocks m M U) := by
  obtain ⟨U,u,hq,pure,cp,col,sp⟩ := h.same_sources p esc cof
  obtain ⟨φ,r,a,mono,split⟩ :=
    thin_heights (fun i => (pos x (u i)).2) U.drift.2 (U.tilted false)
  obtain ⟨ψ,inc,spread⟩ := thin_spread a M
  let w := fun i => u (φ (ψ i))
  have sep (i j : ℕ) (lt : i < j) : h.role (w i) < h.role (w j) ∧
      ∀ v, h.role v = h.role (w i) → h.role (v*star) < h.role (w j) :=
    sp _ _ (mono (inc lt))
  have roles : StrictMono (fun i => h.role (w i)) := fun _ _ e => (sep _ _ e).1
  refine ⟨U,hq,⟨{
    base := w 0
    source := pure _
    motion := cp _
    s := fun i => w i.val
    pure := fun i => pure _
    copies := fun i => cp _
    separate := fun i j lt => (sep i.val j.val lt).2
    g := fun i => a (ψ i.val) - a (ψ 0)
    shift := ?_
    spread := ?_
    low := h.role (w 0)
    high := h.role (w m)
    le := roles.monotone (Nat.zero_le m)
    left := fun i => roles.monotone (Nat.zero_le i.val)
    right := fun i v e => ((sep i.val m i.isLt).2 v e).le
    }⟩⟩
  · intro i
    apply Prod.ext
    · simp [w,col]
    · simp only [w,Prod.snd_add,split]
      ring
  · rcases spread with equal|gap
    · exact Or.inl fun i => sub_eq_zero.mpr (equal _)
    · refine Or.inr fun i j ne => ?_
      rw [sub_sub_sub_cancel_right]
      exact gap _ _ (fun eq => ne (Fin.ext eq))

end Replay
end Langton.F63.B92
