import Langton.F63Extrema

/-!
# A quadrant argument for B91

This alternative to §§3–4 of the December 16 proof uses only a finite
number of calls of each role in each specified quadrant. No bounds on
the periods of the roles or recurrence in their chronological order
are required. A family crossing the boundary of the chosen finite set
of roles must strictly enclose all contacts of the reference role.
The forbidden same-column nests then bound its height in the quadrant.
-/

namespace Langton.F63

variable {α β : Type*} [LinearOrder β]

/-- Edge sets unable to reach across a fixed interval have a finite
closed set of roles around any specified role. -/
def QuadCover (c : Calls α) (role : α → β) : Prop :=
  ∀ E : β → β → Prop,
    (∀ a b, E a b → a < b ∧ ∃ i, role i = a ∧ role (c.mate i) = b) →
    (∃ l r : β, ∀ a b, E a b → a < l → b ≤ r) →
    ∀ t : β, ∃ s : Finset β, t ∈ s ∧ ∀ a b, E a b → (a ∈ s ↔ b ∈ s)

namespace Quadrant
variable {c : Calls α} {b Y : ℤ}

def inside (b Y : ℤ) (p : Point) : Prop := 0 ≤ p.1 ∧ Y ≤ b*p.2

/-- Increasing the height by a single lattice step preserves the quadrant. -/
private theorem stays {p q : Point} (h : inside b Y p)
    (step : p.1 = q.1 ∨ p.2 = q.2)
    (rise : height 1 b p < height 1 b q) : inside b Y q := by
  simp only [inside,height,one_mul] at *
  rcases step with e|e
  · omega
  · rw [e] at rise h
    omega

private theorem axis (p : Point) (d : Dir) :
    p.1 = (p+vec d).1 ∨ p.2 = (p+vec d).2 := by
  cases d <;> simp [vec]

private theorem forced {S : Set α} (closed : c.Closed S) {i : α}
    (hi : i ∈ S) (q : inside b Y (c.pos i))
    (top : ∀ j ∈ S, inside b Y (c.pos j) →
      height 1 b (c.pos j) ≤ height 1 b (c.pos i)) :
    0 ≤ height 1 b (vec (c.dir i)) ∧
      height 1 b (vec (turn (c.color i) (c.dir i))) ≤ 0 := by
  obtain ⟨p,n⟩ := closed i hi
  constructor
  · by_contra! neg
    have rise : height 1 b (c.pos i) < height 1 b (c.pos (c.prev i)) := by
      rw [c.incoming i, height_add]
      omega
    apply not_le_of_gt rise (top _ p (stays q ?_ rise))
    rw [c.incoming i]
    exact (axis _ _).imp Eq.symm Eq.symm
  · by_contra! pos
    have rise : height 1 b (c.pos i) < height 1 b (c.pos (c.next i)) := by
      rw [c.outgoing i, height_add]
      omega
    apply not_le_of_gt rise (top _ n (stays q ?_ rise))
    rw [c.outgoing i]
    exact axis _ _

/-- The maximizing site cannot have both turn signs available in S.
Only the upper part of S needs to lie in the quadrant. -/
theorem max_outside (hb : b ≠ 0) {S : Set α} (closed : c.Closed S) {i : α}
    (hi : i ∈ S) (q : inside b Y (c.pos i))
    (top : ∀ j ∈ S, inside b Y (c.pos j) →
      height 1 b (c.pos j) ≤ height 1 b (c.pos i)) :
    c.mate i ∉ S := by
  intro hm
  obtain ⟨din,dout⟩ := forced closed hi q top
  obtain ⟨ein,eout⟩ := forced (b:=b) (Y:=Y) closed hm
    (by rw [c.mate_pos]; exact q) (by rw [c.mate_pos]; exact top)
  rw [c.mate_color] at eout
  have same := c.mate_axis i
  generalize c.dir i = d at din dout same
  generalize c.dir (c.mate i) = e at ein eout same
  generalize c.color i = sign at dout eout
  cases d <;> cases e <;> cases sign <;>
    simp [horizontal,height,turn,left,right,vec] at same din dout ein eout <;> omega

theorem bound_above (hb : b ≠ 0) {S : Set α} (closed : c.Closed S)
    (bounded : ∃ H : ℤ, ∀ i ∈ S, inside b Y (c.pos i) → height 1 b (c.pos i) ≤ H)
    {B : ℤ} (boundary : ∀ i ∈ S, inside b Y (c.pos i) → c.mate i ∉ S →
      height 1 b (c.pos i) ≤ B) :
    ∀ i ∈ S, inside b Y (c.pos i) → height 1 b (c.pos i) ≤ B := by
  intro i hi qi
  obtain ⟨H,hH⟩ := bounded
  let P (z : ℤ) := ∃ j ∈ S, inside b Y (c.pos j) ∧ height 1 b (c.pos j) = z
  have lim : ∀ z, P z → z ≤ H := by rintro _ ⟨j,hj,qj,rfl⟩; exact hH j hj qj
  obtain ⟨_,⟨m,hm,qm,rfl⟩,greatest⟩ :=
    Int.exists_greatest_of_bdd (P:=P) ⟨H,lim⟩ ⟨_,i,hi,qi,rfl⟩
  have top (j) (hj : j ∈ S) (qj : inside b Y (c.pos j)) :=
    greatest _ ⟨j,hj,qj,rfl⟩
  exact (top i hi qi).trans (boundary m hm qm (max_outside hb closed hm qm top))


/-- A bound on the reference role in the enlarged quadrant controls
each version whose two roles strictly enclose the reference role and
all its partners. -/
private theorem enclosure_bound (c : Calls α) (role : α → β) (ref l r : β)
    (b : ℤ) (D : ℕ) (hb : b = 1 ∨ b = -1)
    (degree : ∀ i, role i = ref →
      l ≤ role (c.mate i) ∧ role (c.mate i) ≤ r)
    (contact : ∀ x : ℤ, ∃ i, role i = ref ∧ (c.pos i).1 = x ∧ role (c.mate i) ≠ ref)
    (near : ∀ i j, role i < min (role j) (role (c.mate j)) →
      role j ≠ role (c.mate j) → max (role j) (role (c.mate j)) < role (c.mate i) →
      (c.pos j).1 = (c.pos i).1 → ((c.pos i).2 - (c.pos j).2).natAbs ≤ D)
    {Y H : ℤ} (bound : ∀ i, role i = ref → 0 ≤ (c.pos i).1 →
      Y - (D:ℤ) ≤ b*(c.pos i).2 → (c.pos i).1 + b*(c.pos i).2 ≤ H)
    {i : α} (before : role i < min ref l) (after : max ref r < role (c.mate i))
    (q : inside b Y (c.pos i)) :
    height 1 b (c.pos i) ≤ H + D := by
  obtain ⟨j,hr,x,other⟩ := contact (c.pos i).1
  obtain ⟨lo,hi⟩ := degree j hr
  have close := near i j
    (before.trans_le (min_le_min hr.ge lo))
    (by rw [hr]; exact Ne.symm other)
    ((max_le_max hr.le hi).trans_lt after) x
  obtain ⟨qx,qy⟩ := q
  have prox : b*(c.pos i).2 ≤ b*(c.pos j).2 + D := by
    rcases hb with rfl|rfl <;> omega
  have cap := bound j hr (x.symm ▸ qx) (by omega)
  simp only [height,one_mul]
  omega

end Quadrant

open Quadrant in
/-- Deterministic B91 obstruction. In each role, calls in any given
quadrant have an upper bound on x+b y. A single reference role has
external contacts in every column. The finite closure property is
required only for the families missing the reference neighborhood. -/
theorem no_quadrant (c : Calls α) (role : α → β) (ref : β) (b : ℤ) (D : ℕ)
    (hb : b = 1 ∨ b = -1)
    (prev : ∀ i, role (c.prev i) = role i) (next : ∀ i, role (c.next i) = role i)
    (inv : ∀ i, role (c.mate (c.mate i)) = role i)
    (finiteQ : ∀ (r : β) (X Y : ℤ), ∃ H : ℤ, ∀ i, role i = r →
      X ≤ (c.pos i).1 → Y ≤ b*(c.pos i).2 → (c.pos i).1 + b*(c.pos i).2 ≤ H)
    (degree : ∃ l r, ∀ i, role i = ref → l ≤ role (c.mate i) ∧ role (c.mate i) ≤ r)
    (contact : ∀ x : ℤ, ∃ i, role i = ref ∧ (c.pos i).1 = x ∧ role (c.mate i) ≠ ref)
    (near : ∀ i j, role i < min (role j) (role (c.mate j)) →
      role j ≠ role (c.mate j) → max (role j) (role (c.mate j)) < role (c.mate i) →
      (c.pos j).1 = (c.pos i).1 → ((c.pos i).2 - (c.pos j).2).natAbs ≤ D)
    (cover : QuadCover c role) : False := by
  classical
  obtain ⟨l,r,deg⟩ := degree
  let L := min ref l
  let R := max ref r
  let E := fun u v => u < v ∧ (u < L → v ≤ R) ∧
    ∃ i, role i = u ∧ role (c.mate i) = v
  have close := cover E (fun _ _ h => ⟨h.1,h.2.2⟩) ⟨L,R,fun _ _ h => h.2.1⟩
  obtain ⟨a,_,ax,_⟩ := contact 0
  let Y := b*(c.pos a).2
  have qa : inside b Y (c.pos a) := ⟨ax.ge,le_rfl⟩
  have bn : b ≠ 0 := by omega
  obtain ⟨H,cap⟩ := finiteQ ref 0 (Y - (D:ℤ))
  have control (w : α) := enclosure_bound c role ref l r b D hb deg contact near (Y:=Y) cap (i:=w)
  have uniform (i : α) (qi : inside b Y (c.pos i)) :
      height 1 b (c.pos i) ≤ H + D := by
    obtain ⟨s,here,closed⟩ := close (role i)
    let S := {j | role j ∈ s}
    have stable : c.Closed S := by
      intro j hj
      simpa only [S,Set.mem_setOf_eq,prev,next,and_self] using (show role j ∈ s from hj)
    have bounded : ∃ M : ℤ, ∀ j ∈ S, inside b Y (c.pos j) → height 1 b (c.pos j) ≤ M := by
      choose B hB using (fun t => finiteQ t 0 Y)
      refine ⟨(s.sup (fun t => (B t).natAbs) : ℕ),?_⟩
      intro j hj qj
      have h := hB (role j) j rfl qj.1 qj.2
      have u : (B (role j)).natAbs ≤ s.sup (fun t => (B t).natAbs) :=
        Finset.le_sup (f:=fun t => (B t).natAbs) hj
      simp only [height,one_mul]
      omega
    refine Quadrant.bound_above bn stable bounded ?_ i here qi
    intro j hj qj out
    have enc (w : α) (lt : role w < role (c.mate w))
        (cross : ¬ (role w ∈ s ↔ role (c.mate w) ∈ s))
        (qw : inside b Y (c.pos w)) : height 1 b (c.pos w) ≤ H + D := by
      have nope : ¬ (role w < L → role (c.mate w) ≤ R) :=
        fun miss => cross (closed _ _ ⟨lt,miss,w,rfl,rfl⟩)
      push_neg at nope
      exact control w nope.1 nope.2 qw
    change role j ∈ s at hj
    change role (c.mate j) ∉ s at out
    rcases lt_trichotomy (role j) (role (c.mate j)) with lt | eq | gt
    · exact enc j lt (fun eq => out (eq.mp hj)) qj
    · exact (out (eq ▸ hj)).elim
    · have bound := enc (c.mate j) (by rw [inv]; exact gt)
        (by rw [inv]; exact fun eq => out (eq.mpr hj))
        (by rw [c.mate_pos]; exact qj)
      rwa [c.mate_pos] at bound
  have all : c.Closed Set.univ := by simp [Calls.Closed]
  have impossible := Quadrant.bound_above bn all (Y:=Y)
    ⟨H+D,fun i _ => uniform i⟩ (B:=height 1 b (c.pos a)-1)
    (by simp) a (Set.mem_univ a) qa
  omega

end Langton.F63
