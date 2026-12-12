import Langton.StackReplay

/-!
# Connecting reflected seven-row tiles at spacing eight

The ant exits south from row zero. Every four moves it travels two
columns west, using white cells in the gap and two black cells left
by the completed tile. Nine final moves in the margin bring it to
the entry of the next reflected tile.
-/
namespace Langton.Packed
open Stack

/-- Cells outside the completed tile that the connector may read. -/
def linkZone (n : ℕ) (z : Point) : Prop :=
  Rect 0 (-1) (2*(n:ℤ)+5) 1 z ∨ (Rect (-3) (-3) 3 4 z ∧ (z.1 ≠ -1 ∨ -1 ≤ z.2))

private def corner : List Point := [(-1,0),(-2,0),(-3,-1),(-3,-2),(-2,-3)]

private def zone (k : ℕ) (z : Point) : Prop :=
  Rect 0 (-1) (2*(k:ℤ)+1) 1 z ∨ (Rect (-3) (-3) 3 4 z ∧ (z.1 ≠ -1 ∨ -1 ≤ z.2)) ∨ Rect 0 0 (2*(k:ℤ)) 1 z

private def ink (z : Point) : Bool :=
  if 0 ≤ z.1 ∧ z.2 = 0 then true else color corner z

private def tailZone (z : Point) : Bool :=
  decide (z = (0,-1) ∨ (-3 ≤ z.1 ∧ z.1 < 0 ∧ -3 ≤ z.2 ∧ z.2 ≤ 0 ∧ (z.1 ≠ -1 ∨ -1 ≤ z.2)))

private def cell (z : Point) : Bool :=
  decide ((1 ≤ z.1 ∧ z.1 ≤ 2 ∧ z.2 = -1) ∨ (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2 = 0))

private theorem tailCert :
    check tailZone (fun _ _ => true) (fun _ => true) (-1,-3) .east 9 0 corner (0,-1) .south := by
  decide +kernel

private theorem cellCert :
    check cell (fun _ _ => true) (fun _ => true) (0,-1) .south 4 0 [(0,0),(1,0)] (2,-1) .south := by
  decide +kernel

private theorem path (k : ℕ) (s : State) (hp : s.pos = (2*(k:ℤ),-1)) (hd : s.dir = .south)
    (hb : ∀ z, zone k z → s.board z = ink z) :
    (∀ i < 4*k+9, zone k (run s i).pos) ∧
    (run s (4*k+9)).pos = (-1,-3) ∧ (run s (4*k+9)).dir = .east := by
  induction k generalizing s with
  | zero =>
    have h (z : Point) (hz : tailZone z) : zone 0 z := by
      simp [tailZone,Prod.ext_iff] at hz
      simp [zone,Rect]
      omega
    obtain ⟨a,b,c,_⟩ := checked tailCert s (by simpa using hp) hd (by
      intro z hz
      rw [hb _ (h z hz),ink,if_neg]
      simp [tailZone,Prod.ext_iff] at hz
      omega)
    exact ⟨fun i hi => h _ (a i hi).1,b,c⟩
  | succ k ih =>
    let v : Point := (2*(k:ℤ),0)
    have sub (z : Point) (hz : cell z) : zone (k+1) (z+v) := by
      simp [cell] at hz
      simp [zone,Rect,v]
      omega
    obtain ⟨a,b,c,_⟩ := checked cellCert (shift v s)
        (by simp [shift,hp,v,Prod.ext_iff]; omega) hd (by
      intro z hz
      change s.board (z+v) = _
      rw [hb _ (sub z hz)]
      simp [cell] at hz
      apply Bool.eq_iff_iff.mpr
      simp [ink,color,corner,Prod.ext_iff,v]
      omega)
    have ch (i : ℕ) (hi : i < 4) : cell ((run s i).pos-v) := by
      have f := (a i hi).1
      rw [shift_run] at f
      exact f
    rw [shift_run] at b c
    have start : (run s 4).pos = (2*(k:ℤ),-1) := by
      change (run s 4).pos - v = _ at b
      simpa [v] using sub_eq_iff_eq_add.mp b
    have sub' (z : Point) (hz : zone k z) : zone (k+1) z := by
      simp [zone,Rect] at hz ⊢
      omega
    obtain ⟨a',b',c'⟩ := ih (run s 4) start c (by
      intro z hz
      rw [untouched,hb _ (sub' z hz)]
      intro i hi hi'
      have e := ch i hi
      rw [hi'] at e
      simp [cell,v] at e
      simp [zone,Rect] at hz
      omega)
    rw [show 4*(k+1)+9=4+(4*k+9) by omega,run_add]
    refine ⟨?_,b',c'⟩
    intro i hi
    by_cases first : i < 4
    · simpa using sub _ (ch i first)
    · rw [show i = 4 + (i-4) by omega,run_add]
      exact sub' _ (a' _ (by omega))

theorem link (n : ℕ) :
    ∃ ink : Point → Bool, ∀ s : State, s.pos = (2*(n:ℤ)+4,-1) → s.dir = .south →
      (∀ z, linkZone n z → s.board z = ink z) →
      (∀ x : ℤ, 0 ≤ x → x < 2*(n:ℤ)+4 → s.board (x,0) = true) →
      (∀ i < 4*n+17, linkZone n (run s i).pos ∨ Rect 0 0 (2*(n:ℤ)+4) 1 (run s i).pos) ∧
      (run s (4*n+17)).pos = (-1,-3) ∧ (run s (4*n+17)).dir = .east := by
  refine ⟨ink,fun s hp hd hb hrow => ?_⟩
  have hz (z : Point) (h : zone (n+2) z) :
      linkZone n z ∨ Rect 0 0 (2*(n:ℤ)+4) 1 z := by
    simp [zone,linkZone,Rect] at h ⊢
    omega
  have p := path (n+2) s (by rw [hp]; simp; omega) hd (by
    rintro ⟨x,y⟩ h
    rcases hz _ h with a|b
    · exact hb _ a
    simp [Rect] at b
    have : y = 0 := by omega
    subst y
    rw [hrow _ (by omega) (by omega)]
    simp [ink,b.1])
  rw [show 4*(n+2)+9=4*n+17 by omega] at p
  exact ⟨fun i hi => hz _ (p.1 _ hi),p.2⟩

end Langton.Packed
