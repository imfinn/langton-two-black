import Langton.PackedMirror
import Langton.PackedTile
import Langton.PackedLink

/-!
# A square with a seven-row passage every eight rows

Each connector reuses the black row left by its own strip. Only the first
part of the proof uses the actual final paint. Once we have one complete
strip with connector, the reflected copies have disjoint read sets.
-/
namespace Langton.Packed
open Stack

theorem strip (n : ℕ) (hn : 1 ≤ n) : segment n := by
  classical
  obtain ⟨ink,h⟩ := tile n hn
  obtain ⟨extra,l⟩ := link n
  have dis (z : Point) (ha : linkZone n z) (hb : Rect 0 0 (4*(n:ℤ)+8) 7 z) : False := by
    simp only [linkZone,Rect] at ha hb
    omega
  refine ⟨fun z => if linkZone n z then extra z else ink z,fun s hp hd hb => ?_⟩
  obtain ⟨first,pos,dir,row⟩ := h s hp hd (by
    intro z hz
    have neg : ¬linkZone n z := fun hit => dis _ hit hz
    simpa [neg] using hb z (by simp only [area,Rect] at hz ⊢; omega))
  obtain ⟨next,last,orient⟩ := l _ pos dir (by
    intro z hz
    rw [untouched (s:=s) (t:=40*n^2+160*n+83) (z:=z)
      (fun i hi e => dis _ hz (e ▸ first i hi))]
    have sub : area n z := by simp only [area,linkZone,Rect] at hz ⊢; omega
    simpa [hz] using hb z sub) row
  refine ⟨?_,by rw [run_add]; exact last,by rw [run_add]; exact orient,Nat.zero_le _⟩
  intro i hi
  by_cases early : i < 40*n^2+160*n+83
  · have a := first i early
    simp only [area,Rect] at a ⊢
    omega
  · rw [show i = 40*n^2+160*n+83+(i-(40*n^2+160*n+83)) by omega,run_add]
    have a := next (i-(40*n^2+160*n+83)) (by omega)
    simp only [area,linkZone,Rect] at a ⊢
    omega

/-- Exact first exit of the alternating stack, including the last move. -/
theorem stack {n m N : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hx : 4*n+13 ≤ N) (hy : 8*m ≤ N+1) :
    ∃ s, StartsIn N N s ∧ FirstExit N N s (duration n m) := by
  apply square hm hx hy (strip n hn)
  obtain ⟨ink,h⟩ := tile n hn
  refine ⟨ink,fun s hp hd hb => ?_⟩
  obtain ⟨path,pos,dir,_⟩ := h s hp hd hb
  exact ⟨path,pos,dir,Nat.zero_le _⟩

/-- All permitted parameter choices in this family have time at most 5N³/16. -/
theorem duration_upper {n m N : ℕ} (hx : 4*n+13 ≤ N) (hy : 8*m ≤ N+1) :
    16*duration n m ≤ 5*N^3 := by
  calc
    _ ≤ 16*(m*(40*n^2+160*n+83)+m*(4*n+17)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le m 1)) _)
    _ = 8*m*(80*n^2+328*n+200) := by ring
    _ ≤ (N+1)*(5*(N-4)^2) := by
      apply Nat.mul_le_mul hy
      have := Nat.pow_le_pow_left (by omega : 4*n+9 ≤ N-4) 2
      nlinarith
    _ ≤ _ := by
      set k := N-4
      have e : N = k+4 := by omega
      rw [e]
      nlinarith

theorem clock_lower (N : ℕ) (hN : 26 ≤ N) :
    5*(N-8)^3 ≤ 16*duration ((N-13)/4) ((N+1)/8) := by
  let n := (N-13)/4
  let m := (N+1)/8
  change 5*(N-8)^3 ≤ 16*duration n m
  set k := N-8
  have hk : 18 ≤ k := by omega
  have hw : k ≤ 4*n+8 := by unfold n; omega
  have hh : k+2 ≤ 8*m := by unfold m; omega
  calc
    _ ≤ (k+2)*(5*k^2-154) := by
      have le : 154 ≤ 5*k^2 := by nlinarith
      have a := Nat.sub_add_cancel le
      have b := congrArg (fun x => (k+2)*x) a
      dsimp at b
      nlinarith [Nat.mul_le_mul_right k hk]
    _ ≤ 8*m*(2*(40*n^2+160*n+83)) := by
      apply Nat.mul_le_mul hh
      have := Nat.pow_le_pow_left hw 2
      have := Nat.sub_add_cancel (show 154 ≤ 5*k^2 by nlinarith)
      nlinarith
    _ = 16*(m*(40*n^2+160*n+83)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- The floor choices work for every sufficiently large side. -/
theorem witness (N : ℕ) (hN : 26 ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧ 5*(N-8)^3 ≤ 16*t ∧ 16*t ≤ 5*N^3 := by
  let n := (N-13)/4
  let m := (N+1)/8
  have hx : 4*n+13 ≤ N := by unfold n; omega
  have hy : 8*m ≤ N+1 := by unfold m; omega
  obtain ⟨s,hs,ht⟩ := stack (by unfold n; omega) (by unfold m; omega) hx hy
  refine ⟨s,duration n m,hs,ht,?_,duration_upper hx hy⟩
  exact clock_lower N hN

theorem square_lower (N : ℕ) (hN : 26 ≤ N) :
    5*(N-8)^3 ≤ 16*unrestrictedSquareExit N := by
  obtain ⟨s,t,hs,ht,lo,_⟩ := witness N hN
  exact lo.trans (Nat.mul_le_mul_left _ ((unrestricted_square_cubic N hN).1.2
    (show t ∈ allSquareExits N from ⟨s,hs,ht⟩)))

end Langton.Packed
