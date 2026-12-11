import Langton.StackLayers
import Langton.StackLaunch

/-! All constructions use the unbounded lattice. The first-exit time
counts the update which lands outside. A square in this file is just an
observation region, with no wall and no change in the dynamics. -/
namespace Langton

open Stack Markers

def InBoard (w h : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < (w : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (h : ℤ)

def StartsIn (w h : ℕ) (s : State) : Prop :=
  InBoard w h s.pos ∧ ∀ p, s.board p = true → InBoard w h p

def FirstExit (w h : ℕ) (s : State) (t : ℕ) : Prop :=
  IsLeast {i : ℕ | ¬ InBoard w h (run s i).pos} t

def StandardAt (s : State) (t : ℕ) : Prop :=
  ∃ a : ℕ, ∀ i : ℕ, read s (t+i) = standardBit (a+i)

def FirstStandard (s : State) (t : ℕ) : Prop :=
  IsLeast {i : ℕ | StandardAt s i} t

theorem boards_finite (w h : ℕ) : Set.Finite {p | InBoard w h p} := by
  apply ((Set.finite_Ico (0:ℤ) w).prod (Set.finite_Ico (0:ℤ) h)).subset
  exact fun _ hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩

theorem StartsIn.finite {w h s} (h₀ : StartsIn w h s) : FiniteInk s :=
  (boards_finite w h).subset (fun p hp => h₀.2 p hp)

theorem firstExit_of_prefix {w h t s} (hin : ∀ i < t, InBoard w h (run s i).pos)
    (hout : ¬ InBoard w h (run s t).pos) : FirstExit w h s t :=
  ⟨hout,fun i hi => le_of_not_gt (fun hi' => hi (hin i hi'))⟩

namespace Stack

/-- Opposite signs exactly 104 apart exclude every earlier phase. -/
theorem first_of_fault {s : State} {t : ℕ} (ht : 0 < t)
    (last : read s (t-1) = false)
    (tail : ∀ j, read (run s t) j = standardBit (80+j)) :
    FirstStandard s t := by
  have hr (j : ℕ) : read s (t+j) = standardBit (80+j) := by
    simpa only [read,run_add] using tail j
  refine ⟨⟨80,hr⟩, ?_⟩
  rintro u ⟨a,ha⟩
  by_contra! hu
  have h : read s (t-1) = read s (t+103) := by
    conv_lhs => rw [show t-1 = u+(t-1-u) by omega,ha]
    conv_rhs => rw [show t+103 = u+(t-1-u+104) by omega,ha]
    unfold standardBit
    rw [show (a+(t-1-u))%104 = (a+(t-1-u+104))%104 by omega]
  rw [last,hr] at h
  exact (by decide : false ≠ standardBit (80+103)) h

private theorem patch_size (p : Point) (hp : color launchInk p = true) :
    -6 ≤ p.1 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 := by
  simp [color, launchInk] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

/-- End with a westbound tile. This uses an odd number 2k+1 of tiles
and avoids a parity split in the launch proof. -/
theorem square_family (n k N : ℕ) (hn : 1 ≤ n)
    (hx : 4*n+22 ≤ N) (hy : 10*k+13 ≤ N) :
    ∃ s : State, StartsIn N N s ∧ FiniteInk s ∧
      FirstExit N N s (clock n k + 72) ∧ FirstStandard s (clock n k) ∧
      TranslatesFrom (run s (clock n k)) 104 (-2,2) ∧
      ∀ j, read s (clock n k + j) = standardBit (80+j) := by
  classical
  let o : Point := (7,10*(k:ℤ)+3)
  let A (z : Point) := zone (width n) 0 (10*k) 5 (z-(8,0))
  have sub (z) (hz : A z) : InBoard N N z := by
    simp only [A,zone,Rect,width,Prod.fst_sub,Prod.snd_sub] at hz
    unfold InBoard
    omega
  have sep (z) (hz : front z) : ¬A (z+o) := by
    simp only [A,zone,Rect,width,o,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    simp [front] at hz
    omega
  obtain ⟨b,path⟩ := (layers n hn k 0).move (8,0)
  let s : State := ⟨fun z => if A z then b z else color launchInk (z-o),
     (width n-1, (0:ℤ)+3)+(8,0), .west⟩
  have hin (z : Point) (hz : s.board z = true) : InBoard N N z := by
    by_cases ha : A z
    · exact sub _ ha
    · have hp := patch_size (z-o) (by simpa [s,ha] using hz)
      simp only [o, Prod.fst_sub, Prod.snd_sub] at hp
      unfold InBoard
      omega
  obtain ⟨trace,he,hd,hl⟩ := path s rfl rfl (fun z hz => if_pos (show A z from hz))
  have ht : 0 < clock n k := by unfold clock cost; omega
  have start : StartsIn N N s := ⟨sub _ (trace 0 ht),hin⟩
  have ready : Ready (run s (clock n k)) o := by
    refine ⟨he.trans (by ext <;> simp [o]),hd,?_⟩
    intro z hz
    have avoid : ∀ i < clock n k, (run s i).pos ≠ z+o := by
      intro i hi h
      have hh : A (run s i).pos := trace i hi
      exact sep z hz (h ▸ hh)
    rw [untouched avoid]
    simp [s,sep z hz]
  obtain ⟨translation,bits⟩ := ready.forever
  refine ⟨s,start,start.finite,?_,first_of_fault ht hl bits,translation,
    fun j => by simpa only [read,run_add] using bits j⟩
  obtain ⟨lead,exit⟩ := ready.exit
  apply firstExit_of_prefix
  · intro i hi
    by_cases hh : i < clock n k
    · exact sub _ (trace i hh)
    · have h := lead (i-clock n k) (by omega)
      rw [←run_add,show clock n k + (i-clock n k) = i by omega] at h
      dsimp only [o] at h
      unfold InBoard
      omega
  · rw [run_add,exit]
    simp [InBoard,o]

end Stack
end Langton
