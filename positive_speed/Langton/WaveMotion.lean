import Langton.WaveFamily

/-!
The displacement of a prescribed read word depends on the initial
heading alone. We reduce the 2,752-letter block and its 587-letter
prefix in the kernel and use the terminal pose to locate the episode.
-/

namespace Langton.Wave

def follow : ℕ → ℕ → Point → Dir → Point × Dir
  | 0, _, p, d => (p,d)
  | n+1, i, p, d =>
    let e := turn (waveBit i) d
    follow n (i+1) (p + vec e) e

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem follow_block : follow 2752 0 (0,0) .west = (delta,.west) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem follow_last : follow 587 0 (0,0) .west = ((-13,2),.north) := by
  decide +kernel

theorem follow_sound {s : State} {d : Dir} {n i : ℕ} (p : Point) (hd : s.dir = d)
    (hw : ∀ k < n, read s k = waveBit (i+k)) :
    ((run s n).pos - s.pos + p, (run s n).dir) = follow n i p d := by
  induction n generalizing s d i p with
  | zero => simp [run, follow, hd]
  | succ n ih =>
    have hb : s.board s.pos = waveBit i := hw 0 (Nat.succ_pos _)
    have hdir : (step s).dir = turn (waveBit i) d := by simp [step, hd, hb]
    have hpos : (step s).pos = s.pos + vec (turn (waveBit i) d) := by simp [step, hd, hb]
    have next : ∀ k < n, read (step s) k = waveBit (i+1+k) := by
      intro k hk
      have h := hw (1+k) (by omega)
      rw [← Nat.add_assoc] at h
      unfold read at h
      rw [run_add] at h
      exact h
    rw [follow, Nat.add_comm n 1, run_add, ← ih _ hdir next, hpos]
    rw [show run s 1 = step s by rfl]
    congr 1
    abel

def atBlock (j k : ℕ) : State := run (threeSeed j) (167037+4160*j + k*2752)

private theorem portion {j k n : ℕ} (hd : (atBlock j k).dir = .west)
    (len : k*2752 + n ≤ 22603 + 2752*j) :
    ((run (atBlock j k) n).pos - (atBlock j k).pos, (run (atBlock j k) n).dir) =
      follow n 0 (0,0) .west := by
  have h : ∀ i < n, read (atBlock j k) i = waveBit (0+i) := by
    intro i hi
    have hr := (threeBlack_wave j).1 (k*2752+i) (by omega)
    rw [← Nat.add_assoc] at hr
    unfold read at hr
    rw [run_add] at hr
    simpa [waveBit, Nat.mul_add_mod] using hr
  simpa using follow_sound (0,0) hd h

private theorem blocks (j k : ℕ) (hk : k ≤ j+8) :
    (atBlock j k).pos = (atBlock j 0).pos + (-20*(k : ℤ), -20*(k : ℤ)) ∧
      (atBlock j k).dir = .west := by
  induction k with
  | zero =>
    obtain ⟨_, _, script, _⟩ := closed j
    have hd := (script.before rfl rfl rfl (by omega)).1
    exact ⟨by simp, hd⟩
  | succ k ih =>
    obtain ⟨hp, hd⟩ := ih (by omega)
    have hs := (portion (n := 2752) hd (by omega)).trans follow_block
    have step_eq : atBlock j (k+1) = run (atBlock j k) 2752 := by
      unfold atBlock
      rw [← run_add]
      congr 1
      omega
    rw [step_eq]
    obtain ⟨he, hdir⟩ := Prod.mk.inj hs
    refine ⟨?_, hdir⟩
    rw [sub_eq_iff_eq_add.mp he, hp]
    simp [delta, Prod.ext_iff]
    omega

theorem anchored (j : ℕ) : (atBlock j 0).pos = (-13,-50) := by
  obtain ⟨u, h, script, _, endpoint⟩ := closed j
  obtain ⟨hp, hd⟩ := blocks j (j+8) le_rfl
  have hs := (portion (n := 587) hd (by omega)).trans follow_last
  have he := (Prod.mk.inj hs).1
  have ht := script.exit_state rfl rfl
  change run (threeSeed j) _ = _ at ht
  unfold atBlock at he
  rw [← run_add, show 167037+4160*j+(j+8)*2752+587 =
      167037+4160*j+(22603+2752*j) by omega, ht] at he
  change h.pos - (atBlock j (j+8)).pos = _ at he
  rw [endpoint, hp] at he
  simp [endPos, Prod.ext_iff] at he ⊢
  omega

end Langton.Wave

namespace Langton
open Wave

/-- Every full block starts at this exact pose. The displacement per
block is (-20,-20). The eventual highway travels by (2,-2) per period. -/
theorem threeBlack_motion (j k : ℕ) (hk : k ≤ j+8) :
    (run (threeSeed j) (167037+4160*j+k*2752)).pos =
      (-13-20*(k : ℤ), -50-20*(k : ℤ)) ∧
    (run (threeSeed j) (167037+4160*j+k*2752)).dir = .west := by
  obtain ⟨hp, hd⟩ := Wave.blocks j k hk
  refine ⟨?_, hd⟩
  rw [anchored] at hp
  refine hp.trans ?_
  simp [Prod.ext_iff]
  omega

end Langton
