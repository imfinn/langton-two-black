import Langton.WaveWitness

/-!
Assemble the three finite checks into scripts. The terminal region is
also responsible for a statement about the infinite future. We track that
statement through translations and gluing, allowing the rest of the board
to be repainted arbitrarily.
-/

namespace Langton.Wave

def Promise (D : Point → Prop) (b : Paint) (h : Head) : Prop :=
  ∀ {s v}, Align D b h s v → read s 0 = true ∧ Highway (run s 39736)

theorem Promise.translate {D D' : Point → Prop} {b h} (hp : Promise D b h)
    (d : Point) (cover : ∀ p, D p → D' (p+d)) :
    Promise D' (shift d b) (h.shift d) := by
  intro s v ha
  apply hp (v := d+v)
  constructor
  · rw [ha.pos]
    simp only [Head.shift, add_assoc]
  · exact ha.dir
  · intro p hq
    rw [← add_assoc, ha.board _ (cover p hq)]
    simp [shift]

theorem Promise.glue {D L : Point → Prop} {b h c} (hp : Promise L b h)
    (cover : ∀ p, L p → D p ∧ p.1+p.2 < c) (r : Paint) :
    Promise D (splice c r b) h := by
  intro s v ha
  apply hp (v := v)
  refine ⟨ha.pos, ha.dir, ?_⟩
  intro p hq
  rw [ha.board _ (cover p hq).1, splice, if_pos (cover p hq).2]

theorem onwards_sound {out : Table} (ok : onwards out) :
    Promise (fun p => terminalRegion p) (paint out) stopHead := by
  intro s v a
  unfold onwards at ok
  obtain ⟨hb, ok⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · change s.board s.pos = true
    rw [a.pos, a.board _ (by decide)]
    exact hb
  split at ok
  · contradiction
  · next t h hw =>
    have valid := (walk_sound hw a).1
    apply cycle_sound ok (v := v)
    refine ⟨valid.pos, valid.dir, ?_⟩
    intro p hp
    exact valid.board _ (by simp [runway, terminalRegion] at *; exact hp.2)

theorem checked {r m z : Option Table}
    (ok : ((r.isSome && m.isSome) && (z.map onwards).getD false) = true) :
    (∃ t, r = some t) ∧ (∃ t, m = some t) ∧ ∃ t, z = some t ∧ onwards t := by
  cases r <;> cases m <;> cases z <;> simp_all

theorem start_script : ∃ out,
    Script (fun p => east p) out (paint ∅) zeroHead 44878 9707 [] (gate :: rest) := by
  obtain ⟨u, hu⟩ := (checked (r := startCheck) (m := slabCheck) (z := endCheck) certificate_ok).1
  exact ⟨paint u, replay_sound (show replay east 60000 ∅ zeroHead 44878 9707 [] (gate :: rest)
    = some u from hu)⟩

theorem slab_script : ∃ out,
    Script (fun p => strip p) out (paint ∅) gate 4160 2752 rest
      ((gate :: rest).map (Head.shift delta)) := by
  obtain ⟨u, hu⟩ := (checked (r := startCheck) (m := slabCheck) (z := endCheck) certificate_ok).2.1
  unfold slabCheck at hu
  exact ⟨paint u, replay_sound hu⟩

theorem end_script : ∃ out,
    Script (fun p => far p) out (paint seedMap) (gate.shift delta) 117999 10144
      (rest.map (Head.shift delta)) [stopHead] ∧
    Promise (fun p => terminalRegion p) out stopHead := by
  obtain ⟨u, hu, hof⟩ := (checked (r := startCheck) (m := slabCheck) (z := endCheck) certificate_ok).2.2
  unfold endCheck at hu
  exact ⟨paint u, replay_sound hu, onwards_sound hof⟩

/-- Every move in a closed script lies in the stated region. -/
theorem Script.stay {D out b h a n e w}
    (s : Script D out b h a n e w) (he : e = []) (hw : w.length = 1) :
    ∀ i < a+n, D (run (h.state b) i).pos := by
  induction s with
  | done => intro i hi; omega
  | @move b h a n e w loc ok rest ih =>
    have tail := ih he hw
    rw [move_state] at tail
    have hc : a + h.cost + (n + h.gain) = 1 + (a+n) := by
      cases hp : h.phase <;> simp [Head.cost, Head.gain, hp] <;> omega
    rw [hc]
    intro i hi
    cases i with
    | zero => exact loc
    | succ i =>
      rw [Nat.add_comm i, run_add]
      exact tail i (by omega)
  | start _ _ ih => exact ih he hw
  | east => contradiction
  | west => simp at hw

end Langton.Wave
