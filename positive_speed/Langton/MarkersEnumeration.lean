import Langton.MarkersCensus

/-!
Each four-letter prefix gives a small closed kernel computation.  The
concatenation lemma reassembles a census of all 1,024 ten-letter words.
The kernels of the separate checks are kept small to bound peak memory.
-/

namespace Langton.Markers

theorem mem_allWords (w : List Bool) (n : ℕ) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWords]
  | succ n ih =>
    cases w with
    | nil => simp [allWords]
    | cons b w => cases b <;> simp [allWords, ih]

theorem nodup_allWords (n : ℕ) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    rw [allWords, List.nodup_append]
    refine ⟨ih.map List.cons_injective, ih.map List.cons_injective, ?_⟩
    intro w hf ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    simp at ht

private def extend (p : List Bool) (n : ℕ) := (allWords n).map (p ++ ·)

private def census (ws : List (List Bool)) : ℕ × ℕ × ℕ × Bool :=
  let real := ws.filter physical
  (real.length, (real.filter legal).length, (real.filter (fun w => !legal w)).length,
    real.all (fun w => hasMarker w == !legal w))

private def merge (a b : ℕ × ℕ × ℕ × Bool) :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 && b.2.2.2)

private lemma split_census (n : ℕ) (p : List Bool) :
    census (extend p (n+1)) =
    merge (census (extend (p ++ [false]) n)) (census (extend (p ++ [true]) n)) := by
  have h : extend p (n+1) = extend (p ++ [false]) n ++ extend (p ++ [true]) n := by
    simp [extend, allWords, List.map_append, Function.comp_def]
  rw [h]
  simp [census, merge, List.filter_append, List.length_append, List.all_append]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem highway_windows_physical : standardTens.all physical = true := by decide +kernel

private theorem block0000 :
    census (extend [false, false, false, false] 6) = (20, 9, 11, true) := by decide +kernel

private theorem block0001 :
    census (extend [false, false, false, true] 6) = (35, 9, 26, true) := by decide +kernel

private theorem block0010 :
    census (extend [false, false, true, false] 6) = (36, 5, 31, true) := by decide +kernel

private theorem block0011 :
    census (extend [false, false, true, true] 6) = (26, 6, 20, true) := by decide +kernel

private theorem block0100 :
    census (extend [false, true, false, false] 6) = (25, 4, 21, true) := by decide +kernel

private theorem block0101 :
    census (extend [false, true, false, true] 6) = (36, 4, 32, true) := by decide +kernel

private theorem block0110 :
    census (extend [false, true, true, false] 6) = (34, 7, 27, true) := by decide +kernel

private theorem block0111 :
    census (extend [false, true, true, true] 6) = (12, 3, 9, true) := by decide +kernel

private theorem block1000 :
    census (extend [true, false, false, false] 6) = (12, 9, 3, true) := by decide +kernel

private theorem block1001 :
    census (extend [true, false, false, true] 6) = (34, 4, 30, true) := by decide +kernel

private theorem block1010 :
    census (extend [true, false, true, false] 6) = (36, 3, 33, true) := by decide +kernel

private theorem block1011 :
    census (extend [true, false, true, true] 6) = (25, 5, 20, true) := by decide +kernel

private theorem block1100 :
    census (extend [true, true, false, false] 6) = (26, 6, 20, true) := by decide +kernel

private theorem block1101 :
    census (extend [true, true, false, true] 6) = (36, 4, 32, true) := by decide +kernel

private theorem block1110 :
    census (extend [true, true, true, false] 6) = (35, 3, 32, true) := by decide +kernel

private theorem block1111 :
    census (extend [true, true, true, true] 6) = (20, 3, 17, true) := by decide +kernel

private theorem ten_census : census (allWords 10) = (448, 84, 364, true) := by
  rw [show allWords 10 = extend [] 10 by simp [extend]]
  simp only [split_census 9, split_census 8, split_census 7, split_census 6,
    List.cons_append, List.nil_append,
    block0000, block0001, block0010, block0011, block0100, block0101, block0110, block0111,
    block1000, block1001, block1010, block1011, block1100, block1101, block1110, block1111]
  rfl

theorem ten_counts :
    realizableTen.toFinset.card = 448 ∧ legalTen.toFinset.card = 84 ∧
    defectTen.toFinset.card = 364 := by
  have nd : realizableTen.Nodup := (nodup_allWords 10).filter _
  rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup (show legalTen.Nodup from nd.filter _),
    List.toFinset_card_of_nodup (show defectTen.Nodup from nd.filter _)]
  exact ⟨congrArg Prod.fst ten_census, congrArg (fun x => x.2.1) ten_census,
    congrArg (fun x => x.2.2.1) ten_census⟩

theorem ten_check :
    realizableTen.all (fun w => hasMarker w == !legal w) = true :=
  congrArg (fun x => x.2.2.2) ten_census

end Langton.Markers
