import ShortestHighway.Census.Check
namespace Highway.KernelCensus
open LangtonsAnt

abbrev Pose := Point × Direction

def advance (q : Pose) (b : Bool) : Pose :=
  let d := turn b q.2
  (move q.1 d,d)

def walk (w : Nat) : Nat → Pose → Pose
  | 0, q => q
  | n+1, q => walk (w >>> 1) n (advance q (w.testBit 0))

private def translate (p : Point) (q : Pose) : Pose := ((p.1+q.1.1,p.2+q.1.2),q.2)

private theorem advance_trans (p : Point) (q : Pose) (b : Bool) :
    advance (translate p q) b = translate p (advance q b) := by
  unfold advance translate
  cases turn b q.2 <;> simp [move, Int.add_assoc,Int.sub_eq_add_neg]

private theorem walk_trans (w n : Nat) (p : Point) (q : Pose) :
    walk w n (translate p q) = translate p (walk w n q) := by
  induction n generalizing w q with
  | zero => rfl
  | succ n ih => simp only [walk,advance_trans,ih]

private theorem walk_add (w n m : Nat) (q : Pose) :
    walk w (n+m) q = walk (w >>> n) m (walk w n q) := by
  induction n generalizing w q with
  | zero => simp [walk]
  | succ n ih =>
    rw [Nat.succ_add,walk,walk,ih,Nat.shiftRight_add]
    rw [←Nat.shiftRight_add, ←Nat.shiftRight_add, Nat.add_comm 1 n]

private theorem walk_agrees {a b : Nat} (n : Nat) (q : Pose)
    (eq : ∀ i<n, a.testBit i = b.testBit i) : walk a n q = walk b n q := by
  induction n generalizing a b q with
  | zero => rfl
  | succ n ih =>
    simp only [walk,eq 0 (by omega)]
    apply ih
    intro i hi; simp only [Nat.testBit_shiftRight]; exact eq _ (by omega)

private def dirCode : Direction → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

private def byteTable : Nat := 0xd085084c8d484cad46d0650a50ad06cc654acc8548508d08508d08cc8548cca546506d0ad0a5064c6d4a4c8d48d085084c8d48d08508d0a5064c6d4ad4a4c6486d8a488d88d484c8d484c8488d8848ad86d464ca4cad46d0650ad085084c8d484cad46d0650ad085084c8d48d484c8488d8848ad86d464cad464ca48ad8648cd84d444cc4ccd44d0450cd0650a4cad46d0650a4cad464ccd44d0450c50cd04cc454ccc654a50ad0650ad06cc654acc8548508d08d085084c8d484cad46d0650a50ad06cc654acc8548508d08d085084c8d484cad46d0650ad0650a4cad464ccd44d0450c50cd04cc454ccc654a50ad06cc654a50ad0650cd04cc454c54ccc4c8458cc8658a54acc654acc6c8658ac88588548cc8cc8548508d0850ad06cc654acc8548508d0850ad06cc654a54acc6c8658ac88588548cc8548cc8c88588c8a586546ccacca546506d0a508d08cc8548508d08cc8548cca546506d0ad0a5064c6d4a4c8d48d08508d085084c8d484cad46d0650a50ad06cc654acc8548508d0890810810a90614a8c68c81481488c88ca14690a10610890810890890a10694a0c60c89489480c80ca94610a90690810810a9069081089480c80ca9469460ca0cc94410c90490610a90610a10c90414c8c48c614a14a8c68c814890810810a90614a8c68c814890810810a90690610a10c90414c8c48c614a8c614a14c8c418c88488618a18a8868881888c814814a8c68c814814a8c618a88688818818888888a1868ca1461488c81488c88ca14690a10610890890810810a90614a8c68c81481488c88ca14690a10610890890810810a90614a8c68c81488c814814a8c618a88688818818888888a1868ca1461488c88ca1461488c818888888a18618688a88c1848cc1441468ca1468ca8cc14490c10410690a90a1061089081488c88ca14690a1061089081488c88ca1461468ca8cc14490c10410690a10690a90c10494c0c40c694a94a0c60c894810890890a10610890890a10694a0c60c89489480c80ca94610a90690810890810810a90614a8c68c81481488c88ca14690a106108908508d08d484c8d464ca50ad06d0650a54acc6548cc8d08508d08508548cc8546ccad0a506506d0ad4a4c6d484c8508d08d484c8508d08506d0ad4a4c64c6d4ad8a486d884884c8d484c8d48d88488d8648a4cad46d464ca50ad06508d08d484c8d464ca50ad06508d08d484c84c8d48d88488d8648a4cad464cad46d8648ad8448c4ccd44d444cc50cd0450ad06d464ca50ad06d464cad444cc50cd04d0450c54ccc454acc6d0650ad0650a54acc6548cc8d08508508d08d484c8d464ca50ad06d0650a54acc6548cc8d08508508d08d484c8d464ca50ad0650ad06d464cad444cc50cd04d0450c54ccc454acc6d0650a54acc6d0650ad0450c54ccc4cc454c58cc8458ac86cc654acc654a58ac86588c88cc8548548cc8d08508d0650a54acc6548cc8d08508d0650a54acc6cc654a58ac86588c88cc8548cc8548588c88586c8acca546546ccad0a506d08508548cc8d08508548cc8546ccad0a506506d0ad4a4c6d484c8508d08508d08d484c8d464ca50ad06d0650a54acc6548cc8d0850810890890610a8c614a1488c88c81481468ca10690a90810890810810690a0c694a9480c80c89489460ca90610a10890890610a1089080c89489460ca0ca9469440cc90410c10a90610a90690410c8c414c14a8c68c614a1488c810890890610a8c614a1488c810890890610a10a90690410c8c414c14a8c614a8c68c414c88418c18a88688618a1888881488c88c614a1488c88c614a88618a18888888818818688a1468ca8c81488c81481468ca10690a90810810890890610a8c614a1488c88c81481468ca10690a90810810890890610a8c614a1488c81488c88c614a88618a18888888818818688a1468ca8c81481468ca8c814888818818688a88a18618488c1448cc8ca1468ca1461448cc10490c90a10610690a9081088c81481468ca10690a9081088c81481468ca8ca1461448cc10490c90a10690a10610490c0c494c94a0c60c694a9480c890810810690a90810810690a0c694a9480c80c89489460ca90610a10890810890890610a8c614a1488c88c81481468ca10690a908108

def bytePose (w : Nat) (d : Direction) : Pose :=
  let n := byteTable >>> (12*(256*dirCode d+w))
  ((((n%32:Nat):Int)-8,(((n>>>5)%32:Nat):Int)-8),
    match (n>>>10)%4 with | 0 => .north | 1 => .east | 2 => .south | _ => .west)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem byteProof (w : Fin 256) (d : Direction) :
    bytePose w.val d = walk w.val 8 ((0,0),d) := by
  cases d <;> revert w <;> decide +kernel

private theorem block_spec (w : Nat) (q : Pose) :
    translate q.1 (bytePose (w%256) q.2) = walk w 8 q := by
  rw [byteProof ⟨w%256,Nat.mod_lt _ (by decide)⟩,←walk_trans]
  obtain ⟨⟨x,y⟩,d⟩ := q
  simp only [translate,Int.add_zero]
  apply walk_agrees
  intro j hj
  change (w % (2^8)).testBit j = w.testBit j
  simp only [Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and]

def byteWalk (w : Nat) : Nat → Pose → Pose
  | 0, q => q
  | k+1, q => byteWalk (w >>> 8) k (translate q.1 (bytePose (w%256) q.2))

private theorem byteWalk_spec (w k : Nat) (q : Pose) : byteWalk w k q = walk w (8*k) q := by
  induction k generalizing w q with
  | zero => rfl
  | succ k ih =>
    rw [byteWalk, ih,block_spec,show 8*(k+1)=8+8*k by omega,walk_add]

def quickPose (w P : Nat) : Pose :=
  walk (w >>> (8*(P/8))) (P%8) (byteWalk w (P/8) ((0,0),.north))

private theorem walk_trace (w n : Nat) :
    walk w n ((0,0),.north) = wordTrace w.testBit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=n+1 by rfl,walk_add,ih]
    simp [walk,advance,wordTrace]

theorem quickPose_spec (w P : Nat) : quickPose w P = wordTrace w.testBit P := by
  rw [quickPose,byteWalk_spec,←walk_add,Nat.div_add_mod,walk_trace]

end Highway.KernelCensus
