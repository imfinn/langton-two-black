import Langton.KernelLoad
import Langton.SharpInterface
namespace Langton.BoardUpper.Sharp.Kernel
set_option maxHeartbeats 0
noncomputable def d0 : Nat → Nat := packedRows "../sharp_certificate/data/dfa0.txt" 168 512
noncomputable def d1 : Nat → Nat := packedRows "../sharp_certificate/data/dfa1.txt" 168 512
noncomputable def p0 : Nat → Nat := packedRows "../sharp_certificate/data/product0.txt" 528 512
noncomputable def p1 : Nat → Nat := packedRows "../sharp_certificate/data/product1.txt" 816 512
noncomputable def entries (p : Bool) : Nat → Nat := bif p then d1 else d0
noncomputable def rows (p : Bool) : Nat → Nat := bif p then p1 else p0
def count (p : Bool) : Nat := bif p then 226872 else 234950
end Langton.BoardUpper.Sharp.Kernel
