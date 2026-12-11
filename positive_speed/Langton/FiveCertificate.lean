import Langton.SharpSound
import Langton.KernelRows

/-! # The five-row certificate
The kernel checks both halves of this argument. The interval proofs
cover all product rows and the transfer theorem establishes the abstract
hypotheses about actual words for the resulting table.
-/

namespace Langton.BoardUpper.Sharp

theorem certified : Checked Kernel.machine Kernel.relation 4 2 0 450 :=
  Kernel.sound Kernel.rows_checked

end Langton.BoardUpper.Sharp
