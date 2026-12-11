import Langton.FiveKernel.Shard0
import Langton.FiveKernel.Shard1
import Langton.FiveKernel.Shard2
import Langton.FiveKernel.Shard3
import Langton.FiveKernel.Shard4
import Langton.FiveKernel.Shard5
import Langton.FiveKernel.Shard6
import Langton.FiveKernel.Shard7

namespace Langton.BoardUpper.Sharp.Kernel

theorem rows_checked (p : Bool) (i : ℕ) (hi : i < count p) : checkRow p i = true := by
  cases p
  · exact join (join shard0 shard1) (join shard2 shard3) i (Nat.zero_le _) hi
  · exact join (join shard4 shard5) (join shard6 shard7) i (Nat.zero_le _) hi

end Langton.BoardUpper.Sharp.Kernel
