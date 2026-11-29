import ShortestHighway.KernelContactProofs.Result

namespace Highway.Census

/-- The kernel-checked excursion certificate covers every admissible history
at the thirteen-admission bound. -/
theorem coverage_unconditional : PrefixCoverage :=
  KernelMacro.Proofs.kernel_prefix_coverage

end Highway.Census
