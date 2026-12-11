import Langton.SquareBoundary
import Langton.SquareSeam
import Langton.SquareCritical
import Langton.SquareDiagonal
import Langton.DiagonalBarrier
import Langton.FiveConstant
import Langton.SharpReverse
import Langton.SixRowObstruction
import Langton.SquareClockBarrier
import Langton.SquareTimeUpper

open Langton Langton.BoardUpper.Sharp

#check square_exit_critical_bigO
#check square_critical_upper
#check unrestricted_square_critical
#check square_best_bounds
#check Diagonal.Table.rate_barrier
#check square_upper_of_seams
#check square_cubic_iff_average
#check square_cubic_of_seams
#check square_heavy_seam
#check SquareSeam.Boundary.outer_seam
#check square_cubic_of_interior_seams
#check square_exit_delannoy
#check unrestricted_square_upper
#check ClockBarrier.range_squared
#check ClockBarrier.no_polynomial_range
#check fiveRows_seam
#check fiveRows_bounds
#check fiveRows_linear_remainder
#check fiveRows_leading_constant

#print axioms square_upper_of_seams
#print axioms square_cubic_iff_average
#print axioms square_cubic_of_seams
#print axioms square_heavy_seam
#print axioms SquareSeam.Boundary.outer_seam
#print axioms square_cubic_of_interior_seams
#print axioms Diagonal.letters_legal
#print axioms Diagonal.signTable_valid
#print axioms Diagonal.Table.rate_barrier
#print axioms Diagonal.Critical.criticalTable_valid
#print axioms Diagonal.Critical.advance
#print axioms square_critical_upper
#print axioms unrestricted_square_critical
#print axioms square_exit_critical_bigO
#print axioms square_best_bounds
#print axioms square_exit_bigO
#print axioms square_exit_delannoy
#print axioms square_exit_upper
#print axioms unrestricted_square_upper
#print axioms unrestricted_square_cubic
#print axioms ClockBarrier.range_lower
#print axioms ClockBarrier.range_squared
#print axioms ClockBarrier.no_polynomial_range
#print axioms SixRow.no_positive
#print axioms SixRow.no_positive_memory
#print axioms maxFiveExit_liminf
#print axioms Single_choice
#print axioms Feed.rev
#print axioms derive
#print axioms Checked.seam
#print axioms Checked.limit_half
#print axioms Kernel.sound
#print axioms maxFiveExit_limit_of_seam

#print axioms Kernel.scan_sound
#print axioms Kernel.rows_checked
#print axioms certified
#print axioms fiveRows_seam
#print axioms fiveRows_sharp_upper
#print axioms fiveRows_bounds
#print axioms fiveRows_linear_remainder
#print axioms fiveRows_leading_constant
