import Langton.K4Dates

/-! # Site, color and heading on the chronological half-plane list -/
namespace Langton.F63.B92.Replay.Dates

variable {x : Film} {w : Word} {b : Bool} {c : ℤ} (a : Dates x w b c)

noncomputable def site (n : ℕ) : Point := pos x (w*tick^(a.time n))
def ink (n : ℕ) : Bool := x (w*tick^(a.time n),.black)
noncomputable def dir (n : ℕ) : Dir := hd x (w*tick^(a.time n))

end Langton.F63.B92.Replay.Dates
