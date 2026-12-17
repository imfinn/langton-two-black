import Langton.B92Core

namespace Langton.F63.B92.Replay

/-- The signed motion letter consists of arrival direction and pre-read color. -/
noncomputable def signed (x : Film) (w : Word) : Dir × Bool := (hd x w,x (w,.black))

end Langton.F63.B92.Replay
