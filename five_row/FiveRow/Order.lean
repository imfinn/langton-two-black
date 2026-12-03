import FiveRow.LocalCore

namespace FiveRow

/-- Within a column, each re-entry is from its most recent departure side. -/
def Ordered : List Tx → Prop
  | [] | [_] => True
  | u :: v :: vs => (∃ e, u.output = some e ∧ (v.input < 5 ↔ 5 ≤ e)) ∧ Ordered (v::vs)

end FiveRow
