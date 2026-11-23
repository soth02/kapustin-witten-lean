import DL666
import Final652
import NewtonSize617

set_option autoImplicit false

namespace KWHN678

open KWP7Ball459

/-- The accepted Newton clauses assembled at their literal unit-ball types. -/
theorem newtonPotentialProp : KWP7Ball459.NewtonPotentialProp := by
  intro f M0 M2 hd
  obtain ⟨ha, hb, hdd⟩ := KWNewtonCutoff652.owned_clauses f M0 M2 hd
  obtain ⟨U, hU, hBU, hf, _⟩ := hd
  have hi := Harm666.harmInterior663 f U hU hBU hf
  exact ⟨ha, ⟨hb, hi.1, hi.2⟩, KWNewtonSize122.newton_size f M0 M2
    ⟨U, hU, hBU, hf, ‹_›⟩, hdd⟩

end KWHN678
