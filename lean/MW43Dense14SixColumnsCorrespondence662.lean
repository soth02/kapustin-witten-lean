import Entry9662
import Entry16662
import Entry27662
import Entry37662
import Entry41662
import Entry42662
import Dense14BlockProducts658
import Dense14PhysicalRows657
set_option autoImplicit false
namespace MW43Dense14SixColumnsCorrespondence662
theorem row14_six_columns (z : Real) (j : Fin 48)
    (hj : j.val = 9 ∨ j.val = 16 ∨ j.val = 27 ∨ j.val = 37 ∨ j.val = 41 ∨ j.val = 42) :
    Dense14Structural657.Q z 14 j = Dense14Structural657.Pclear z 14 j := by
  rcases hj with h | h | h | h | h | h
  · have he : j = (9 : Fin 48) := Fin.ext h
    subst j
    exact entry9 z
  · have he : j = (16 : Fin 48) := Fin.ext h
    subst j
    exact entry16 z
  · have he : j = (27 : Fin 48) := Fin.ext h
    subst j
    exact entry27 z
  · have he : j = (37 : Fin 48) := Fin.ext h
    subst j
    exact entry37 z
  · have he : j = (41 : Fin 48) := Fin.ext h
    subst j
    exact entry41 z
  · have he : j = (42 : Fin 48) := Fin.ext h
    subst j
    exact entry42 z
end MW43Dense14SixColumnsCorrespondence662
