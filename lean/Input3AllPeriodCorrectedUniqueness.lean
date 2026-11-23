import Input3AllPeriodOriginalUniqueness
import Input3PeriodCarriers

open Set Filter KWTargetPerturbation KWMW268 KWFmu370
open MWLitLprimePhysicalLinearMap772
open Input3Period (X F Xchart Fchart)
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

theorem cartesian_congr {k : ℕ} {U V : Point → St} (h : EqOn U V (Q0box k)) :
    EqOn (lphysSlab U) (lphysSlab V) (Q0box k) := by
  intro p hp
  have ep := Filter.eventuallyEq_of_mem ((KWMW268Open286.Q0box_open k).mem_nhds hp) h
  rw [lphysSlab,lphysSlab,ep.fderiv_eq,h hp]

/-- Injectivity of the literal physical differential readout on the corrected
all-period domain, with canonical descended representatives and original chart. -/
theorem corrected_injective (k : ℕ) :
    Function.Injective (fun q : X k => fun p : Q0box k => lphysSlab (Xchart k q) p.val) := by
  intro q r h
  obtain ⟨U,hU,pU,eU,⟨B,_,bU,_⟩,tU⟩ := q.property
  obtain ⟨V,hV,pV,eV,⟨D,_,bV,_⟩,tV⟩ := r.property
  apply Subtype.ext
  apply original_classes_unique U V hU hV pU pV eU eV bU.1 bV.1 tU tV
  intro p hp
  exact (cartesian_congr eU hp).trans ((congrFun h ⟨p,hp⟩).trans (cartesian_congr eV hp).symm)

/-- Every prescribed member of the original corrected forcing carrier has at most
one solution on the corresponding original corrected state carrier. -/
theorem prescribed_source_unique (k : ℕ) (f : F k) :
    Set.Subsingleton {q : X k | EqOn (lphysSlab (Xchart k q)) (Fchart k f) (Q0box k)} := by
  intro q hq r hr
  apply corrected_injective k
  funext p
  exact (hq p.property).trans (hr p.property).symm

end Input3AllPeriodSeparation
