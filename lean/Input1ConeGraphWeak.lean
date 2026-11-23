import Input1ConeWeakLimit
import Input1ConeHRegIBP
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Filter Set MeasureTheory Input1ConeHReg
open scoped Topology ContDiff
namespace Input1ConeWeakLift

/-- Every original angular eigenpair yields the original real first-order equation
in the whole positive half-space for its inverse-frame homogeneous lift. -/
theorem local_weak (lambda : ℝ) (z : SourceHS735)
    (he : sourceOmega735 z = lambda • sourceInclusion735 z) (f : Sphere → V)
    (hm : Measurable f) (hf : MemLp f 2 area) (hc : hf.toLp f = sourceInclusion735 z) :
    NativeLocal (lift lambda f) ∧ NativeWeak (lift lambda f) := by
  have hloc : NativeLocal (lift lambda f) := Input1LocalLiftMass.local_memLp lambda f hm hf
  obtain ⟨u,hu⟩ := Input1CartesianGraphLimit.approximation lambda z he f hm hf hc
  have hsm (n : ℕ) (x : Space) (hx : x ∈ nativeOpen) : ContDiffAt ℝ ∞ (coreLift lambda (u n)) x := by
    apply coreLift_smoothAt
    rintro rfl
    simp [nativeOpen] at hx
  exact ⟨hloc,weak_limit _ (fun n => coreLift lambda (u n)) hloc hsm hu
    (fun φ hφ hcomp hsup n => compact_residual φ hφ hcomp hsup _ (fun x hx => hsm n x (hsup hx)))⟩

/-- Any L² representative of the completed eigenfield determines an a.e.-equal
Borel representative whose literal Cartesian homogeneous lift satisfies the equation. -/
theorem local_weak_repr (lambda : ℝ) (z : SourceHS735)
    (he : sourceOmega735 z = lambda • sourceInclusion735 z) (f₀ : Sphere → V)
    (hf₀ : MemLp f₀ 2 area) (hc : hf₀.toLp f₀ = sourceInclusion735 z) :
    ∃ f : Sphere → V, Measurable f ∧ f₀ =ᵐ[area] f ∧
      NativeLocal (lift lambda f) ∧ NativeWeak (lift lambda f) := by
  let f := hf₀.1.mk f₀
  have ha : f₀ =ᵐ[area] f := hf₀.1.ae_eq_mk
  have hf : MemLp f 2 area := (memLp_congr_ae ha).mp hf₀
  have hclass : hf.toLp f = sourceInclusion735 z :=
    (Lp.ext ((hf.coeFn_toLp.trans ha.symm).trans hf₀.coeFn_toLp.symm)).trans hc
  exact ⟨f,hf₀.1.stronglyMeasurable_mk.measurable,ha,local_weak lambda z he f
    hf₀.1.stronglyMeasurable_mk.measurable hf hclass⟩

end Input1ConeWeakLift
#print axioms Input1ConeWeakLift.local_weak
#print axioms Input1ConeWeakLift.local_weak_repr
