import CPhysDomainAngularPoleBound123
import CPhysChecks

set_option autoImplicit false
namespace CPhysDomainAngularPoleBound123Application

/-- Full-telescope corollary of the export at the pole `h = 1`, where `p 1 = 0`:
the axis eigen-condition `angular n g 1 = 0`. -/
theorem pole_angular_zero_of_bound
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    KWCPhys363.angular n g 1 = 0 := by
  obtain ⟨C, _hC, hbd⟩ :=
    CPhysDomainAngularPoleBound123.domain_angular_pole_bound n g hg
  have h1 := hbd 1 KWCPhys363.endpoint_in_height
  have hp : KWCPhys363.p 1 = 0 := by norm_num [KWCPhys363.p]
  rw [hp, mul_zero] at h1
  have hsum : ∑ k : Fin 24, ‖KWCPhys363.angular n g 1 k‖ ^ 2 = 0 :=
    le_antisymm h1 (Finset.sum_nonneg fun k _ => by positivity)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)] at hsum
  funext k
  have := hsum k (Finset.mem_univ k)
  simpa using this

/-- The export applied at the literal types to the accepted zero fixture.
Non-discriminating (the zero profile satisfies the bound with any `C`). -/
theorem zero_profile_application (n : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, h ∈ Set.Ioc (0 : ℝ) 1 →
      KWCPhys363.square (KWCPhys363.angular n (0 : KWCPhys363.P) h) ≤
        C * KWCPhys363.p h :=
  CPhysDomainAngularPoleBound123.domain_angular_pole_bound n 0 (KWCPhys363.Dn_zero n)

end CPhysDomainAngularPoleBound123Application
