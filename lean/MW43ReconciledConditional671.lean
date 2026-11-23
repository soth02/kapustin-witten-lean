import CPhysOriginalInputRepresentation143
import CPhysOriginalOutputRepresentation225Importer
import CPhysOriginalFourierDomain069
import CPhysZeroFourierRealLift052
import CPhysZeroFullPhysicalResidualPositivity273Consumer
import CPhysLow074PhysicalResidual238
import CPhysLow074ConditionalSigned237
import CPhysTail016PhysicalBase237
import CPhysTail016SignedBound235
import MW43Channels
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace MW43ReconciledConditional671
theorem original_fixed_h2_mw43_of_signed557
    (h557 : forall n : Int, Or (n = 1) (n = -1) ->
      KWMW43Channels.ChanBound1 KWCPhys363.c_phys (557 : Real) n) :
    Exists fun C2 : Real => KWEnergyStepC3H2Model315.MW43 C2 := by
  have hRep : KWMW43Channels.RepId KWCPhys363.c_phys := fun v hv hm2 =>
    And.intro (CPhysOriginalInputRepresentation143.original_input_representation v hv)
      (And.intro (CPhysOriginalOutputRepresentation225Importer.repId_output_clause v hv hm2)
        (And.intro
          (fun n t => CPhysOriginalFourierDomain069.original_fourier_profile_mem_Dn v hv n t)
          (CPhysZeroFourierRealLift052.zero_real_lift_consumer v
            (fun n t => CPhysOriginalFourierDomain069.original_fourier_profile_mem_Dn v hv n t))))
  have h74 : forall n : Int, Or (|n| = 2) (|n| = 3) ->
      KWMW43Channels.ChanBound1 KWCPhys363.c_phys (74 : Real) n :=
    CPhysLow074ConditionalSigned237.literal_low074_signed_of_residual
      CPhysLow074PhysicalResidual238.literal_low074_physical_residual_ge_one
  have h16 : forall n : Int, 4 <= |n| ->
      KWMW43Channels.ChanBound1 KWCPhys363.c_phys (16 : Real) n :=
    CPhysTail016SignedBound235.literal_signed_tail016_of_base_four
      CPhysTail016PhysicalBase237.literal_tail016_physical_base_four
  exact KWMW43Channels.hMW_of_channels KWCPhys363.c_phys (10 : Real) (by norm_num)
    hRep CPhysZeroFullPhysicalResidualPositivity273Consumer.zero_bound_ten
    h557 h74 h16
end MW43ReconciledConditional671
