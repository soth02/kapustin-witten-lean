import CartesianAlgebra218

set_option autoImplicit false
open scoped Matrix
namespace CPhysOriginalH2CartesianRows218


open KWStaticKWAlgebra KWA3StaticSlices KWCPhys363

theorem sourceValue_flat (v : SliceCorrection) (z : SpatialPoint) :
    sourceValue v z = flat (v.1 z) (v.2 z) := rfl

theorem derivative_flat (v : SliceCorrection) (z : SpatialPoint)
    (axis : Fin 3) (k : Fin 24) :
    spatialCoordDeriv (fun u => sourceValue v u k) z axis =
      flat (sliceJets v.1 z axis.succ) (sliceJets v.2 z axis.succ) k := by
  unfold sourceValue flat
  split_ifs <;> rfl

theorem jets_array (a : SliceField) (z : SpatialPoint) :
    sliceJets a z = ![0,sliceJets a z 1,sliceJets a z 2,sliceJets a z 3] := by
  funext axis
  fin_cases axis <;> rfl

theorem bg_connection_array (z : SpatialPoint) :
    KWEnergyStepC3H2Model315.bg2.1 z =
      ![0,KWEnergyStepC3H2Model315.bg2.1 z 1,
        KWEnergyStepC3H2Model315.bg2.1 z 2,0] := by
  funext i
  fin_cases i <;> rfl

theorem bg_higgs_array (z : SpatialPoint) :
    KWEnergyStepC3H2Model315.bg2.2 z =
      ![KWEnergyStepC3H2Model315.bg2.2 z 0,
        KWEnergyStepC3H2Model315.bg2.2 z 1,
        KWEnergyStepC3H2Model315.bg2.2 z 2,0] := by
  funext i
  fin_cases i <;> rfl

theorem original_h2_cartesian_rows
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (z : KWA3StaticSlices.SpatialPoint) (hz : 0 < z 2) :
    let w : KWCPhys363.R24 := KWCPhys363.sourceValue v z;
    let d : Fin 3 → KWCPhys363.R24 := fun axis k =>
      KWA3StaticSlices.spatialCoordDeriv
        (fun u => KWCPhys363.sourceValue v u k) z axis;
    let ac : Fin 4 → KWCPhys363.R24 := fun i k =>
      KWEnergyStepC3H2Model315.bg2.1 z i (KWCPhys363.fibre k);
    let ph : Fin 4 → KWCPhys363.R24 := fun i k =>
      KWEnergyStepC3H2Model315.bg2.2 z i (KWCPhys363.fibre k);
    (fun k : Fin 24 =>
      KWCPhys363.Jsign (KWCPhys363.slot k) *
        KWA3OutputL2.unpack (KWEnergyStepC3H2Model315.H2 v z)
          (KWCPhys363.Jrow (KWCPhys363.slot k)) (KWCPhys363.fibre k)) =
      d 2 +
        KWCPhys363.mvReal KWCPhys363.X
          (d 0 + KWCPhys363.mvReal
            (KWCPhys363.kr (1 : KWCPhys363.Mat8)
              (KWCPhys363.ad (ac 1))) w) +
        KWCPhys363.mvReal KWCPhys363.Y
          (d 1 + KWCPhys363.mvReal
            (KWCPhys363.kr (1 : KWCPhys363.Mat8)
              (KWCPhys363.ad (ac 2))) w) +
        KWCPhys363.mvReal
          (KWCPhys363.kr KWCPhys363.Kmat0 (KWCPhys363.ad (ph 1)) +
            KWCPhys363.kr KWCPhys363.Kmat1 (KWCPhys363.ad (ph 2)) +
            KWCPhys363.kr KWCPhys363.Kmat2 (KWCPhys363.ad (ph 0))) w := by
  dsimp only
  have h := finite_rows
    (KWEnergyStepC3H2Model315.bg2.1 z 1)
    (KWEnergyStepC3H2Model315.bg2.1 z 2)
    (KWEnergyStepC3H2Model315.bg2.2 z 0)
    (KWEnergyStepC3H2Model315.bg2.2 z 1)
    (KWEnergyStepC3H2Model315.bg2.2 z 2)
    (v.1 z) (v.2 z)
    (fun axis => sliceJets v.1 z axis.succ)
    (fun axis => sliceJets v.2 z axis.succ)
  change (fun k => Jsign (slot k) *
    KWA3StaticTimeSplit.normalize
      (KWPrincipalSymbol.orderedRows
        (KWEnergyStepC3H2Model315.bg2.1 z)
        (KWEnergyStepC3H2Model315.bg2.2 z)
        (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z))
      (Jrow (slot k)) (fibre k)) = _
  simp only [derivative_flat]
  rw [sourceValue_flat]
  rw [bg_connection_array z, bg_higgs_array z, jets_array v.1 z, jets_array v.2 z]
  exact h


end CPhysOriginalH2CartesianRows218
