import CPhysOriginalH2CartesianRows218
import CPhysOriginalPrincipalSphericalChart220
import CPhysOriginalBackgroundSphericalCoefficients223
set_option autoImplicit false
open KWCPhys363
open scoped Matrix
namespace CPhysOriginalH2SphericalChart224
private theorem mvReal_eq (B : Mat24) (w : R24) : mvReal B w = B *ᵥ w := by
  ext i
  simp only [mvReal, Matrix.mulVec, dotProduct]

theorem original_h2_spherical_chart
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (t h φ : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let z : Cartesian := Real.exp t •
      (![s h * Real.cos φ, s h * Real.sin φ, h] : Cartesian);
    let f : R24 := sourceValue v z;
    let ft : R24 := fun k => deriv
      (fun u => sourceValue v (Real.exp u •
        (![s h * Real.cos φ, s h * Real.sin φ, h] : Cartesian)) k) t;
    let fh : R24 := fun k => deriv
      (fun u => sourceValue v (Real.exp t •
        (![s u * Real.cos φ, s u * Real.sin φ, u] : Cartesian)) k) h;
    let fa : R24 := fun k => deriv
      (fun u => sourceValue v (Real.exp t •
        (![s h * Real.cos u, s h * Real.sin u, h] : Cartesian)) k) φ;
    let Γr : Mat24 := h • (1 : Mat24) + s h •
      (Real.cos φ • X + Real.sin φ • Y);
    let Γh : Mat24 := p h • (1 : Mat24) - (h * s h) •
      (Real.cos φ • X + Real.sin φ • Y);
    let Γφ : Mat24 := (s h)⁻¹ • ((-Real.sin φ) • X + Real.cos φ • Y);
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
    let Ty : Mat24 := kr Kmat0 adYf - kr Kmat1 adXf;
    let Tt : Mat24 := kr Kmat2 adT;
    let Vφ : Mat24 := (p h / (h * q h)) •
      (Real.cos (2 * φ) • Tx + Real.sin (2 * φ) • Ty) +
      ((1 + 3 * h ^ 2) / (h * q h)) • Tt;
    Real.exp t • (fun k : Fin 24 =>
      Jsign (slot k) * KWA3OutputL2.unpack (KWEnergyStepC3H2Model315.H2 v z)
        (Jrow (slot k)) (fibre k)) =
      mvReal Γr ft + mvReal Γh fh +
        mvReal Γφ (fa + a h • mvReal L f) + mvReal Vφ f := by
  intro z f ft fh fa Γr Γh Γφ Tx Ty Tt Vφ
  let d : Fin 3 → R24 := fun axis k =>
    KWA3StaticSlices.spatialCoordDeriv (fun u => sourceValue v u k) z axis
  let ac : Fin 4 → R24 := fun i k =>
    KWEnergyStepC3H2Model315.bg2.1 z i (fibre k)
  let ph : Fin 4 → R24 := fun i k =>
    KWEnergyStepC3H2Model315.bg2.2 z i (fibre k)
  let A1 : Mat24 := kr (1 : Mat8) (ad (ac 1))
  let A2 : Mat24 := kr (1 : Mat8) (ad (ac 2))
  let H : Mat24 := kr Kmat0 (ad (ph 1)) + kr Kmat1 (ad (ph 2)) +
    kr Kmat2 (ad (ph 0))
  have hz : 0 < z 2 := by
    change 0 < (Real.exp t • (![s h * Real.cos φ, s h * Real.sin φ, h] : Cartesian)) 2
    simpa using mul_pos (Real.exp_pos t) hh0
  have hc : (fun k : Fin 24 => Jsign (slot k) *
      KWA3OutputL2.unpack (KWEnergyStepC3H2Model315.H2 v z)
        (Jrow (slot k)) (fibre k)) =
      d 2 + mvReal X (d 0 + mvReal A1 f) +
        mvReal Y (d 1 + mvReal A2 f) + mvReal H f :=
    CPhysOriginalH2CartesianRows218.original_h2_cartesian_rows v hv z hz
  have hp : Real.exp t • (d 2 + mvReal X (d 0) + mvReal Y (d 1)) =
      mvReal Γr ft + mvReal Γh fh + mvReal Γφ fa :=
    CPhysOriginalPrincipalSphericalChart220.original_principal_spherical_chart v hv t h φ hh0 hh1
  have hb : Real.exp t • (X * A1 + Y * A2) = a h • (Γφ * L) ∧
      Real.exp t • H = Vφ :=
    CPhysOriginalBackgroundSphericalCoefficients223.original_background_spherical_coefficients t h φ hh0 hh1
  have split : Real.exp t • (d 2 + mvReal X (d 0 + mvReal A1 f) +
      mvReal Y (d 1 + mvReal A2 f) + mvReal H f) =
      Real.exp t • (d 2 + mvReal X (d 0) + mvReal Y (d 1)) +
        mvReal (Real.exp t • (X * A1 + Y * A2)) f + mvReal (Real.exp t • H) f := by
    simp only [mvReal_eq, Matrix.mulVec_add, Matrix.add_mulVec,
      Matrix.smul_mulVec_assoc, Matrix.mulVec_mulVec, smul_add]
    abel
  rw [hc, split, hp, hb.1, hb.2]
  simp only [mvReal_eq, Matrix.mulVec_add, Matrix.smul_mulVec_assoc,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  abel

end CPhysOriginalH2SphericalChart224
