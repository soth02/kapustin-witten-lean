import CPhysOriginalH2FourierCoefficient224
import CPhysOriginalH2SphericalChart224
import CPhysPeriodicFrameParseval135
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix ContDiff
namespace CPhysOriginalOutputAngularParseval225
open CPhysOriginalH2FourierCoefficient224

theorem spatialPoint_periodic (r : ℝ) (h : Height) :
    Function.Periodic (spatialPoint r h) (2 * Real.pi) := by
  intro phi
  simp [spatialPoint, spherePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem continuous_variable_mv (B : ℝ → Mat24) (f : ℝ → C24)
    (hB : ∀ i j, Continuous (fun phi => B phi i j))
    (hf : ∀ i, Continuous (fun phi => f phi i)) :
    ∀ i, Continuous (fun phi => mv (B phi) (f phi) i) := by
  intro i
  exact continuous_finset_sum _ (fun j _ =>
    (Complex.continuous_ofReal.comp (hB i j)).mul (hf j))

theorem signed_H_continuous
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : Height) (hh : (h : ℝ) < 1) :
    Continuous (fun phi : ℝ => fun k : Fin 24 =>
      ((Jsign (slot k) * KWA3OutputL2.unpack
        (KWEnergyStepC3H2Model315.H2 v (spatialPoint (Real.exp t) h phi))
        (Jrow (slot k)) (fibre k) : ℝ) : ℂ)) := by
  let z : ℝ → Cartesian := spatialPoint (Real.exp t) h
  let f : ℝ → R24 := fun phi => sourceValue v (z phi)
  let ft : ℝ → R24 := fun phi k => deriv
    (fun u => sourceValue v (spatialPoint (Real.exp u) h phi) k) t
  let fh : ℝ → R24 := fun phi k => deriv
    (fun u => sourceValue v (Real.exp t •
      (![s u * Real.cos phi, s u * Real.sin phi, u] : Cartesian)) k) (h : ℝ)
  let fa : ℝ → R24 := fun phi k => deriv
    (fun u => sourceValue v (spatialPoint (Real.exp t) h u) k) phi
  have hz : Continuous z := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [z, spatialPoint, spherePoint] <;> fun_prop
  have hf : ∀ k, Continuous (fun phi => f phi k) :=
    fun k => (source_contDiff v hv k).continuous.comp hz
  have ht : ∀ k, Continuous (fun phi => ft phi k) := by
    intro k
    simp only [ft, radial_source_deriv v hv t h]
    exact source_direction_continuous v hv z z hz hz k
  have hhf : ∀ k, Continuous (fun phi => fh phi k) := by
    intro k
    simp only [fh, height_source_deriv v hv t h hh]
    apply source_direction_continuous v hv z _ hz _ k
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have ha : ∀ k, Continuous (fun phi => fa phi k) := by
    intro k
    simp only [fa, azimuth_source_deriv v hv t h]
    apply source_direction_continuous v hv z _ hz _ k
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  let Gr : ℝ → Mat24 := fun phi => (h : ℝ) • (1 : Mat24) + s (h : ℝ) •
    (Real.cos phi • X + Real.sin phi • Y)
  let Gh : ℝ → Mat24 := fun phi => p (h : ℝ) • (1 : Mat24) - ((h : ℝ) * s (h : ℝ)) •
    (Real.cos phi • X + Real.sin phi • Y)
  let Ga : ℝ → Mat24 := fun phi => (s (h : ℝ))⁻¹ •
    ((-Real.sin phi) • X + Real.cos phi • Y)
  let V : ℝ → Mat24 := fun phi => (p (h : ℝ) / ((h : ℝ) * q (h : ℝ))) •
    (Real.cos (2 * phi) • (kr Kmat0 adXf + kr Kmat1 adYf) +
      Real.sin (2 * phi) • (kr Kmat0 adYf - kr Kmat1 adXf)) +
    ((1 + 3 * (h : ℝ) ^ 2) / ((h : ℝ) * q (h : ℝ))) • kr Kmat2 adT
  have hGr : ∀ i j, Continuous (fun phi => Gr phi i j) := by
    intro i j
    simp only [Gr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hGh : ∀ i j, Continuous (fun phi => Gh phi i j) := by
    intro i j
    simp only [Gh, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hGa : ∀ i j, Continuous (fun phi => Ga phi i j) := by
    intro i j
    simp only [Ga, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hV : ∀ i j, Continuous (fun phi => V phi i j) := by
    intro i j
    simp only [V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have cmv (B : ℝ → Mat24) (w : ℝ → R24)
      (hB : ∀ i j, Continuous (fun phi => B phi i j))
      (hw : ∀ i, Continuous (fun phi => w phi i)) :
      ∀ i, Continuous (fun phi => mvReal (B phi) (w phi) i) := by
    intro i
    exact continuous_finset_sum _ (fun j _ => (hB i j).mul (hw j))
  have hL : ∀ i, Continuous (fun phi => fa phi i +
      (a (h : ℝ) • mvReal L (f phi)) i) := by
    intro i
    exact (ha i).add (continuous_const.mul
      (cmv (fun _ => L) f (fun _ _ => continuous_const) hf i))
  apply continuous_pi
  intro k
  have he : (fun phi : ℝ => Jsign (slot k) * KWA3OutputL2.unpack
      (KWEnergyStepC3H2Model315.H2 v (spatialPoint (Real.exp t) h phi))
      (Jrow (slot k)) (fibre k)) =
      (fun phi => (Real.exp t)⁻¹ * (mvReal (Gr phi) (ft phi) k +
        mvReal (Gh phi) (fh phi) k +
        mvReal (Ga phi) (fa phi + a (h : ℝ) • mvReal L (f phi)) k +
        mvReal (V phi) (f phi) k)) := by
    funext phi
    have hc := congrFun (CPhysOriginalH2SphericalChart224.original_h2_spherical_chart
      v hv t (h : ℝ) phi h.property.1 hh) k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hc
    change Real.exp t * _ = mvReal (Gr phi) (ft phi) k +
      mvReal (Gh phi) (fh phi) k +
      mvReal (Ga phi) (fa phi + a (h : ℝ) • mvReal L (f phi)) k +
      mvReal (V phi) (f phi) k at hc
    rw [← hc, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos t).ne', one_mul]
    rfl
  have hc : Continuous (fun phi : ℝ => Jsign (slot k) * KWA3OutputL2.unpack
      (KWEnergyStepC3H2Model315.H2 v (spatialPoint (Real.exp t) h phi))
      (Jrow (slot k)) (fibre k)) := by
    rw [he]
    exact continuous_const.mul ((((cmv Gr ft hGr ht k).add
      (cmv Gh fh hGh hhf k)).add (cmv Ga _ hGa hL k)).add (cmv V f hV hf k))
  exact Complex.continuous_ofReal.comp hc

end CPhysOriginalOutputAngularParseval225
