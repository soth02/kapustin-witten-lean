import Domain612R277
set_option autoImplicit false
noncomputable section
namespace KWHx637
open KWHx608 KWHx612 KWSzaHtail258 KWSeamm280
open KWStaticKWDerivatives
open scoped ContDiff

theorem coord_eq_fderiv (f : Point → ℝ) (p : Point) (a : Fin 4)
    (hf : DifferentiableAt ℝ f p) :
    coordDeriv f p a = fderiv ℝ f p (Pi.single a 1) := by
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (p a) (hasDerivAt_update p a (p a)) (by simp)
  simpa only [Function.update_eq_self, coordDeriv, slice] using h.deriv

theorem coord_continuous (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) (a : Fin 4) :
    Continuous (fun p => coordDeriv f p a) := by
  have hd : ContDiff ℝ 0 (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hc : Continuous (fun p => fderiv ℝ f p (Pi.single a 1)) :=
    hd.continuous.clm_apply continuous_const
  convert hc using 1
  funext p
  exact coord_eq_fderiv f p a (hf.differentiable (by simp) p)

theorem liftReal_smooth (v : X3 → CValue) (hv : Test603 v) (b : Bool)
    (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ ∞ (fun p => (if b then (liftReal603 v).1 else (liftReal603 v).2) p i k) := by
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals
    dsimp [liftReal603]
    exact Complex.reCLM.contDiff.comp ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) _).contDiff.comp (hv.1.comp (contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ j.succ)))

theorem liftReal_jet_continuous (v : X3 → CValue) (hv : Test603 v)
    (a i : Fin 4) (k : Fin 3) :
    Continuous (fun p => coordDeriv (fun q => (liftReal603 v).1 q i k) p a) := by
  exact coord_continuous _ (liftReal_smooth v hv true i k) a

theorem first_test (v : X3 → CValue) (hv : Test603 v) (x : X3)
    (_hx : x ∈ tsupport v) (a i : Fin 4) (k : Fin 3) :
    ContinuousAt (fun p => coordDeriv (fun q => (liftReal603 v).1 q i k) p a)
      (eT.symm (0,x)) := (liftReal_jet_continuous v hv a i k).continuousAt
end KWHx637
