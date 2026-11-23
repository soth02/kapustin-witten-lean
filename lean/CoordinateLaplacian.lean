import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Complex.Exponential
import LocalMaximumSecond

/-! Coordinate Laplacian on real three-space, with explicit local slice regularity.
No abstract elliptic maximum principle is assumed. -/
noncomputable section
namespace KWCoordinateLaplacian
open scoped Topology

abbrev Point := ℝ × ℝ × ℝ

def xSlice (f : Point → ℝ) (p : Point) (t : ℝ) : ℝ := f (t,p.2.1,p.2.2)
def wSlice (f : Point → ℝ) (p : Point) (t : ℝ) : ℝ := f (p.1,t,p.2.2)
def ySlice (f : Point → ℝ) (p : Point) (t : ℝ) : ℝ := f (p.1,p.2.1,t)

/-- First differentiability holds in a neighborhood, and the actual derivative
is differentiable at the point. No joint C2 assertion is encoded by this name. -/
def SliceRegular1 (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t) ∧ DifferentiableAt ℝ (deriv f) a

def SliceRegular (f : Point → ℝ) (p : Point) : Prop :=
  SliceRegular1 (xSlice f p) p.1 ∧ SliceRegular1 (wSlice f p) p.2.1 ∧
    SliceRegular1 (ySlice f p) p.2.2

def laplacian (f : Point → ℝ) (p : Point) : ℝ :=
  deriv (deriv (xSlice f p)) p.1 + deriv (deriv (wSlice f p)) p.2.1 +
    deriv (deriv (ySlice f p)) p.2.2

def scalarResidual (Q f : Point → ℝ) (p : Point) : ℝ :=
  laplacian f p + Q p * Real.exp (-2*f p)

theorem sliceRegular1_of_jets (f g : ℝ → ℝ) (a d : ℝ)
    (hlocal : ∀ᶠ t in 𝓝 a, HasDerivAt f (g t) t) (hg : HasDerivAt g d a) :
    SliceRegular1 f a := by
  have he : deriv f =ᶠ[𝓝 a] g := hlocal.mono (fun t ht => ht.deriv)
  exact ⟨hlocal.mono (fun t ht => ht.differentiableAt),
    (hg.congr_of_eventuallyEq he).differentiableAt⟩

theorem sliceRegular1_sub {f g : ℝ → ℝ} {a : ℝ}
    (hf : SliceRegular1 f a) (hg : SliceRegular1 g a) :
    SliceRegular1 (fun t => f t-g t) a := by
  have he : deriv (fun t => f t-g t) =ᶠ[𝓝 a] (fun t => deriv f t-deriv g t) := by
    filter_upwards [hf.1,hg.1] with t hft hgt
    exact deriv_sub hft hgt
  constructor
  · filter_upwards [hf.1,hg.1] with t hft hgt
    exact hft.sub hgt
  · exact ((hf.2.hasDerivAt.sub hg.2.hasDerivAt).congr_of_eventuallyEq he).differentiableAt

theorem second_sub {f g : ℝ → ℝ} {a : ℝ}
    (hf : SliceRegular1 f a) (hg : SliceRegular1 g a) :
    deriv (deriv (fun t => f t-g t)) a = deriv (deriv f) a-deriv (deriv g) a := by
  have he : deriv (fun t => f t-g t) =ᶠ[𝓝 a] (fun t => deriv f t-deriv g t) := by
    filter_upwards [hf.1,hg.1] with t hft hgt
    exact deriv_sub hft hgt
  exact ((hf.2.hasDerivAt.sub hg.2.hasDerivAt).congr_of_eventuallyEq he).deriv

theorem sliceRegular_sub {f g : Point → ℝ} {p : Point}
    (hf : SliceRegular f p) (hg : SliceRegular g p) :
    SliceRegular (fun q => f q-g q) p :=
  ⟨sliceRegular1_sub hf.1 hg.1, sliceRegular1_sub hf.2.1 hg.2.1,
    sliceRegular1_sub hf.2.2 hg.2.2⟩

theorem laplacian_sub {f g : Point → ℝ} {p : Point}
    (hf : SliceRegular f p) (hg : SliceRegular g p) :
    laplacian (fun q => f q-g q) p = laplacian f p-laplacian g p := by
  have hx := second_sub hf.1 hg.1
  have hw := second_sub hf.2.1 hg.2.1
  have hy := second_sub hf.2.2 hg.2.2
  change deriv (deriv (xSlice (fun q => f q-g q) p)) p.1 = _ at hx
  change deriv (deriv (wSlice (fun q => f q-g q) p)) p.2.1 = _ at hw
  change deriv (deriv (ySlice (fun q => f q-g q) p)) p.2.2 = _ at hy
  unfold laplacian
  rw [hx,hw,hy]
  ring

theorem sliceRegular1_add {f g : ℝ → ℝ} {a : ℝ}
    (hf : SliceRegular1 f a) (hg : SliceRegular1 g a) :
    SliceRegular1 (fun t => f t+g t) a := by
  have he : deriv (fun t => f t+g t) =ᶠ[𝓝 a] (fun t => deriv f t+deriv g t) := by
    filter_upwards [hf.1,hg.1] with t hft hgt
    exact deriv_add hft hgt
  constructor
  · filter_upwards [hf.1,hg.1] with t hft hgt
    exact hft.add hgt
  · exact ((hf.2.hasDerivAt.add hg.2.hasDerivAt).congr_of_eventuallyEq he).differentiableAt

theorem second_add {f g : ℝ → ℝ} {a : ℝ}
    (hf : SliceRegular1 f a) (hg : SliceRegular1 g a) :
    deriv (deriv (fun t => f t+g t)) a = deriv (deriv f) a+deriv (deriv g) a := by
  have he : deriv (fun t => f t+g t) =ᶠ[𝓝 a] (fun t => deriv f t+deriv g t) := by
    filter_upwards [hf.1,hg.1] with t hft hgt
    exact deriv_add hft hgt
  exact ((hf.2.hasDerivAt.add hg.2.hasDerivAt).congr_of_eventuallyEq he).deriv

theorem sliceRegular_add {f g : Point → ℝ} {p : Point}
    (hf : SliceRegular f p) (hg : SliceRegular g p) :
    SliceRegular (fun q => f q+g q) p :=
  ⟨sliceRegular1_add hf.1 hg.1, sliceRegular1_add hf.2.1 hg.2.1,
    sliceRegular1_add hf.2.2 hg.2.2⟩

theorem laplacian_add {f g : Point → ℝ} {p : Point}
    (hf : SliceRegular f p) (hg : SliceRegular g p) :
    laplacian (fun q => f q+g q) p = laplacian f p+laplacian g p := by
  have hx := second_add hf.1 hg.1
  have hw := second_add hf.2.1 hg.2.1
  have hy := second_add hf.2.2 hg.2.2
  change deriv (deriv (xSlice (fun q => f q+g q) p)) p.1 = _ at hx
  change deriv (deriv (wSlice (fun q => f q+g q) p)) p.2.1 = _ at hw
  change deriv (deriv (ySlice (fun q => f q+g q) p)) p.2.2 = _ at hy
  unfold laplacian
  rw [hx,hw,hy]
  ring

theorem laplacian_nonpos (f : Point → ℝ) (p : Point)
    (hmax : IsLocalMax f p) (hreg : SliceRegular f p) : laplacian f p ≤ 0 := by
  have hx : IsLocalMax (xSlice f p) p.1 :=
    hmax.comp_continuous (continuous_id.prodMk continuous_const).continuousAt
  have hw : IsLocalMax (wSlice f p) p.2.1 :=
    hmax.comp_continuous (continuous_const.prodMk
      (continuous_id.prodMk continuous_const)).continuousAt
  have hy : IsLocalMax (ySlice f p) p.2.2 :=
    hmax.comp_continuous (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)).continuousAt
  exact add_nonpos (add_nonpos
    (KWLocalMaximumSecond.deriv_deriv_nonpositive _ _ hx hreg.1.1 hreg.1.2)
    (KWLocalMaximumSecond.deriv_deriv_nonpositive _ _ hw hreg.2.1.1 hreg.2.1.2))
    (KWLocalMaximumSecond.deriv_deriv_nonpositive _ _ hy hreg.2.2.1 hreg.2.2.2)

end KWCoordinateLaplacian
