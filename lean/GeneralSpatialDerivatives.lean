import PhysicalTwoRoot
import PhysicalPairCoefficient

/-! Actual derivatives of arbitrary finite physical root-list amplitudes.
Integral moments are differentiated through an exact finite-list recurrence. -/
noncomputable section
open MeasureTheory
open scoped Topology
namespace KWGeneralSpatialDerivatives
open KWGeometryBounds KWIntervalVariance

variable {ι : Type*}

def moment (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∫ t, t^k * (indices.map (fun i => f i s + t*h s)).prod ∂intervalMeasure

def firstMoment (indices : List ι) (f g : ι → ℝ → ℝ) (h j : ℝ → ℝ)
    (k : ℕ) (s : ℝ) : ℝ :=
  match indices with
  | [] => 0
  | i::rest => g i s * moment rest f h k s + f i s * firstMoment rest f g h j k s +
    j s * moment rest f h (k+1) s + h s * firstMoment rest f g h j (k+1) s

def secondMoment (indices : List ι) (f g l : ι → ℝ → ℝ) (h j n : ℝ → ℝ)
    (k : ℕ) (s : ℝ) : ℝ :=
  match indices with
  | [] => 0
  | i::rest => l i s * moment rest f h k s + 2*g i s * firstMoment rest f g h j k s +
    f i s * secondMoment rest f g l h j n k s +
    n s * moment rest f h (k+1) s + 2*j s * firstMoment rest f g h j (k+1) s +
    h s * secondMoment rest f g l h j n (k+1) s

theorem moment_integrable (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ)
    (k : ℕ) (s : ℝ) :
    Integrable (fun t => t^k * (indices.map (fun i => f i s + t*h s)).prod) intervalMeasure := by
  have hc : Continuous (fun t => (indices.map (fun i => f i s + t*h s)).prod) := by
    induction indices with
    | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
    | cons i rest ih =>
      simpa only [List.map_cons, List.prod_cons] using
        (continuous_const.add (continuous_id.mul continuous_const)).mul ih
  exact (((continuous_id.pow k).mul hc).continuousOn).integrableOn_Icc

theorem moment_cons (i : ι) (rest : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ)
    (k : ℕ) (s : ℝ) :
    moment (i::rest) f h k s = f i s * moment rest f h k s +
      h s * moment rest f h (k+1) s := by
  have heq : (fun t => t^k * ((i::rest).map (fun a => f a s+t*h s)).prod) =
      (fun t => f i s * (t^k * (rest.map (fun a => f a s+t*h s)).prod) +
        h s * (t^(k+1) * (rest.map (fun a => f a s+t*h s)).prod)) := by
    funext t
    simp only [List.map_cons, List.prod_cons, pow_succ]
    ring
  unfold moment
  rw [heq, integral_add ((moment_integrable rest f h k s).const_mul (f i s))
    ((moment_integrable rest f h (k+1) s).const_mul (h s)), integral_const_mul, integral_const_mul]

theorem hasDerivAt_moment (indices : List ι) (f g : ι → ℝ → ℝ) (h j : ℝ → ℝ)
    (s : ℝ) (hf : ∀ i ∈ indices, HasDerivAt (f i) (g i s) s)
    (hh : HasDerivAt h (j s) s) (k : ℕ) :
    HasDerivAt (moment indices f h k) (firstMoment indices f g h j k s) s := by
  induction indices generalizing k with
  | nil =>
    change HasDerivAt (fun _ => ∫ t, t^k * 1 ∂intervalMeasure) 0 s
    exact hasDerivAt_const s _
  | cons i rest ih =>
    have htail : ∀ a ∈ rest, HasDerivAt (f a) (g a s) s :=
      fun a ha => hf a (List.mem_cons_of_mem i ha)
    have hi := hf i (List.mem_cons_self)
    have hd := (hi.mul (ih htail k)).add (hh.mul (ih htail (k+1)))
    have heq : moment (i::rest) f h k =
        (fun z => f i z * moment rest f h k z + h z * moment rest f h (k+1) z) := by
      funext z
      exact moment_cons i rest f h k z
    rw [heq]
    convert hd using 1
    dsimp only [firstMoment]
    ring

theorem hasDerivAt_firstMoment (indices : List ι) (f g l : ι → ℝ → ℝ)
    (h j n : ℝ → ℝ) (s : ℝ)
    (hf : ∀ i ∈ indices, HasDerivAt (f i) (g i s) s)
    (hg : ∀ i ∈ indices, HasDerivAt (g i) (l i s) s)
    (hh : HasDerivAt h (j s) s) (hj : HasDerivAt j (n s) s) (k : ℕ) :
    HasDerivAt (firstMoment indices f g h j k)
      (secondMoment indices f g l h j n k s) s := by
  induction indices generalizing k with
  | nil => exact hasDerivAt_const s 0
  | cons i rest ih =>
    have hft : ∀ a ∈ rest, HasDerivAt (f a) (g a s) s :=
      fun a ha => hf a (List.mem_cons_of_mem i ha)
    have hgt : ∀ a ∈ rest, HasDerivAt (g a) (l a s) s :=
      fun a ha => hg a (List.mem_cons_of_mem i ha)
    have hd0 := hasDerivAt_moment rest f g h j s hft hh k
    have hd1 := hasDerivAt_moment rest f g h j s hft hh (k+1)
    have hd := ((((hg i List.mem_cons_self).mul hd0).add
      ((hf i List.mem_cons_self).mul (ih hft hgt k))).add (hj.mul hd1)).add
        (hh.mul (ih hft hgt (k+1)))
    convert hd using 1
    dsimp only [secondMoment]
    ring

def amplitude (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (h s / 2) * moment indices f h 0 s

def amplitudeFirst (indices : List ι) (f g : ι → ℝ → ℝ) (h j : ℝ → ℝ) (s : ℝ) : ℝ :=
  (j s / 2) * moment indices f h 0 s + (h s / 2) * firstMoment indices f g h j 0 s

def amplitudeSecond (indices : List ι) (f g l : ι → ℝ → ℝ)
    (h j n : ℝ → ℝ) (s : ℝ) : ℝ :=
  (n s / 2) * moment indices f h 0 s + j s * firstMoment indices f g h j 0 s +
    (h s / 2) * secondMoment indices f g l h j n 0 s

theorem hasDerivAt_amplitude (indices : List ι) (f g : ι → ℝ → ℝ) (h j : ℝ → ℝ)
    (s : ℝ) (hf : ∀ i ∈ indices, HasDerivAt (f i) (g i s) s)
    (hh : HasDerivAt h (j s) s) :
    HasDerivAt (amplitude indices f h) (amplitudeFirst indices f g h j s) s := by
  exact (hh.div_const 2).mul (hasDerivAt_moment indices f g h j s hf hh 0)

theorem hasDerivAt_amplitudeFirst (indices : List ι) (f g l : ι → ℝ → ℝ)
    (h j n : ℝ → ℝ) (s : ℝ)
    (hf : ∀ i ∈ indices, HasDerivAt (f i) (g i s) s)
    (hg : ∀ i ∈ indices, HasDerivAt (g i) (l i s) s)
    (hh : HasDerivAt h (j s) s) (hj : HasDerivAt j (n s) s) :
    HasDerivAt (amplitudeFirst indices f g h j)
      (amplitudeSecond indices f g l h j n s) s := by
  have hd := ((hj.div_const 2).mul (hasDerivAt_moment indices f g h j s hf hh 0)).add
    ((hh.div_const 2).mul (hasDerivAt_firstMoment indices f g l h j n s hf hg hh hj 0))
  convert hd using 1
  dsimp only [amplitudeSecond]
  ring

def factorX (w y : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ := radius z w y p.1 p.2

def factorXFirst (w y : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  (z-p.1) / radius z w y p.1 p.2

def factorXSecond (w y : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  KWPhysicalTwoRoot.radiusXX z w y p.1 p.2

def firstX (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  amplitudeFirst centers (factorX w y) (factorXFirst w y) (fun _ => y) (fun _ => 0) x

def secondX (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  amplitudeSecond centers (factorX w y) (factorXFirst w y)
    (factorXSecond w y) (fun _ => y) (fun _ => 0) (fun _ => 0) x

theorem amplitude_eq_fullX (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    amplitude centers (factorX w y) (fun _ => y) x =
      KWPhysicalPairCoefficient.fullAmplitude centers x w y := by
  simp only [amplitude, moment, factorX, KWPhysicalPairCoefficient.fullAmplitude,
    KWPolarizedWeight.physicalWeight, KWPolarizedWeight.productWeight,
    List.map_map, Function.comp_def, pow_zero, one_mul, id_eq]

theorem hasDerivAt_fullX (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => KWPhysicalPairCoefficient.fullAmplitude centers z w y)
      (firstX centers x w y) x := by
  have hf : ∀ p ∈ centers, HasDerivAt (factorX w y p)
      (factorXFirst w y p x) x :=
    fun p _ => KWRadiusDerivatives.hasDerivAt_x x w y p.1 p.2 hy
  have hd := hasDerivAt_amplitude centers (factorX w y) (factorXFirst w y)
    (fun _ => y) (fun _ => 0) x hf (hasDerivAt_const x y)
  have heq : amplitude centers (factorX w y) (fun _ => y) =
      (fun z => KWPhysicalPairCoefficient.fullAmplitude centers z w y) := by
    funext z
    exact amplitude_eq_fullX centers z w y
  rw [heq] at hd
  exact hd

theorem hasDerivAt_firstX (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => firstX centers z w y) (secondX centers x w y) x := by
  exact hasDerivAt_amplitudeFirst centers (factorX w y) (factorXFirst w y)
    (factorXSecond w y) (fun _ => y) (fun _ => 0) (fun _ => 0) x
    (fun p _ => KWRadiusDerivatives.hasDerivAt_x x w y p.1 p.2 hy)
    (fun p _ => KWPhysicalTwoRoot.hasDerivAt_ratioX x w y p.1 p.2 hy)
    (hasDerivAt_const x y) (hasDerivAt_const x 0)

theorem deriv_fullX (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers z w y) x =
      firstX centers x w y := (hasDerivAt_fullX centers x w y hy).deriv

theorem deriv_fullXX (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers z w y)) x =
      secondX centers x w y := by
  have heq : deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers z w y) =ᶠ[𝓝 x]
      (fun z => firstX centers z w y) :=
    Filter.Eventually.of_forall (fun z => deriv_fullX centers z w y hy)
  exact ((hasDerivAt_firstX centers x w y hy).congr_of_eventuallyEq heq).deriv

def factorW (x y : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ := radius x z y p.1 p.2

def factorWFirst (x y : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  (z-p.2) / radius x z y p.1 p.2

def factorWSecond (x y : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  KWPhysicalTwoRoot.radiusWW x z y p.1 p.2

def firstW (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  amplitudeFirst centers (factorW x y) (factorWFirst x y) (fun _ => y) (fun _ => 0) w

def secondW (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  amplitudeSecond centers (factorW x y) (factorWFirst x y)
    (factorWSecond x y) (fun _ => y) (fun _ => 0) (fun _ => 0) w

theorem amplitude_eq_fullW (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    amplitude centers (factorW x y) (fun _ => y) w =
      KWPhysicalPairCoefficient.fullAmplitude centers x w y := by
  simp only [amplitude, moment, factorW, KWPhysicalPairCoefficient.fullAmplitude,
    KWPolarizedWeight.physicalWeight, KWPolarizedWeight.productWeight,
    List.map_map, Function.comp_def, pow_zero, one_mul, id_eq]

theorem hasDerivAt_fullW (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x z y)
      (firstW centers x w y) w := by
  have hf : ∀ p ∈ centers, HasDerivAt (factorW x y p)
      (factorWFirst x y p w) w :=
    fun p _ => KWRadiusDerivatives.hasDerivAt_w x w y p.1 p.2 hy
  have hd := hasDerivAt_amplitude centers (factorW x y) (factorWFirst x y)
    (fun _ => y) (fun _ => 0) w hf (hasDerivAt_const w y)
  have heq : amplitude centers (factorW x y) (fun _ => y) =
      (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x z y) := by
    funext z
    exact amplitude_eq_fullW centers x z y
  rw [heq] at hd
  exact hd

theorem hasDerivAt_firstW (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => firstW centers x z y) (secondW centers x w y) w := by
  exact hasDerivAt_amplitudeFirst centers (factorW x y) (factorWFirst x y)
    (factorWSecond x y) (fun _ => y) (fun _ => 0) (fun _ => 0) w
    (fun p _ => KWRadiusDerivatives.hasDerivAt_w x w y p.1 p.2 hy)
    (fun p _ => KWPhysicalTwoRoot.hasDerivAt_ratioW x w y p.1 p.2 hy)
    (hasDerivAt_const w y) (hasDerivAt_const w 0)

theorem deriv_fullW (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x z y) w =
      firstW centers x w y := (hasDerivAt_fullW centers x w y hy).deriv

theorem deriv_fullWW (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x z y)) w =
      secondW centers x w y := by
  have heq : deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x z y) =ᶠ[𝓝 w]
      (fun z => firstW centers x z y) :=
    Filter.Eventually.of_forall (fun z => deriv_fullW centers x z y hy)
  exact ((hasDerivAt_firstW centers x w y hy).congr_of_eventuallyEq heq).deriv

def factorY (x w : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ := radius x w z p.1 p.2

def factorYFirst (x w : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  (z) / radius x w z p.1 p.2

def factorYSecond (x w : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  KWPhysicalTwoRoot.radiusYY x w z p.1 p.2

def firstY (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  amplitudeFirst centers (factorY x w) (factorYFirst x w) (id) (fun _ => 1) y

def secondY (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  amplitudeSecond centers (factorY x w) (factorYFirst x w)
    (factorYSecond x w) (id) (fun _ => 1) (fun _ => 0) y

theorem amplitude_eq_fullY (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    amplitude centers (factorY x w) (id) y =
      KWPhysicalPairCoefficient.fullAmplitude centers x w y := by
  simp only [amplitude, moment, factorY, KWPhysicalPairCoefficient.fullAmplitude,
    KWPolarizedWeight.physicalWeight, KWPolarizedWeight.productWeight,
    List.map_map, Function.comp_def, pow_zero, one_mul, id_eq]

theorem hasDerivAt_fullY (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x w z)
      (firstY centers x w y) y := by
  have hf : ∀ p ∈ centers, HasDerivAt (factorY x w p)
      (factorYFirst x w p y) y :=
    fun p _ => KWRadiusDerivatives.hasDerivAt_y x w y p.1 p.2 hy
  have hd := hasDerivAt_amplitude centers (factorY x w) (factorYFirst x w)
    (id) (fun _ => 1) y hf (hasDerivAt_id y)
  have heq : amplitude centers (factorY x w) (id) =
      (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x w z) := by
    funext z
    exact amplitude_eq_fullY centers x w z
  rw [heq] at hd
  exact hd

theorem hasDerivAt_firstY (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => firstY centers x w z) (secondY centers x w y) y := by
  exact hasDerivAt_amplitudeFirst centers (factorY x w) (factorYFirst x w)
    (factorYSecond x w) (id) (fun _ => 1) (fun _ => 0) y
    (fun p _ => KWRadiusDerivatives.hasDerivAt_y x w y p.1 p.2 hy)
    (fun p _ => KWPhysicalTwoRoot.hasDerivAt_ratioY x w y p.1 p.2 hy)
    (hasDerivAt_id y) (hasDerivAt_const y 1)

theorem deriv_fullY (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x w z) y =
      firstY centers x w y := (hasDerivAt_fullY centers x w y hy).deriv

theorem deriv_fullYY (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x w z)) y =
      secondY centers x w y := by
  have hp : ∀ᶠ z in 𝓝 y, 0 < z := isOpen_Ioi.mem_nhds hy
  have heq : deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x w z) =ᶠ[𝓝 y]
      (fun z => firstY centers x w z) := hp.mono (fun z hz => deriv_fullY centers x w z hz)
  exact ((hasDerivAt_firstY centers x w y hy).congr_of_eventuallyEq heq).deriv

#print axioms hasDerivAt_moment
#print axioms hasDerivAt_firstMoment
#print axioms deriv_fullXX
#print axioms deriv_fullWW
#print axioms deriv_fullYY
end KWGeneralSpatialDerivatives
