import GeneralStructuralJet
import GeneralSpatialDerivatives
import IndependentRadiusDerivatives
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open scoped BigOperators
namespace KWSpatialJetAssembly
open KWGeneralSpatialDerivatives
variable {ι : Type*}

def contraction (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ)
    (V : ι → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ i : Fin indices.length, V indices[i.val] * moment (indices.eraseIdx i.val) f h k s

theorem contraction_cons (i : ι) (rest : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ)
    (V : ι → ℝ) (k : ℕ) (s : ℝ) :
    contraction (i::rest) f h V k s = V i * moment rest f h k s +
      f i s * contraction rest f h V k s + h s * contraction rest f h V (k+1) s := by
  simp only [contraction, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, List.eraseIdx_zero, List.eraseIdx_cons_succ,
    List.tail_cons, moment_cons]
  simp_rw [mul_add, Finset.sum_add_distrib]
  simp_rw [mul_left_comm (V _)]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem firstMoment_eq_contractions (indices : List ι) (f g : ι → ℝ → ℝ)
    (h j : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    firstMoment indices f g h j k s = contraction indices f h (fun i => g i s) k s +
      j s * contraction indices f h (fun _ => 1) (k+1) s := by
  induction indices generalizing k with
  | nil => simp [firstMoment, contraction]
  | cons i rest ih =>
    rw [firstMoment, ih k, ih (k+1), contraction_cons, contraction_cons]
    ring

/-- Height derivative with every independent radius frozen at its current value. -/
def heightJet (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (amplitude indices (fun i _ => f i s) id) (h s)

theorem heightJet_eq (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (s : ℝ) :
    heightJet indices f h s = moment indices f h 0 s / 2 +
      h s / 2 * contraction indices f h (fun _ => 1) 1 s := by
  have hd := hasDerivAt_amplitude indices (fun i _ => f i s) (fun _ _ => 0) id (fun _ => 1)
    (h s) (fun i _ => hasDerivAt_const (h s) (f i s)) (hasDerivAt_id (h s))
  unfold heightJet
  rw [hd.deriv]
  unfold amplitudeFirst
  rw [firstMoment_eq_contractions]
  simp only [contraction, zero_mul, Finset.sum_const_zero, zero_add, one_mul,
    moment, id_eq]
  ring

/-- Actual first derivative decomposed into position-preserving erased amplitudes
and the independent-height derivative. -/
theorem amplitudeFirst_chain (indices : List ι) (f g : ι → ℝ → ℝ) (h j : ℝ → ℝ)
    (s : ℝ) :
    amplitudeFirst indices f g h j s =
      (∑ i : Fin indices.length, g indices[i.val] s * amplitude (indices.eraseIdx i.val) f h s) +
      j s * heightJet indices f h s := by
  rw [heightJet_eq]
  unfold amplitudeFirst
  rw [firstMoment_eq_contractions]
  simp only [amplitude, contraction]
  simp_rw [mul_left_comm (g _ s) (h s / 2)]
  simp_rw [← mul_assoc, ← Finset.mul_sum]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

theorem hasDerivAt_amplitude_chain (indices : List ι) (f g : ι → ℝ → ℝ)
    (h j : ℝ → ℝ) (s : ℝ)
    (hf : ∀ i ∈ indices, HasDerivAt (f i) (g i s) s)
    (hh : HasDerivAt h (j s) s) :
    HasDerivAt (amplitude indices f h)
      ((∑ i : Fin indices.length, g indices[i.val] s * amplitude (indices.eraseIdx i.val) f h s) +
        j s * heightJet indices f h s) s := by
  rw [← amplitudeFirst_chain]
  exact hasDerivAt_amplitude indices f g h j s hf hh

theorem heightJet_eq_independent (indices : List ι) (f : ι → ℝ → ℝ)
    (h : ℝ → ℝ) (s : ℝ) :
    heightJet indices f h s =
      deriv (KWIndependentRadiusDerivatives.amplitude (indices.map (fun i => f i s))) (h s) := by
  have heq : amplitude indices (fun i _ => f i s) id =
      KWIndependentRadiusDerivatives.amplitude (indices.map (fun i => f i s)) := by
    funext z
    simp only [amplitude, moment, KWIndependentRadiusDerivatives.amplitude,
      KWPolarizedWeight.productWeight, List.map_map, Function.comp_def, pow_zero, one_mul, id_eq]
  unfold heightJet
  rw [heq]

def physicalHeight (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  deriv (KWIndependentRadiusDerivatives.amplitude
    (centers.map (fun p => KWGeometryBounds.radius x w y p.1 p.2))) y

theorem physical_firstX_chain (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers z w y) x =
      (∑ i : Fin centers.length, (x-(centers[i.val]).1) /
        KWGeometryBounds.radius x w y (centers[i.val]).1 (centers[i.val]).2 *
        KWPhysicalPairCoefficient.fullAmplitude (centers.eraseIdx i.val) x w y) := by
  rw [deriv_fullX centers x w y hy]
  unfold firstX
  rw [amplitudeFirst_chain]
  simp only [factorXFirst, amplitude_eq_fullX, zero_mul, add_zero, one_mul,
    physicalHeight, factorX, id_eq]

theorem physical_firstW_chain (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x z y) w =
      (∑ i : Fin centers.length, (w-(centers[i.val]).2) /
        KWGeometryBounds.radius x w y (centers[i.val]).1 (centers[i.val]).2 *
        KWPhysicalPairCoefficient.fullAmplitude (centers.eraseIdx i.val) x w y) := by
  rw [deriv_fullW centers x w y hy]
  unfold firstW
  rw [amplitudeFirst_chain]
  simp only [factorWFirst, amplitude_eq_fullW, zero_mul, add_zero, one_mul,
    physicalHeight, factorW, id_eq]

theorem physical_firstY_chain (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x w z) y =
      (∑ i : Fin centers.length, (y) /
        KWGeometryBounds.radius x w y (centers[i.val]).1 (centers[i.val]).2 *
        KWPhysicalPairCoefficient.fullAmplitude (centers.eraseIdx i.val) x w y) + physicalHeight centers x w y := by
  rw [deriv_fullY centers x w y hy]
  unfold firstY
  rw [amplitudeFirst_chain]
  rw [heightJet_eq_independent]
  simp only [factorYFirst, amplitude_eq_fullY, zero_mul, add_zero, one_mul,
    physicalHeight, factorY, id_eq]

theorem hasDerivAt_listProduct (indices : List ι) (f g : ι → ℝ → ℝ) (s : ℝ)
    (hf : ∀ i ∈ indices, HasDerivAt (f i) (g i s) s) :
    HasDerivAt (fun z => (indices.map (fun i => f i z)).prod)
      (∑ i : Fin indices.length, g indices[i.val] s *
        ((indices.eraseIdx i.val).map (fun a => f a s)).prod) s := by
  induction indices with
  | nil => simpa using (hasDerivAt_const s (1:ℝ))
  | cons i rest ih =>
    have hd := (hf i List.mem_cons_self).mul
      (ih (fun a ha => hf a (List.mem_cons_of_mem i ha)))
    convert hd using 1
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, List.eraseIdx_zero,
      List.eraseIdx_cons_succ, List.tail_cons, List.map_cons, List.prod_cons]
    simp_rw [mul_left_comm (g _ s), ← Finset.mul_sum]

def heightJetSecond (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (deriv (KWIndependentRadiusDerivatives.amplitude (indices.map (fun i => f i s)))) (h s)

theorem heightJet_eq_products (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (s : ℝ) :
    heightJet indices f h s =
      ((indices.map (fun i => f i s+h s)).prod +
        (indices.map (fun i => f i s-h s)).prod)/2 := by
  rw [heightJet_eq_independent, KWGeneralStructuralJet.height_derivative_endpoint]
  simp only [KWPolarizedWeight.productWeight, List.map_map, Function.comp_def,
    mul_one, sub_eq_add_neg]

theorem heightJetSecond_eq (indices : List ι) (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (s : ℝ) :
    heightJetSecond indices f h s =
      ((∑ i : Fin indices.length, ((indices.eraseIdx i.val).map (fun a => f a s+h s)).prod) -
        (∑ i : Fin indices.length, ((indices.eraseIdx i.val).map (fun a => f a s-h s)).prod))/2 := by
  have hp := hasDerivAt_listProduct indices (fun i z => f i s+z) (fun _ _ => 1) (h s)
    (fun i _ => by simpa using (hasDerivAt_const (h s) (f i s)).add (hasDerivAt_id (h s)))
  have hm := hasDerivAt_listProduct indices (fun i z => f i s-z) (fun _ _ => -1) (h s)
    (fun i _ => by simpa using (hasDerivAt_const (h s) (f i s)).sub (hasDerivAt_id (h s)))
  have heq : deriv (KWIndependentRadiusDerivatives.amplitude (indices.map (fun i => f i s))) =
      (fun z => ((indices.map (fun i => f i s+z)).prod +
        (indices.map (fun i => f i s-z)).prod)/2) := by
    funext z
    rw [KWGeneralStructuralJet.height_derivative_endpoint]
    simp only [KWPolarizedWeight.productWeight, List.map_map, Function.comp_def,
      mul_one, sub_eq_add_neg]
  unfold heightJetSecond
  rw [heq, ((hp.add hm).div_const 2).deriv]
  simp only [one_mul, neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem hasDerivAt_heightJet (indices : List ι) (f g : ι → ℝ → ℝ) (h j : ℝ → ℝ)
    (s : ℝ) (hf : ∀ i ∈ indices, HasDerivAt (f i) (g i s) s)
    (hh : HasDerivAt h (j s) s) :
    HasDerivAt (heightJet indices f h)
      ((∑ i : Fin indices.length, g indices[i.val] s * heightJet (indices.eraseIdx i.val) f h s) +
        j s * heightJetSecond indices f h s) s := by
  have hp := hasDerivAt_listProduct indices (fun i z => f i z+h z)
    (fun i z => g i z+j z) s (fun i hi => (hf i hi).add hh)
  have hm := hasDerivAt_listProduct indices (fun i z => f i z-h z)
    (fun i z => g i z-j z) s (fun i hi => (hf i hi).sub hh)
  have heq : heightJet indices f h = (fun z =>
      ((indices.map (fun i => f i z+h z)).prod + (indices.map (fun i => f i z-h z)).prod)/2) :=
    funext (heightJet_eq_products indices f h)
  rw [heq]
  convert (hp.add hm).div_const 2 using 1
  rw [heightJetSecond_eq]
  dsimp only
  simp only [heightJet_eq_products, add_mul, sub_mul, mul_add, ← mul_div_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div, ← Finset.mul_sum]
  ring_nf
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, add_comm (f _ s) (h s)]
  ring

theorem amplitudeSecond_chain_nested (indices : List ι) (f g l : ι → ℝ → ℝ)
    (h j n : ℝ → ℝ) (s : ℝ)
    (hf : ∀ i ∈ indices, HasDerivAt (f i) (g i s) s)
    (hg : ∀ i ∈ indices, HasDerivAt (g i) (l i s) s)
    (hh : HasDerivAt h (j s) s) (hj : HasDerivAt j (n s) s) :
    amplitudeSecond indices f g l h j n s =
      (∑ i : Fin indices.length, l indices[i.val] s * amplitude (indices.eraseIdx i.val) f h s) +
      (∑ i : Fin indices.length, g indices[i.val] s *
        (∑ k : Fin (indices.eraseIdx i.val).length,
          g (indices.eraseIdx i.val)[k.val] s * amplitude ((indices.eraseIdx i.val).eraseIdx k.val) f h s)) +
      2*j s*(∑ i : Fin indices.length, g indices[i.val] s * heightJet (indices.eraseIdx i.val) f h s) +
      n s*heightJet indices f h s + (j s)^2*heightJetSecond indices f h s := by
  have hs : HasDerivAt
      (fun z => ∑ i : Fin indices.length, g indices[i.val] z * amplitude (indices.eraseIdx i.val) f h z)
      (∑ i : Fin indices.length, (l indices[i.val] s * amplitude (indices.eraseIdx i.val) f h s +
        g indices[i.val] s * ((∑ k : Fin (indices.eraseIdx i.val).length,
          g (indices.eraseIdx i.val)[k.val] s * amplitude ((indices.eraseIdx i.val).eraseIdx k.val) f h s) +
          j s*heightJet (indices.eraseIdx i.val) f h s))) s := by
    apply HasDerivAt.sum
    intro i _
    exact (hg _ (List.getElem_mem i.isLt)).mul
      (hasDerivAt_amplitude_chain (indices.eraseIdx i.val) f g h j s
        (fun a ha => hf a (List.mem_of_mem_eraseIdx ha)) hh)
  have hd := hs.add (hj.mul (hasDerivAt_heightJet indices f g h j s hf hh))
  have heq : amplitudeFirst indices f g h j = (fun z =>
      (∑ i : Fin indices.length, g indices[i.val] z * amplitude (indices.eraseIdx i.val) f h z) +
      j z*heightJet indices f h z) := funext (amplitudeFirst_chain indices f g h j)
  have hactual := hasDerivAt_amplitudeFirst indices f g l h j n s hf hg hh hj
  rw [heq] at hactual
  have he := hactual.unique hd
  rw [he]
  simp only [mul_add, Finset.sum_add_distrib]
  have hsum : (∑ i : Fin indices.length,
      g indices[i.val] s * (j s * heightJet (indices.eraseIdx i.val) f h s)) =
      j s * (∑ i : Fin indices.length, g indices[i.val] s * heightJet (indices.eraseIdx i.val) f h s) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

def physicalHeightSecond (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  deriv (deriv (KWIndependentRadiusDerivatives.amplitude
    (centers.map (fun p => KWGeometryBounds.radius x w y p.1 p.2)))) y

theorem physical_secondXX_chain (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers z w y)) x =
      (∑ i : Fin centers.length, KWPhysicalTwoRoot.radiusXX x w y (centers[i.val]).1 (centers[i.val]).2 *
        KWPhysicalPairCoefficient.fullAmplitude (centers.eraseIdx i.val) x w y) +
      (∑ i : Fin centers.length, ((x-(centers[i.val]).1) / KWGeometryBounds.radius x w y (centers[i.val]).1 (centers[i.val]).2) *
        (∑ k : Fin (centers.eraseIdx i.val).length, ((x-((centers.eraseIdx i.val)[k.val]).1) / KWGeometryBounds.radius x w y ((centers.eraseIdx i.val)[k.val]).1 ((centers.eraseIdx i.val)[k.val]).2) *
          KWPhysicalPairCoefficient.fullAmplitude ((centers.eraseIdx i.val).eraseIdx k.val) x w y)) := by
  rw [deriv_fullXX centers x w y hy]
  unfold secondX
  rw [amplitudeSecond_chain_nested centers (factorX w y) (factorXFirst w y)
    (factorXSecond w y) (fun _ => y) (fun _ => 0) (fun _ => 0) x
    (fun p _ => KWRadiusDerivatives.hasDerivAt_x x w y p.1 p.2 hy)
    (fun p _ => KWPhysicalTwoRoot.hasDerivAt_ratioX x w y p.1 p.2 hy)
    (hasDerivAt_const x y) (hasDerivAt_const x 0)]
  simp only [factorXFirst, factorXSecond, amplitude_eq_fullX, zero_mul, mul_zero,
    add_zero, one_mul, mul_one, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0),
    heightJet_eq_independent, heightJetSecond, physicalHeight, physicalHeightSecond, factorX, id_eq]

theorem physical_secondWW_chain (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x z y)) w =
      (∑ i : Fin centers.length, KWPhysicalTwoRoot.radiusWW x w y (centers[i.val]).1 (centers[i.val]).2 *
        KWPhysicalPairCoefficient.fullAmplitude (centers.eraseIdx i.val) x w y) +
      (∑ i : Fin centers.length, ((w-(centers[i.val]).2) / KWGeometryBounds.radius x w y (centers[i.val]).1 (centers[i.val]).2) *
        (∑ k : Fin (centers.eraseIdx i.val).length, ((w-((centers.eraseIdx i.val)[k.val]).2) / KWGeometryBounds.radius x w y ((centers.eraseIdx i.val)[k.val]).1 ((centers.eraseIdx i.val)[k.val]).2) *
          KWPhysicalPairCoefficient.fullAmplitude ((centers.eraseIdx i.val).eraseIdx k.val) x w y)) := by
  rw [deriv_fullWW centers x w y hy]
  unfold secondW
  rw [amplitudeSecond_chain_nested centers (factorW x y) (factorWFirst x y)
    (factorWSecond x y) (fun _ => y) (fun _ => 0) (fun _ => 0) w
    (fun p _ => KWRadiusDerivatives.hasDerivAt_w x w y p.1 p.2 hy)
    (fun p _ => KWPhysicalTwoRoot.hasDerivAt_ratioW x w y p.1 p.2 hy)
    (hasDerivAt_const w y) (hasDerivAt_const w 0)]
  simp only [factorWFirst, factorWSecond, amplitude_eq_fullW, zero_mul, mul_zero,
    add_zero, one_mul, mul_one, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0),
    heightJet_eq_independent, heightJetSecond, physicalHeight, physicalHeightSecond, factorW, id_eq]

theorem physical_secondYY_chain (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => KWPhysicalPairCoefficient.fullAmplitude centers x w z)) y =
      (∑ i : Fin centers.length, KWPhysicalTwoRoot.radiusYY x w y (centers[i.val]).1 (centers[i.val]).2 *
        KWPhysicalPairCoefficient.fullAmplitude (centers.eraseIdx i.val) x w y) +
      (∑ i : Fin centers.length, ((y) / KWGeometryBounds.radius x w y (centers[i.val]).1 (centers[i.val]).2) *
        (∑ k : Fin (centers.eraseIdx i.val).length, ((y) / KWGeometryBounds.radius x w y ((centers.eraseIdx i.val)[k.val]).1 ((centers.eraseIdx i.val)[k.val]).2) *
          KWPhysicalPairCoefficient.fullAmplitude ((centers.eraseIdx i.val).eraseIdx k.val) x w y)) +
      2*(∑ i : Fin centers.length, ((y) / KWGeometryBounds.radius x w y (centers[i.val]).1 (centers[i.val]).2) * physicalHeight (centers.eraseIdx i.val) x w y) +
      physicalHeightSecond centers x w y := by
  rw [deriv_fullYY centers x w y hy]
  unfold secondY
  rw [amplitudeSecond_chain_nested centers (factorY x w) (factorYFirst x w)
    (factorYSecond x w) (id) (fun _ => 1) (fun _ => 0) y
    (fun p _ => KWRadiusDerivatives.hasDerivAt_y x w y p.1 p.2 hy)
    (fun p _ => KWPhysicalTwoRoot.hasDerivAt_ratioY x w y p.1 p.2 hy)
    (hasDerivAt_id y) (hasDerivAt_const y 1)]
  simp only [factorYFirst, factorYSecond, amplitude_eq_fullY, zero_mul, mul_zero,
    add_zero, one_mul, mul_one, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0),
    heightJet_eq_independent, heightJetSecond, physicalHeight, physicalHeightSecond, factorY, id_eq]

#print axioms amplitudeSecond_chain_nested
#print axioms physical_secondXX_chain
#print axioms physical_secondWW_chain
#print axioms physical_secondYY_chain
end KWSpatialJetAssembly
