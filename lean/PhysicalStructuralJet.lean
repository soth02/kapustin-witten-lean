import GeneralHessianJet
import PhysicalJetGeometry

/-! Structural identities evaluated on physical radii, retaining center indices.
Height jets here differentiate the independent amplitude with these radii frozen;
they are not total physical height derivatives. -/
noncomputable section
namespace KWPhysicalStructuralJet
set_option maxHeartbeats 1000000
open KWGeometryBounds KWPhysicalPairCoefficient KWRootPairIndexing
open KWIndependentRadiusDerivatives KWGeneralStructuralJet KWGeneralHessianJet
open KWPhysicalJetGeometry
open scoped BigOperators

private theorem sum_fin_cast {n m : ℕ} (h : n = m) (F : Fin n → ℝ) :
    (∑ i : Fin n, F i) = ∑ i : Fin m, F (Fin.cast h.symm i) := by
  subst m
  rfl

private theorem sum_map_indices {α β : Type*} (f : α → β) (l : List α)
    (F : Fin (l.map f).length → ℝ) :
    (∑ i, F i) = ∑ i : Fin l.length, F (Fin.cast (List.length_map (f := f)).symm i) :=
  sum_fin_cast (List.length_map (f := f)) F

def radii (centers : List (ℝ × ℝ)) (x w y : ℝ) : List ℝ :=
  centers.map (fun p => radius x w y p.1 p.2)

def first (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  fullAmplitude (centers.eraseIdx i.val) x w y

def mixed (centers : List (ℝ × ℝ)) (x w y : ℝ) (i j : Fin centers.length) : ℝ :=
  if i = j then 0 else fullAmplitude (remainingAt centers i.val j.val) x w y

def heightFirst (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  deriv (amplitude (radii centers x w y)) y

def heightSecond (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  deriv (deriv (amplitude (radii centers x w y))) y

def heightMixed (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  deriv (amplitude (radii (centers.eraseIdx i.val) x w y)) y

theorem amplitude_map (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    amplitude (centers.map (fun p => radius x w y p.1 p.2)) y =
      fullAmplitude centers x w y := rfl

theorem physical_euler (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    (∑ i : Fin centers.length, R centers x w y i * first centers x w y i) +
      y*heightFirst centers x w y =
      ((centers.length : ℝ)+1)*fullAmplitude centers x w y := by
  have h := euler_identity (centers.map (fun p => radius x w y p.1 p.2)) y
  simp_rw [sum_map_indices] at h
  simp_rw [firstRadius_eq] at h
  simpa only [List.length_map, List.getElem_map, List.eraseIdx_map, amplitude_map,
    first, R, heightFirst, radii, Fin.coe_cast] using h

theorem physical_wave (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    heightSecond centers x w y =
      ∑ i : Fin centers.length, ∑ j : Fin centers.length, mixed centers x w y i j := by
  have h := wave_identity (centers.map (fun p => radius x w y p.1 p.2)) y
  simp_rw [sum_map_indices] at h
  simp_rw [mixedRadius_piecewise] at h
  simpa only [List.length_map, remainingAt, List.eraseIdx_map, amplitude_map,
    mixed, heightSecond, radii, Fin.coe_cast, Fin.cast_inj] using h

theorem weighted_mixed_row (centers : List (ℝ × ℝ)) (x w y : ℝ)
    (i : Fin centers.length) (weight : (ℝ × ℝ) → ℝ) :
    (∑ j : Fin centers.length, weight centers[j.val] * mixed centers x w y i j) =
      ∑ k : Fin (centers.eraseIdx i.val).length,
        weight (centers.eraseIdx i.val)[k.val] *
          fullAmplitude ((centers.eraseIdx i.val).eraseIdx k.val) x w y := by
  classical
  have hz : weight centers[i.val] * mixed centers x w y i i = 0 := by simp [mixed]
  have he : (∑ j : Fin centers.length, weight centers[j.val] * mixed centers x w y i j) =
      ∑ j ∈ Finset.univ.erase i, weight centers[j.val] * mixed centers x w y i j := by
    simpa only [hz, add_zero] using
      (Finset.sum_erase_add (Finset.univ : Finset (Fin centers.length))
        (fun j => weight centers[j.val] * mixed centers x w y i j) (Finset.mem_univ i)).symm
  rw [he]
  calc
    _ = ∑ j ∈ Finset.univ.erase i,
        weight centers[j.val] * fullAmplitude (remainingAt centers i.val j.val) x w y := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [mixed, if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
    _ = _ := KWErasureReindexing.sum_double_erasure centers i
      (fun a rem => weight a * fullAmplitude rem x w y)

theorem physical_differentiated_euler (centers : List (ℝ × ℝ)) (x w y : ℝ)
    (i : Fin centers.length) :
    (∑ j : Fin centers.length, R centers x w y j * mixed centers x w y i j) +
      y*heightMixed centers x w y i = (centers.length : ℝ)*first centers x w y i := by
  have hr := weighted_mixed_row centers x w y i (fun p => radius x w y p.1 p.2)
  change (∑ j, R centers x w y j * mixed centers x w y i j) = _ at hr
  rw [hr]
  have hlen : (centers.eraseIdx i.val).length + 1 = centers.length := by
    rw [List.length_eraseIdx_of_lt i.isLt]
    have := i.isLt
    omega
  have hreal : ((centers.eraseIdx i.val).length : ℝ)+1 = (centers.length : ℝ) := by
    exact_mod_cast hlen
  have h := physical_euler (centers.eraseIdx i.val) x w y
  rw [hreal] at h
  exact h

theorem physical_endpoint (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    (heightFirst centers x w y)^2 - (∑ i : Fin centers.length, first centers x w y i)^2 =
      (centers.map (fun p => (radius x w y p.1 p.2)^2-y^2)).prod := by
  have h := endpoint_jet_identity (centers.map (fun p => radius x w y p.1 p.2)) y
  simp_rw [sum_map_indices] at h
  simp_rw [firstRadius_eq] at h
  simpa only [List.length_map, List.eraseIdx_map, List.map_map, Function.comp_def,
    amplitude_map, first, heightFirst, radii, Fin.coe_cast] using h

theorem mixed_symmetric (centers : List (ℝ × ℝ)) (x w y : ℝ)
    (i j : Fin centers.length) : mixed centers x w y i j = mixed centers x w y j i := by
  simp only [mixed, remainingAt, eq_comm, max_comm, min_comm]

theorem endpoint_planar (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    (heightFirst centers x w y)^2 - (∑ i : Fin centers.length, first centers x w y i)^2 =
      planarPotential centers x w := by
  rw [physical_endpoint, ← Fin.prod_univ_fun_getElem]
  exact KWPhysicalJetGeometry.endpoint_product centers x w y

#print axioms physical_euler
#print axioms physical_wave
#print axioms physical_differentiated_euler
#print axioms physical_endpoint
#print axioms weighted_mixed_row
#print axioms endpoint_planar
end KWPhysicalStructuralJet
