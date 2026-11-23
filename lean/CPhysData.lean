import CPhysAmbient

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Matrix
noncomputable section
namespace KWCPhys363

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℝ
abbrev Mat24 := Matrix (Fin 24) (Fin 24) ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def Islot : Fin 8 → Fin 2 × Fin 4 :=
  ![(0,1),(0,2),(0,0),(0,3),(1,1),(1,2),(1,0),(1,3)]
noncomputable def Jrow : Fin 8 → Fin 8 := ![6,5,3,0,2,1,7,4]
noncomputable def Jsign : Fin 8 → ℝ := ![1,-1,-1,1,1,-1,-1,1]
noncomputable def signedMatrix (row : Fin 8 → Fin 8) (sign : Fin 8 → ℝ) : Mat8 :=
  fun i k => if k = row i then sign i else 0

noncomputable def Nx : Mat8 := signedMatrix ![3,6,5,0,7,2,1,4] ![-1,1,-1,1,-1,1,-1,1]
noncomputable def Nw : Mat8 := signedMatrix ![6,3,4,1,2,7,0,5] ![-1,-1,1,1,-1,-1,1,1]
noncomputable def Kmat0 : Mat8 := signedMatrix ![7,2,1,4,3,6,5,0] ![1,1,-1,1,-1,-1,1,-1]
noncomputable def Kmat1 : Mat8 := signedMatrix ![2,7,0,5,6,3,4,1] ![-1,1,1,1,1,-1,-1,-1]
noncomputable def Kmat2 : Mat8 := signedMatrix ![1,0,7,6,5,4,3,2] ![1,-1,1,1,-1,1,-1,-1]

noncomputable def slot (k : Fin 24) : Fin 8 := ⟨k.val / 3, by omega⟩
noncomputable def fibre (k : Fin 24) : Fin 3 := ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩
noncomputable def kr (B : Mat8) (D : Mat3) : Mat24 :=
  fun i k => B (slot i) (slot k) * D (fibre i) (fibre k)
noncomputable def ad (v : R24) : Mat3 :=
  ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]]
noncomputable def adT : Mat3 := ![![0,0,0], ![0,0,-1], ![0,1,0]]
noncomputable def adXf : Mat3 := ![![0,0,1], ![0,0,0], ![-1,0,0]]
noncomputable def adYf : Mat3 := ![![0,-1,0], ![1,0,0], ![0,0,0]]
noncomputable def X : Mat24 := kr Nx 1
noncomputable def Y : Mat24 := kr Nw 1
noncomputable def L : Mat24 := kr 1 adT
noncomputable def j : Mat8 := (1 / 2 : ℝ) • (Nx * Nw - Kmat0 * Kmat1)
noncomputable def G : Mat24 := kr j 1 + L
noncomputable def U (φ : ℝ) : Mat24 := NormedSpace.exp ℝ (φ • G)
noncomputable def Uinv (φ : ℝ) : Mat24 := (U φ)⁻¹

noncomputable def mv (B : Mat24) (v : C24) : C24 :=
  fun i => ∑ k : Fin 24, (B i k : ℂ) * v k
noncomputable def mvReal (B : Mat24) (v : R24) : R24 :=
  fun i => ∑ k : Fin 24, B i k * v k
noncomputable def phase (n : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))
noncomputable def reconstruction (n : ℤ) (g : P) (h : Height) (φ : ℝ) : C24 :=
  mv (U φ) (fun k => phase n φ * g h k)
noncomputable def realReconstruction (g : P0) (h : Height) (φ : ℝ) : R24 :=
  mvReal (U φ) (g h)
noncomputable def Dn (n : ℤ) (g : P) : Prop := cartesianDomain reconstruction n g
noncomputable def D0r (g : P0) : Prop := realCartesianDomain realReconstruction g

/-- Outside (0,1], this extension is zero; derivatives are only integrated in (0,1).
No extension regularity at either endpoint is requested. -/
noncomputable def extend (g : P) (h : ℝ) : C24 :=
  if hh : h ∈ Set.Ioc (0 : ℝ) 1 then g ⟨h, hh⟩ else 0
noncomputable def heightDeriv (g : P) (h : ℝ) : C24 :=
  fun k => deriv (fun x => extend g x k) h
noncomputable def square (v : C24) : ℝ := ∑ k : Fin 24, ‖v k‖ ^ 2
noncomputable def p (h : ℝ) : ℝ := 1 - h^2
noncomputable def s (h : ℝ) : ℝ := Real.sqrt (p h)
noncomputable def q (h : ℝ) : ℝ := 1 + h^2 / 3
noncomputable def M (h : ℝ) : Mat24 := h • (1 : Mat24) + s h • X
noncomputable def A (h : ℝ) : Mat24 := p h • (1 : Mat24) - (h * s h) • X
noncomputable def C (h : ℝ) : Mat24 := (s h)⁻¹ • Y
noncomputable def a (h : ℝ) : ℝ := -2 * p h / q h
noncomputable def V0 (h : ℝ) : Mat24 :=
  (p h / (h * q h)) • (kr Kmat0 adXf + kr Kmat1 adYf) +
  ((1 + 3*h^2) / (h * q h)) • kr Kmat2 adT
noncomputable def angular (n : ℤ) (g : P) (h : ℝ) : C24 :=
  fun k => Complex.I * (n : ℂ) * extend g h k + mv G (extend g h) k
noncomputable def Tn (n : ℤ) (g : P) (h : ℝ) : C24 :=
  mv (M h).transpose
    (mv (A h) (heightDeriv g h) +
      mv (C h) (angular n g h + (a h : ℂ) • mv L (extend g h)) +
      mv (V0 h) (extend g h))

noncomputable def sourceValue (v : KWA3StaticSlices.SliceCorrection)
    (z : Cartesian) : R24 := fun k =>
  (if (Islot (slot k)).1 = 0 then v.1 z else v.2 z)
    (Islot (slot k)).2 (fibre k)
noncomputable def spatialPoint (r : ℝ) (h : Height) (φ : ℝ) : Cartesian :=
  r • spherePoint h φ
noncomputable def fourierNormalization : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
noncomputable def prof (v : KWA3StaticSlices.SliceCorrection) (n : ℤ) (t : ℝ) : P :=
  fun h k => ((Real.exp (t / 2) * fourierNormalization : ℝ) : ℂ) *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      phase (-n) φ * mv (Uinv φ)
        (fun i => (sourceValue v (spatialPoint (Real.exp t) h φ) i : ℂ)) k
noncomputable def radialDeriv (v : KWA3StaticSlices.SliceCorrection)
    (n : ℤ) (t h : ℝ) : C24 :=
  fun k => deriv (fun u => extend (prof v n u) h k) t
noncomputable def Rad (v : KWA3StaticSlices.SliceCorrection) (n : ℤ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (square (radialDeriv v n t h))
noncomputable def AnDensity (n : ℤ) (g : P) (h : ℝ) : ℝ :=
  square (extend g h) / 4 + p h * square (heightDeriv g h) +
  square (angular n g h) / p h + square (extend g h) / h^2
noncomputable def An (n : ℤ) (g : P) : ℝ≥0∞ :=
  ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (AnDensity n g h)
noncomputable def Bn (n : ℤ) (g : P) : ℝ≥0∞ :=
  ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (square (Tn n g h - (1 / 2 : ℂ) • extend g h))

/-- The fixed physical data only. No estimates or representation identity are fields. -/
noncomputable def c_phys : KWMW43Channels.ChannelCarrier where
  P := P
  P0 := P0
  coe := realInclusion
  prof := prof
  Rad := Rad
  An := An
  Bn := Bn
  Dn := Dn
  D0r := D0r

theorem c_phys_P : c_phys.P = P := rfl
theorem c_phys_P0 : c_phys.P0 = P0 := rfl
theorem c_phys_coe : c_phys.coe = realInclusion := rfl
theorem c_phys_prof : c_phys.prof = prof := rfl
theorem c_phys_Rad : c_phys.Rad = Rad := rfl
theorem c_phys_An : c_phys.An = An := rfl
theorem c_phys_Bn : c_phys.Bn = Bn := rfl
theorem c_phys_Dn : c_phys.Dn = Dn := rfl
theorem c_phys_D0r : c_phys.D0r = D0r := rfl
theorem U_definition (φ : ℝ) : U φ = NormedSpace.exp ℝ (φ • G) := rfl
theorem Uinv_definition (φ : ℝ) : Uinv φ = (U φ)⁻¹ := rfl
theorem G_definition : G = kr ((1/2 : ℝ) • (Nx*Nw-Kmat0*Kmat1)) 1 + kr 1 adT := rfl
theorem signed_output_value : Jsign 1 * (3 : ℝ) = -3 := by
  norm_num [Jsign]
theorem wrong_output_sign_refuted : ¬ ((1 : ℝ) * 3 = Jsign 1 * 3) := by
  norm_num [Jsign]
theorem Nx03_value : Nx 0 3 = -1 := by norm_num [Nx, signedMatrix]
theorem K007_value : Kmat0 0 7 = 1 := by norm_num [Kmat0, signedMatrix]

end KWCPhys363
