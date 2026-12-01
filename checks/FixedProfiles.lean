import KWFixedProfiles

example (b : Fin 2 → ℝ → ℝ) (s : KWTargetApproximation.Amplitude) (j : Fin 2) (t : ℝ) :
    KWTargetApproximation.gamma (KWFixedProfiles.datum b) s j t 2 = s j * b j t :=
  KWFixedProfiles.curve b s j t

#print axioms KWFixedProfiles.minimum
