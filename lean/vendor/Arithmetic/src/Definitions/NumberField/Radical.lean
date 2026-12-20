module

public import Mathlib

@[expose] public section

open Module Real NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

namespace NumberField

noncomputable def truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ᶠ v ∈ S, v.logNorm) / finrank ℚ K

end NumberField
