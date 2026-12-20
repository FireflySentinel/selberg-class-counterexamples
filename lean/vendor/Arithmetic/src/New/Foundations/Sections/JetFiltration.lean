module

public import New.Foundations.Sections.Parabolic

@[expose] public section

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

section Ring

variable {A : Type} [CommRing A] {M : RankModule A} (s : OnePoint A) (e : ℕ) (z z' : M.Filtration)

theorem map_expansionHom_pow : (z.pow (Fin e)).map (expansionHom s e) = z.pow (Fin e) :=
  (eq_of_le_of_mean_le (fun _ => Sub.map_le_iff_le_comap.1 (Sub.map_pow_le ..))
    (mean_map ..).le).symm

theorem inner_pow_jetFiltration :
    ⟪z.pow (Fin e), jetFiltration s e z'⟫ = e * ⟪z, z'⟫ + ∑ j : Fin e, j * z.mean := by
  rw [← map_expansionHom_pow s, jetFiltration, (isConeEmbedding_map _ (Sub.comap_inf _)).map_inner]
  simp [Filtration.inner_pi, inner_shift, Finset.sum_add_distrib]

theorem jetFiltration_coneAdd :
    jetFiltration s e (z ∔ z') = jetFiltration s e z ∔ z'.pow (Fin e) := by
  calc jetFiltration s e (z ∔ z')
    _ = ((Filtration.box fun j : Fin e => z.shift j) ∔ z'.pow _).map (expansionHom s e) := by
        simp only [jetFiltration, ← shift_coneAdd, Filtration.pi_coneAdd]
    _ = _ := by
        rw [(isConeEmbedding_map _ (Sub.comap_inf _)).map_coneAdd,
          map_expansionHom_pow, jetFiltration]

end Ring

variable {K : Type} [Field K] {M : RankModule K} {s : OnePoint K} {z : M.Filtration} {e : ℕ}
  {c : ∀ e, M.Sub (Fin e)}

theorem lovasz_dim_valuesAt {R : ℕ} (hz : z.HasIntegerJumps R) (A : M.Sub (Fin e)) :
    letI v (U) := dim ((A ⊓ U).valuesAt s)
    lovasz v (jetFiltration s e z) =
      ∑ j ∈ .range (2 * R), v ((jetFiltration s e z).step (R - j)) - R * v ⊤ := by
  set J := jetFiltration s e z
  let v (U) := dim ((A ⊓ U).valuesAt s)
  have integer (a : ℝ) : J.step ⌈a⌉ = J.step a := by
    simp [J, step_jetFiltration, ← hz.step_ceil (_ - _)]
  have low : const (-R) ≤ J :=
    const_le_iff.2 (step_jetFiltration_eq_top_of_step_eq_top (hz.isBounded.top _ le_rfl))
  have high (a) (lt : a > (R : ℝ)) : v (J.step a) = 0 := by
    have vanish : (A ⊓ J.step a).valuesAt s ≤ ⊥ := by
      grw [inf_le_right, Sub.valuesAt, map_jetRow_step_jetFiltration_le,
        hz.isBounded.bot _ (by simpa)]
    simp [v, le_bot_iff.1 vanish, dim_bot]
  simpa [lovasz, two_mul, v] using
    integral_mul_sub_eq_sum integer (by simp [v, dim_bot]) low high continuous_one

noncomputable def valuesOfWeight (c : ∀ e, M.Sub (Fin e)) (s : OnePoint K) (z : M.Filtration)
    (a : ℝ) : M.Sub Unit :=
  ⨆ e, (c e ⊓ (jetFiltration s e z).step a).valuesAt s

theorem tendsto_dim_valuesOfWeight [Infinite K] (generic : ∀ᶠ t in cofinite, IsSaturatedAt c t)
    (a : ℝ) :
    Tendsto (fun k => dim ((c (k + 1) ⊓ (jetFiltration s _ z).step a).valuesAt s)) atTop
      (𝓝 (dim (valuesOfWeight c s z a))) :=
  let ⟨_, ht, ne⟩ := (generic.and (eventually_cofinite_ne s)).exists
  have grows := (ht.inf (isSaturatedAt_step_jetFiltration ne.symm)).monotone_valuesAt ne.symm
  (continuous_val.tendsto _).comp ((tendsto_atTop_iSup grows).comp (tendsto_add_atTop_nat 1))

namespace IsSaturatedAt

variable (hc : IsSaturatedAt c s)
include hc

theorem dim_inf_step_jetFiltration_succ (a : ℝ) (e : ℕ) :
    dim (c (e + 1) ⊓ (jetFiltration s _ z).step a) =
      dim (c e ⊓ (jetFiltration s e z).step (a - 1)) +
        dim ((c (e + 1) ⊓ (jetFiltration s _ z).step a).valuesAt s) := by
  rw [dim_eq_dim_comap_add_dim_valuesAt s, Sub.comap_inf, hc,
    comap_localParameter_step_jetFiltration]

theorem inner_jetFiltration (e : ℕ) :
    letI v (k U) := dim ((c (k + 1) ⊓ U).valuesAt s)
    ⟪indicator (c e), jetFiltration s e z⟫ =
      ∑ k ∈ .range e, (dim (c k) + lovasz (v k) (jetFiltration s (k + 1) z)) := by
  induction e with
  | zero => simp [Subsingleton.elim (c 0) ⊥, inner_indicator_bot]
  | succ e ih =>
    let v (U) := dim ((c (e + 1) ⊓ U).valuesAt s)
    let J := jetFiltration s (e + 1) z
    let J' := (jetFiltration s e z).shift 1
    have step (a) : val (c (e + 1) ⊓ J.step a) - val (c e ⊓ J'.step a) = v (J.step a) :=
      sub_eq_of_eq_add' (hc.dim_inf_step_jetFiltration_succ a e)
    have divided : ⟪indicator (c (e + 1)), J⟫ - ⟪indicator (c e), J'⟫ = lovasz v J := by
      simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← MeasureTheory.integral_sub,
        integrable_val_inf_sub]
      congr with a
      rw [sub_sub_sub_comm, step, step_zero, step_zero]
      split_ifs <;> simp [v, hc.dim_valuesAt, dim_bot]
    rw [Finset.sum_range_succ, ← ih, ← divided, inner_shift, mean_indicator]
    ring

theorem inner_jetFiltration_zero (e : ℕ) :
    ⟪indicator (c e), jetFiltration s e 0⟫ = ∑ k ∈ Finset.range e, dim (c k) := by
  simp [hc.inner_jetFiltration, lovasz_dim_valuesAt .zero]

end IsSaturatedAt

end ParabolicBundle
