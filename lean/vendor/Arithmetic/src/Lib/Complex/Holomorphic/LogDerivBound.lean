module

public import Lib.Compat
public import Mathlib

@[expose] public section

open Filter Metric Topology

theorem Differentiable.meromorphic {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z => (hf.analyticAt z).meromorphicAt

theorem Differentiable.meromorphicOrderAt_eq_zero_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ : ℂ} : meromorphicOrderAt f ρ = 0 ↔ f ρ ≠ 0 :=
  (hf.analyticAt ρ).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff

protected theorem Differentiable.dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) :=
  fun z => ((hf.analyticAt z).dslope c).differentiableAt

theorem Complex.sub_one_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
  ne_zero_of_re_pos (by simpa)

theorem MeromorphicOn.eq_of_eqOn_one_lt_re {f g : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hU : IsPreconnected U) (mem : 2 ∈ U)
    (eq : ∀ s : ℂ, 1 < s.re → f s = g s) {ρ : ℂ} (hρ : ρ ∈ U) (left : AnalyticAt ℂ f ρ)
    (right : AnalyticAt ℂ g ρ) : f ρ = g ρ := by
  have near : f =ᶠ[𝓝 2] g :=
    (Complex.continuous_re.continuousAt.eventually_const_lt (by simp)).mono eq
  have top : meromorphicOrderAt (f - g) ρ = ⊤ :=
    (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU mem hρ
      (meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin_of_mem_nhds (eventuallyEq_iff_sub.1 near)))
  simpa [top, sub_eq_zero] using
    (left.sub right).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff

theorem ContinuousAt.tendsto_sub_mul_zero {g : ℂ → ℂ} {ρ : ℂ} (hg : ContinuousAt g ρ) (U : Set ℂ) :
    Tendsto (fun s => (s - ρ) * g s) (𝓝[U] ρ) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by simpa using (tendsto_id.sub_const ρ).mul hg

theorem logDeriv_sub_zpow_mul {g : ℂ → ℂ} {ρ s : ℂ} (n : ℤ) (apart : s - ρ ≠ 0)
    (hg : DifferentiableAt ℂ g s) (ne : g s ≠ 0) :
    logDeriv (fun z => (z - ρ) ^ n * g z) s = n / (s - ρ) + logDeriv g s := by
  rw [logDeriv_fun_mul (f := fun z => (z - ρ) ^ n) s (zpow_ne_zero n apart) ne
    (by fun_prop (disch := exact .inl apart)) hg, logDeriv_fun_zpow (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

theorem tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f ρ) (order : meromorphicOrderAt f ρ = n) :
    Tendsto (fun s => (s - ρ) * logDeriv f s) (𝓝[≠] ρ) (𝓝 n) := by
  obtain ⟨g, hg, ne, eq : f =ᶠ[𝓝[≠] ρ] fun s => (s - ρ) ^ n * g s⟩ :=
    (meromorphicOrderAt_eq_int_iff hf).1 order
  have regular : ContinuousAt (logDeriv g) ρ := (hg.deriv.div hg ne).continuousAt
  refine tendsto_sub_nhds_zero_iff.1 ((regular.tendsto_sub_mul_zero _).congr' ?_)
  filter_upwards [logDeriv_congr_nhdsNE eq, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne ne))] with s eq hs ⟨analytic, ne⟩
  have apart : s - ρ ≠ 0 := sub_ne_zero.2 hs
  rw [eq, logDeriv_sub_zpow_mul n apart analytic.differentiableAt ne]
  field
