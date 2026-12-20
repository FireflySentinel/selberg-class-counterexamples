module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import SelbergOrthogonality.TwistPrimitive.Data
public import SelbergOrthogonality.TwistPrimitive.FactorData
public import SelbergOrthogonality.ZeroCount.RvMFE

@[expose] public section

noncomputable section

open Set Filter Topology Complex

namespace Selberg.DegreeOne

theorem exists_quotient_on {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {f h : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hh : AnalyticOnNhd ℂ h U) {z₀ : ℂ} (hz₀U : z₀ ∈ U)
    (hz₀ : h z₀ ≠ 0) (hord : ∀ z ∈ U, analyticOrderAt h z ≤ analyticOrderAt f z) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧ ∀ z ∈ U, f z = k z * h z := by
  set q : ℂ → ℂ := fun z => f z / h z with hq
  have hmq : MeromorphicOn q U := fun z hz => (hf z hz).meromorphicAt.div (hh z hz).meromorphicAt
  set k := toMeromorphicNFOn q U with hk
  have hhtop : ∀ z ∈ U, analyticOrderAt h z ≠ ⊤ := by
    intro z hz
    have h0 : analyticOrderAt h z₀ ≠ ⊤ := by
      rw [(hh z₀ hz₀U).analyticOrderAt_eq_zero.mpr hz₀]
      exact ENat.zero_ne_top
    exact hh.analyticOrderAt_ne_top_of_isPreconnected hUc hz₀U hz h0
  have hkan : ∀ z ∈ U, AnalyticAt ℂ k z := by
    intro z hz
    have hNF : MeromorphicNFAt k z := meromorphicNFOn_toMeromorphicNFOn q U hz
    refine hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    rw [hk, meromorphicOrderAt_toMeromorphicNFOn hmq hz, hq,
      show (fun z => f z / h z) = f / h from rfl,
      meromorphicOrderAt_div (hf z hz).meromorphicAt (hh z hz).meromorphicAt,
      (hf z hz).meromorphicOrderAt_eq, (hh z hz).meromorphicOrderAt_eq]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hhtop z hz)
    have hle := hord z hz
    rw [← hn] at hle ⊢
    rcases eq_or_ne (analyticOrderAt f z) ⊤ with htop | htop
    · rw [htop]
      simp
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hm] at hle ⊢
      have hnm : n ≤ m := by exact_mod_cast hle
      simp only [ENat.map_natCast]
      have h' : (0 : WithTop ℤ) ≤ (((m : ℤ) - n : ℤ) : WithTop ℤ) :=
        WithTop.coe_nonneg.mpr (by omega)
      exact_mod_cast h'
  refine ⟨k, hkan, fun z hz => ?_⟩
  have hev : f =ᶠ[𝓝 z₀] fun w => k w * h w := by
    filter_upwards [(hh z₀ hz₀U).continuousAt.eventually_ne hz₀, hU.mem_nhds hz₀U] with w hw hwU
    have hqa : AnalyticAt ℂ q w := (hf w hwU).div (hh w hwU) hw
    have hkw : k w = q w := by
      rw [hk, toMeromorphicNFOn_eq_toMeromorphicNFAt hmq hwU,
        toMeromorphicNFAt_eq_self.mpr hqa.meromorphicNFAt]
    rw [hkw, hq]
    exact (div_mul_cancel₀ (f w) hw).symm
  have hB : AnalyticOnNhd ℂ (fun w => k w * h w) U := fun w hw => (hkan w hw).mul (hh w hw)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hB hUc hz₀U hev hz

theorem shift_real_of_factor {a b c : Coeff} {A Ab Ac : Archimedean} {mb mc : ℕ}
    {g gb gc : ℂ → ℂ} (hF : Continuation a A 0 g)
    (hz : ∀ s, Explicit.xi A 0 g s = 0 → s.re = 1 / 2) (hA : ∀ j, (A.shift j).im = 0)
    (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc) (hbc : a = b * c) (j : Fin Ab.r) :
    (Ab.shift j).im = 0 := by
  have hmem := (Explicit.data_mem hF hz hb hc hbc 0 0).2.2 j
  obtain ⟨⟨p₁, p₂⟩, ⟨h₁, -⟩, he⟩ := hmem
  have hp₁ : p₁.im = 0 := by
    rcases h₁ with h₁ | ⟨j', k, h₁⟩
    · simp only at h₁
      rw [h₁]
      rfl
    · simp only at h₁
      rw [h₁, Complex.div_ofReal_im]
      simp [hA j']
  have h2 := congrArg Prod.snd he
  simp only [Explicit.pairMap] at h2
  change _ = Ab.shift j at h2
  rw [← h2]
  simp [hp₁]

theorem ord_le_of_lam {a b c : Coeff} {A Ab Ac : Archimedean} {mb mc : ℕ} {g gb gc : ℂ → ℂ}
    (hF : Continuation a A 0 g) (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : a = b * c) {M Lam : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hxi : ∀ s, Explicit.xi A 0 g s = κ * (M s * Lam s)) (hM : Differentiable ℂ M)
    (hL : Differentiable ℂ Lam) {s : ℂ} (hs : ZeroCount.htop A < s.im) (hs1 : s ≠ 1)
    (hav : Lam s = 0 → gb s ≠ 0) : analyticOrderAt gb s ≤ analyticOrderAt M s := by
  by_cases hgb : gb s = 0
  swap
  · rw [(hb.entire.analyticAt s).analyticOrderAt_eq_zero.mpr hgb]
    exact zero_le
  have hLs : Lam s ≠ 0 := fun h0 => hav h0 hgb
  have hpow : AnalyticAt ℂ (fun z : ℂ => (z - 1) ^ (mb + mc)) s :=
    (analyticAt_id.sub analyticAt_const).pow _
  have e1 : analyticOrderAt (g * fun z : ℂ => (z - 1) ^ (mb + mc)) s =
      analyticOrderAt (gb * gc) s := by
    congr 1
    funext z
    exact Explicit.prod_relation hF hb hc hbc z
  rw [analyticOrderAt_mul (hF.entire.analyticAt s) hpow,
    hpow.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr hs1)), add_zero,
    analyticOrderAt_mul (hb.entire.analyticAt s) (hc.entire.analyticAt s)] at e1
  have hxio := ZeroCount.order_xi_im hF hs
  have hxi2 : analyticOrderAt (Explicit.xi A 0 g) s = analyticOrderAt M s := by
    rw [show Explicit.xi A 0 g = (fun _ => κ) * (M * Lam) from funext hxi,
      analyticOrderAt_mul analyticAt_const ((hM.mul hL).analyticAt s),
      analyticOrderAt_mul (hM.analyticAt s) (hL.analyticAt s),
      analyticAt_const.analyticOrderAt_eq_zero.mpr hκ,
      (hL.analyticAt s).analyticOrderAt_eq_zero.mpr hLs, zero_add, add_zero]
  calc analyticOrderAt gb s ≤ analyticOrderAt gb s + analyticOrderAt gc s := le_self_add
    _ = analyticOrderAt g s := e1.symm
    _ = analyticOrderAt M s := by rw [← hxio, hxi2]

end Selberg.DegreeOne
