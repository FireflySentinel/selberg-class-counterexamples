module

public import SelbergOrthogonality.Radial.Transform

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial

variable {d Q : ℝ} {k : ℕ}

theorem int_ker (hd : 0 < d) {c : Cell} {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c)) (t : ℝ) :
    IntegrableOn (fun s => c.ker d Q k s t * g s * (Ωc d * s ^ (d-1))) (rI d Q c) := by
  have hk := ker_cont_s (c := c) (Q := Q) (k := k) hd t
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := rad d Q c.a) (b := rad d Q c.b)).exists_bound_of_continuousOn
    hk.continuousOn
  have h := (hgi.norm.const_mul C).mono' (hk.aestronglyMeasurable.mul hgi.aestronglyMeasurable)
    (ae_restrict_of_forall_mem rI_meas fun s hs => by
      simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC s (Ioc_subset_Icc_self hs)) (by positivity))
  exact h.congr (ae_of_all _ fun s => by simp only [Pi.mul_apply]; ring)

theorem Tcell_add (hd : 0 < d) {c : Cell} {g g' : ℝ → ℝ} {e e' : ℕ → ℝ}
    (hg : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c))
    (hg' : IntegrableOn (fun s => g' s * (Ωc d * s ^ (d-1))) (rI d Q c)) (t : ℝ) :
    Tcell d Q k c (g + g') (e + e') t = Tcell d Q k c g e t + Tcell d Q k c g' e' t := by
  unfold Tcell
  have h : ∀ s, c.ker d Q k s t * (g + g') s * (Ωc d * s ^ (d-1)) =
      c.ker d Q k s t * g s * (Ωc d * s ^ (d-1)) + c.ker d Q k s t * g' s * (Ωc d * s ^ (d-1)) :=
    fun s => by simp only [Pi.add_apply]; ring
  simp_rw [h]
  rw [integral_add (int_ker hd hg t) (int_ker hd hg' t)]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem Tcell_smul {c : Cell} (a : ℝ) (g : ℝ → ℝ) (e : ℕ → ℝ) (t : ℝ) :
    Tcell d Q k c (a • g) (a • e) t = a * Tcell d Q k c g e t := by
  unfold Tcell
  have h : ∀ s, c.ker d Q k s t * (a • g) s * (Ωc d * s ^ (d-1)) =
      a * (c.ker d Q k s t * g s * (Ωc d * s ^ (d-1))) :=
    fun s => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [h]
  rw [integral_const_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem Tcell_congr (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a) {g g' : ℝ → ℝ}
    (hgg : ∀ s, 0 < s → g s = g' s) (e : ℕ → ℝ) (t : ℝ) :
    Tcell d Q k c g e t = Tcell d Q k c g' e t := by
  unfold Tcell
  congr 1
  exact setIntegral_congr_fun rI_meas fun s hs => by simp only [hgg s (rI_sub hQ ha hs)]

namespace Scheme

variable {ι : Type*} (σ : Scheme d Q k ι)

theorem Dr_tsum (F : ι → ℝ) {p : ℕ} {i : ι} (hi : p ∈ (σ.cell i).S) :
    (∑' j, if p ∈ (σ.cell j).S then F j else 0) = F i := by
  rw [tsum_eq_single i fun j hji => ite_eq_right fun hj => Set.disjoint_left.mp (σ.disj hji)
    (show (p:ℝ) ∈ Ioc _ _ from (σ.good j).mem p hj)
    (show (p:ℝ) ∈ Ioc _ _ from (σ.good i).mem p hi), ite_eq_left hi]

theorem T_add (hd : 0 < d) (hQ : 0 < Q) {ξ ξ' : ℝ} {N N' : ι → ℝ → ℝ} {γ γ' g g' : ℝ → ℝ}
    {e e' : ℕ → ℝ} (h : σ.Dom ξ N γ g e) (h' : σ.Dom ξ' N' γ' g' e') (t : ℝ) :
    σ.T (g + g') (e + e') t = σ.T g e t + σ.T g' e' t := by
  unfold T
  rw [← (T_summable hd hQ h t).of_abs.tsum_add (T_summable hd hQ h' t).of_abs]
  exact tsum_congr fun i => Tcell_add hd (h.gint i) (h'.gint i) t

theorem T_smul (c : ℝ) (g : ℝ → ℝ) (e : ℕ → ℝ) (t : ℝ) :
    σ.T (c • g) (c • e) t = c * σ.T g e t := by
  unfold T
  rw [← tsum_mul_left]
  exact tsum_congr fun i => Tcell_smul c g e t

theorem T_congr (hQ : 0 < Q) {g g' : ℝ → ℝ} (hgg : ∀ s, 0 < s → g s = g' s) (e : ℕ → ℝ) :
    σ.T g e = σ.T g' e := by
  funext t
  unfold T
  exact tsum_congr fun i => Tcell_congr hQ (σ.good i).a_nonneg hgg e t

end Scheme

end Selberg.Radial
