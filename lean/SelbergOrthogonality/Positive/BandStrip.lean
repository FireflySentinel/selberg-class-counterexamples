module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ReImTopology
public import SelbergOrthogonality.Line

@[expose] public section

noncomputable section

open Complex Set

namespace Selberg.Positive

theorem rect_three_lines {f : ℂ → ℂ} {a b t₀ H la lb M σ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hH : 0 < H) (hf : DifferentiableOn ℂ f (Icc a b ×ℂ Icc (t₀ - H) (t₀ + H)))
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hM : M ≤ Real.exp (H ^ 2))
    (hleft : ∀ t ∈ Icc (t₀ - H) (t₀ + H), ‖f (a + t * I)‖ ≤ Real.exp la)
    (hright : ∀ t ∈ Icc (t₀ - H) (t₀ + H), ‖f (b + t * I)‖ ≤ Real.exp lb)
    (hall : ∀ z ∈ Icc a b ×ℂ Icc (t₀ - H) (t₀ + H), ‖f z‖ ≤ M) (hσ : σ ∈ Icc a b) :
    ‖f (σ + t₀ * I)‖ ≤ Real.exp (b ^ 2 + (b - σ) / (b - a) * la + (σ - a) / (b - a) * lb) := by
  set κ : ℝ := (b - a)⁻¹ with hκ
  have hba : 0 < b - a := sub_pos.2 hab
  have hκpos : 0 < κ := inv_pos.2 hba
  set m : ℂ → ℂ := fun z => exp ((z - t₀ * I) ^ 2 + ((z - a) * κ - 1) * la - (z - a) * κ * lb)
    with hmdef
  have hm : ∀ z, ‖m z‖ = Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2 + ((z.re - a) * κ - 1) * la
      - (z.re - a) * κ * lb) := by
    intro z
    simp only [hmdef, norm_exp]
    congr 1
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  have hmd : Differentiable ℂ m := by
    simp only [hmdef]
    fun_prop
  set U : Set ℂ := Ioo a b ×ℂ Ioo (t₀ - H) (t₀ + H) with hU
  have hcl : closure U = Icc a b ×ℂ Icc (t₀ - H) (t₀ + H) := by
    rw [hU, closure_reProdIm, closure_Ioo hab.ne, closure_Ioo (by linarith)]
  have hUsub : U ⊆ Icc a b ×ℂ Icc (t₀ - H) (t₀ + H) := hcl ▸ subset_closure
  have hfd : DiffContOnCl ℂ f U := ⟨hf.mono hUsub, hcl ▸ hf.continuousOn⟩
  have hgd : DiffContOnCl ℂ (fun z => m z • f z) U := hmd.diffContOnCl.smul hfd
  have hfr : frontier U = Icc a b ×ℂ {t₀ - H, t₀ + H} ∪ {a, b} ×ℂ Icc (t₀ - H) (t₀ + H) := by
    rw [hU, frontier_reProdIm, closure_Ioo hab.ne, closure_Ioo (by linarith),
      frontier_Ioo hab, frontier_Ioo (by linarith)]
  have hb2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hbound : ∀ z ∈ frontier U, ‖m z • f z‖ ≤ Real.exp (b ^ 2) := by
    intro z hz
    rw [hfr] at hz
    rw [norm_smul, hm]
    rcases hz with hz | hz
    · rw [mem_reProdIm] at hz
      rcases hz with ⟨hre, him⟩
      have hzr : z ∈ Icc a b ×ℂ Icc (t₀ - H) (t₀ + H) := by
        refine mem_reProdIm.2 ⟨hre, ?_⟩
        rcases him with h | h
        · rw [h]; constructor <;> linarith
        · rw [h]; constructor <;> linarith
      have hsq : (z.im - t₀) ^ 2 = H ^ 2 := by
        rcases him with h | h
        · rw [h]; ring
        · rw [h]; ring
      have h1 : (z.re - a) * κ ≤ 1 := by
        rw [hκ, ← div_eq_mul_inv, div_le_one hba]; linarith [hre.2]
      have h2 : 0 ≤ (z.re - a) * κ := mul_nonneg (by linarith [hre.1]) hκpos.le
      have h3 : z.re ^ 2 ≤ b ^ 2 := by nlinarith [hre.1, hre.2]
      calc Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2 + ((z.re - a) * κ - 1) * la
            - (z.re - a) * κ * lb) * ‖f z‖
          ≤ Real.exp (b ^ 2 - H ^ 2) * Real.exp (H ^ 2) := by
            refine mul_le_mul (Real.exp_le_exp.2 ?_) ((hall z hzr).trans hM) (norm_nonneg _)
              (Real.exp_pos _).le
            rw [hsq]
            nlinarith [mul_nonneg h2 hlb, mul_nonneg (sub_nonneg.2 h1) hla]
        _ = Real.exp (b ^ 2) := by rw [← Real.exp_add]; ring_nf
    · rw [mem_reProdIm] at hz
      rcases hz with ⟨hre, him⟩
      have hz' : z = z.re + z.im * I := (re_add_im z).symm
      rcases hre with h | h
      · have hfz : ‖f z‖ ≤ Real.exp la := by
          rw [hz', show z.re = a from h]; exact hleft _ him
        have hz0 : (z.re - a) * κ = 0 := by rw [show z.re = a from h]; ring
        rw [hz0]
        calc Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2 + (0 - 1) * la - 0 * lb) * ‖f z‖
            ≤ Real.exp (a ^ 2 - la) * Real.exp la := by
              refine mul_le_mul (Real.exp_le_exp.2 ?_) hfz (norm_nonneg _) (Real.exp_pos _).le
              rw [show z.re = a from h]; nlinarith [sq_nonneg (z.im - t₀)]
          _ ≤ Real.exp (b ^ 2) := by rw [← Real.exp_add]; gcongr; linarith
      · have h' : z.re = b := h
        have hfz : ‖f z‖ ≤ Real.exp lb := by rw [hz', h']; exact hright _ him
        have hz1 : (z.re - a) * κ = 1 := by rw [h', hκ]; field_simp
        rw [hz1]
        calc Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2 + (1 - 1) * la - 1 * lb) * ‖f z‖
            ≤ Real.exp (b ^ 2 - lb) * Real.exp lb := by
              refine mul_le_mul (Real.exp_le_exp.2 ?_) hfz (norm_nonneg _) (Real.exp_pos _).le
              rw [h']; nlinarith [sq_nonneg (z.im - t₀)]
          _ = Real.exp (b ^ 2) := by rw [← Real.exp_add]; ring_nf
  have hz0 : (σ : ℂ) + t₀ * I ∈ closure U := by
    rw [hcl, mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    exact ⟨hσ, by linarith, by linarith⟩
  have key := norm_le_of_forall_mem_frontier_norm_le
    ((Metric.isBounded_Ioo a b).reProdIm (Metric.isBounded_Ioo _ _)) hgd hbound hz0
  rw [norm_smul, hm] at key
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at key
  rw [mul_comm] at key
  have key2 := (le_div_iff₀ (Real.exp_pos _)).2 key
  rw [← Real.exp_sub] at key2
  refine key2.trans (Real.exp_le_exp.2 ?_)
  have e1 : (b - σ) / (b - a) = 1 - (σ - a) * κ := by rw [hκ]; field_simp; ring
  have e2 : (σ - a) / (b - a) = (σ - a) * κ := by rw [hκ, div_eq_mul_inv]
  rw [e1, e2]
  nlinarith [sq_nonneg σ]

theorem rpow_shift_le (α t t₀ : ℝ) :
    (2 + |t|) ^ α ≤ (2 + |t₀|) ^ α * (1 + |t - t₀|) ^ |α| := by
  have hu := abs_nonneg (t - t₀)
  have h1 : 2 + |t| ≤ (2 + |t₀|) * (1 + |t - t₀|) := by
    have := abs_sub_abs_le_abs_sub t t₀
    nlinarith [abs_nonneg t₀]
  have h2 : 2 + |t₀| ≤ (2 + |t|) * (1 + |t - t₀|) := by
    have := abs_sub_abs_le_abs_sub t₀ t
    rw [abs_sub_comm] at this
    nlinarith [abs_nonneg t]
  have p0 : 0 < 2 + |t| := by positivity
  have p1 : 0 < 2 + |t₀| := by positivity
  have p2 : 0 < 1 + |t - t₀| := by positivity
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα, ← Real.mul_rpow p1.le p2.le]
    exact Real.rpow_le_rpow p0.le h1 hα
  · rw [abs_of_nonpos hα]
    have h3 : (2 + |t₀|) ^ (-α) ≤ (2 + |t|) ^ (-α) * (1 + |t - t₀|) ^ (-α) := by
      rw [← Real.mul_rpow p0.le p2.le]
      exact Real.rpow_le_rpow p1.le h2 (by linarith)
    have e1 : (2 + |t|) ^ α * (2 + |t|) ^ (-α) = 1 := by
      rw [← Real.rpow_add p0]; simp
    have e2 : (2 + |t₀|) ^ α * (2 + |t₀|) ^ (-α) = 1 := by
      rw [← Real.rpow_add p1]; simp
    have q0 : 0 ≤ (2 + |t|) ^ α := (Real.rpow_pos_of_pos p0 _).le
    have q1 : 0 ≤ (2 + |t₀|) ^ α := (Real.rpow_pos_of_pos p1 _).le
    calc (2 + |t|) ^ α = (2 + |t|) ^ α * (2 + |t₀|) ^ (-α) * (2 + |t₀|) ^ α := by
          rw [mul_assoc, mul_comm ((2 + |t₀|) ^ (-α)), e2, mul_one]
      _ ≤ (2 + |t|) ^ α * ((2 + |t|) ^ (-α) * (1 + |t - t₀|) ^ (-α)) * (2 + |t₀|) ^ α := by
          gcongr
      _ = (2 + |t₀|) ^ α * (1 + |t - t₀|) ^ (-α) := by
          rw [← mul_assoc, e1]; ring

theorem gauss_rpow_le {p : ℝ} (hp : 0 ≤ p) (u : ℝ) :
    Real.exp (-u ^ 2) * (1 + |u|) ^ p ≤ Real.exp (p ^ 2 / 4) := by
  have h1 : (1 + |u|) ^ p ≤ Real.exp (p * |u|) := by
    calc (1 + |u|) ^ p ≤ (Real.exp |u|) ^ p :=
          Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp |u|]) hp
      _ = Real.exp (p * |u|) := by rw [← Real.exp_mul]; ring_nf
  calc Real.exp (-u ^ 2) * (1 + |u|) ^ p ≤ Real.exp (-u ^ 2) * Real.exp (p * |u|) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-u ^ 2 + p * |u|) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        nlinarith [sq_nonneg (|u| - p / 2)]

theorem gauss_exp_le {c : ℝ} (u : ℝ) : Real.exp (-u ^ 2) * Real.exp (c * |u|) ≤ Real.exp (c ^ 2 / 4) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  nlinarith [sq_nonneg (|u| - c / 2)]

theorem norm_gauss (t₀ : ℝ) (z : ℂ) :
    ‖Complex.exp ((z - t₀ * I) ^ 2)‖ = Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]

theorem strip_interp {f : ℂ → ℂ} {a b α β C c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 1 ≤ C) (hc : 0 ≤ c)
    (hf : DifferentiableOn ℂ f {s | a ≤ s.re ∧ s.re ≤ b})
    (hgrow : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * Real.exp (c * |s.im|))
    (hleft : ∀ t : ℝ, ‖f (line a t)‖ ≤ C * (2 + |t|) ^ α)
    (hright : ∀ t : ℝ, ‖f (line b t)‖ ≤ C * (2 + |t|) ^ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖f (line σ t)‖ ≤ K * (2 + |t|) ^ ((b - σ) / (b - a) * α + (σ - a) / (b - a) * β) := by
  set C₁ := Real.exp (b ^ 2) * C * Real.exp (α ^ 2 / 4 + β ^ 2 / 4) with hC₁
  have hC₁1 : 1 ≤ C₁ := by
    have e1 : 1 ≤ Real.exp (b ^ 2) := Real.one_le_exp (by positivity)
    have e2 : 1 ≤ Real.exp (α ^ 2 / 4 + β ^ 2 / 4) := Real.one_le_exp (by positivity)
    rw [hC₁]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le e1 hC) e2
  refine ⟨Real.exp (b ^ 2) * C₁, by positivity, fun σ hσ t₀ => ?_⟩
  set g : ℂ → ℂ := fun z => Complex.exp ((z - t₀ * I) ^ 2) * f z with hg
  have hgn : ∀ z, ‖g z‖ = Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) * ‖f z‖ := by
    intro z; rw [hg, norm_mul, norm_gauss]
  set Lt := Real.log (2 + |t₀|) with hLt
  have hL0 : 0 ≤ Lt := Real.log_nonneg (by linarith [abs_nonneg t₀])
  have hp0 : 0 < 2 + |t₀| := by positivity
  have hrp : ∀ e : ℝ, Real.exp (Real.log C₁ + e * Lt) = C₁ * (2 + |t₀|) ^ e := by
    intro e
    rw [Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hp0, mul_comm Lt]
  have hedge : ∀ (x e : ℝ), 0 ≤ e → e ≤ α ∨ e ≤ β → x ^ 2 ≤ b ^ 2 →
      (∀ t : ℝ, ‖f (line x t)‖ ≤ C * (2 + |t|) ^ e) →
      ∀ t : ℝ, ‖g (x + t * I)‖ ≤ Real.exp (Real.log C₁ + e * Lt) := by
    intro x e he heab hx hfx t
    rw [hrp, hgn]
    have hre : ((x : ℂ) + t * I).re = x := by simp
    have him : ((x : ℂ) + t * I).im = t := by simp
    rw [hre, him]
    have h1 := hfx t
    have h2 := rpow_shift_le e t t₀
    rw [abs_of_nonneg he] at h2
    have h3 := gauss_rpow_le he (t - t₀)
    have h4 : Real.exp (e ^ 2 / 4) ≤ Real.exp (α ^ 2 / 4 + β ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      rcases heab with h | h <;> nlinarith [sq_nonneg α, sq_nonneg β]
    have h5 : Real.exp (x ^ 2 - (t - t₀) ^ 2) = Real.exp (x ^ 2) * Real.exp (-(t - t₀) ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have h6 : Real.exp (x ^ 2) ≤ Real.exp (b ^ 2) := Real.exp_le_exp.mpr hx
    have hf0 : ‖f (line x t)‖ ≤ C * ((2 + |t₀|) ^ e * (1 + |t - t₀|) ^ e) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have hlx : ((x : ℂ) + t * I) = line x t := rfl
    rw [hlx, h5]
    calc Real.exp (x ^ 2) * Real.exp (-(t - t₀) ^ 2) * ‖f (line x t)‖
        ≤ Real.exp (b ^ 2) * Real.exp (-(t - t₀) ^ 2) * (C * ((2 + |t₀|) ^ e * (1 + |t - t₀|) ^ e)) := by
          gcongr
      _ = Real.exp (b ^ 2) * C * (2 + |t₀|) ^ e * (Real.exp (-(t - t₀) ^ 2) * (1 + |t - t₀|) ^ e) := by
          ring
      _ ≤ Real.exp (b ^ 2) * C * (2 + |t₀|) ^ e * Real.exp (α ^ 2 / 4 + β ^ 2 / 4) := by
          gcongr
          exact h3.trans h4
      _ = C₁ * (2 + |t₀|) ^ e := by rw [hC₁]; ring
  set M₀ := Real.exp (b ^ 2) * C * Real.exp (c * |t₀|) * Real.exp (c ^ 2 / 4) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set H := M₀ + 1 with hH
  have hHpos : 0 < H := by linarith
  have hMH : M₀ ≤ Real.exp (H ^ 2) := by
    have := Real.add_one_le_exp (H ^ 2)
    nlinarith
  have hrect : Icc a b ×ℂ Icc (t₀ - H) (t₀ + H) ⊆ {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
    intro z hz
    exact ⟨hz.1.1, hz.1.2⟩
  have hgd : DifferentiableOn ℂ g (Icc a b ×ℂ Icc (t₀ - H) (t₀ + H)) := by
    refine DifferentiableOn.mul ?_ (hf.mono hrect)
    exact (Differentiable.differentiableOn (by fun_prop))
  have hall : ∀ z ∈ Icc a b ×ℂ Icc (t₀ - H) (t₀ + H), ‖g z‖ ≤ M₀ := by
    intro z hz
    have hzre : a ≤ z.re ∧ z.re ≤ b := ⟨hz.1.1, hz.1.2⟩
    rw [hgn]
    have h1 := hgrow z hzre.1 hzre.2
    have hsq : z.re ^ 2 ≤ b ^ 2 := by nlinarith
    have h5 : Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) =
        Real.exp (z.re ^ 2) * Real.exp (-(z.im - t₀) ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have h6 : Real.exp (c * |z.im|) ≤ Real.exp (c * |t₀|) * Real.exp (c * |z.im - t₀|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := abs_sub_abs_le_abs_sub z.im t₀
      nlinarith
    have h7 := gauss_exp_le (c := c) (z.im - t₀)
    rw [h5]
    calc Real.exp (z.re ^ 2) * Real.exp (-(z.im - t₀) ^ 2) * ‖f z‖
        ≤ Real.exp (b ^ 2) * Real.exp (-(z.im - t₀) ^ 2) *
            (C * (Real.exp (c * |t₀|) * Real.exp (c * |z.im - t₀|))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsq)
            (Real.exp_pos _).le) (h1.trans (mul_le_mul_of_nonneg_left h6 (by linarith)))
            (norm_nonneg _) (by positivity)
      _ = Real.exp (b ^ 2) * C * Real.exp (c * |t₀|) *
            (Real.exp (-(z.im - t₀) ^ 2) * Real.exp (c * |z.im - t₀|)) := by ring
      _ ≤ M₀ := by rw [hM₀]; gcongr
  have hla : 0 ≤ Real.log C₁ + α * Lt := by
    have := Real.log_nonneg hC₁1; positivity
  have hlb : 0 ≤ Real.log C₁ + β * Lt := by
    have := Real.log_nonneg hC₁1; positivity
  have hkey := rect_three_lines (f := g) ha hab hHpos hgd hla hlb hMH
    (fun t _ => hedge a α hα (Or.inl le_rfl) (by nlinarith) hleft t)
    (fun t _ => hedge b β hβ (Or.inr le_rfl) le_rfl hright t) hall hσ
  have hlhs : ‖f (line σ t₀)‖ ≤ ‖g (σ + t₀ * I)‖ := by
    rw [hgn]
    have hre : ((σ : ℂ) + t₀ * I).re = σ := by simp
    have him : ((σ : ℂ) + t₀ * I).im = t₀ := by simp
    rw [hre, him, sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (sq_nonneg σ))
  have hba : 0 < b - a := by linarith
  have hw : b ^ 2 + (b - σ) / (b - a) * (Real.log C₁ + α * Lt) +
      (σ - a) / (b - a) * (Real.log C₁ + β * Lt) =
      b ^ 2 + (Real.log C₁ + ((b - σ) / (b - a) * α + (σ - a) / (b - a) * β) * Lt) := by
    field_simp
    ring
  rw [hw, Real.exp_add, hrp] at hkey
  calc ‖f (line σ t₀)‖ ≤ _ := hlhs.trans hkey
    _ = _ := by ring
