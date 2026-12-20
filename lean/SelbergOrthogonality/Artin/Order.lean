module

public import SelbergOrthogonality.Artin.ArtinGamma
public import SelbergOrthogonality.Factorization.AuxRH

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.Artin

open Reflection PowerRH

def HG (G : ℂ → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 8 ≤ w.re → ‖G w‖ ≤ Real.exp (M * (1 + ‖w‖) ^ 2)

lemma HG.mul {f g : ℂ → ℂ} (hf : HG f) (hg : HG g) : HG (fun w => f w * g w) := by
  obtain ⟨M, hM, h1⟩ := hf
  obtain ⟨N, hN, h2⟩ := hg
  refine ⟨M + N, by positivity, fun w hw => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h1 w hw) (h2 w hw) (norm_nonneg _) (Real.exp_pos _).le

lemma HG.of_qg {f : ℂ → ℂ} (hf : QuadraticGrowth f) : HG f := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC.le, fun w _ => h w⟩

lemma HG.one : HG (fun _ => 1) := ⟨0, le_rfl, fun w _ => by simp⟩

lemma HG.list_prod {α : Type*} (A : List α) (F : α → ℂ → ℂ) (h : ∀ b ∈ A, HG (F b)) :
    HG (fun w => (A.map fun b => F b w).prod) := by
  induction A with
  | nil => simpa using HG.one
  | cons b A ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h b List.mem_cons_self).mul (ih fun c hc => h c (List.mem_cons_of_mem b hc))

lemma gamma_shift_le {w : ℂ} {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hw : a ≤ (w + c).re) :
    ‖Complex.Gamma (w + c)‖ ≤ 2 / a * Real.exp (2 * (1 + c) ^ 2 * (1 + ‖w‖) ^ 2) := by
  refine (norm_gamma_le_exp ha hw).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have h1 : ‖w + c‖ ≤ (1 + c) * (1 + ‖w‖) := by
    have := norm_add_le w (c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hc] at this
    nlinarith [norm_nonneg w]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h2
  linarith

lemma exp_absorb {K x : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) : K ≤ Real.exp (K * x) := by
  have := Real.add_one_le_exp (K * x)
  nlinarith

lemma HG_gC {c : ℝ} (hc : 0 ≤ c) : HG (fun w => Gammaℂ (w + c)) := by
  refine ⟨2 * (1 + c) ^ 2 + 64 / 3, by positivity, fun w hw => ?_⟩
  have hre : 3 / 8 ≤ (w + c).re := by simp; linarith
  show ‖Gammaℂ (w + (c : ℂ))‖ ≤ _
  rw [Gammaℂ_def, norm_mul, norm_mul]
  have hp : ‖(2 * (Real.pi : ℂ)) ^ (-(w + c))‖ ≤ 1 := by
    have h2π : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h2π, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.pi_gt_three])
      (by simp; linarith)
  have hg := gamma_shift_le (by norm_num : (0 : ℝ) < 3 / 8) hc hre
  have hX : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have hK := exp_absorb (K := 64 / 3) (by norm_num) hX
  have e : ‖(2 : ℂ)‖ = 2 := by simp
  rw [e]
  calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-(w + c))‖ * ‖Complex.Gamma (w + c)‖
      ≤ 2 * 1 * (2 / (3 / 8) * Real.exp (2 * (1 + c) ^ 2 * (1 + ‖w‖) ^ 2)) := by gcongr
    _ = 32 / 3 * Real.exp (2 * (1 + c) ^ 2 * (1 + ‖w‖) ^ 2) := by ring
    _ ≤ Real.exp (64 / 3 * (1 + ‖w‖) ^ 2) * Real.exp (2 * (1 + c) ^ 2 * (1 + ‖w‖) ^ 2) := by
        gcongr; linarith
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma HG_gR {c : ℝ} (hc : 0 ≤ c) : HG (fun w => Gammaℝ (w + c)) := by
  refine ⟨2 * (1 + c) ^ 2 + 64 / 3, by positivity, fun w hw => ?_⟩
  show ‖Gammaℝ (w + (c : ℂ))‖ ≤ _
  rw [Gammaℝ_def, norm_mul]
  have hp : ‖(Real.pi : ℂ) ^ (-(w + c) / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by simp; linarith)
  have e : (w + c) / 2 = w / 2 + ((c / 2 : ℝ) : ℂ) := by push_cast; ring
  have hre : 3 / 16 ≤ (w / 2 + ((c / 2 : ℝ) : ℂ)).re := by simp; linarith
  have hg := gamma_shift_le (by norm_num : (0 : ℝ) < 3 / 16) (by linarith) hre
  have hn : ‖w / 2‖ ≤ ‖w‖ := by rw [norm_div]; simp
  have hX : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have hK := exp_absorb (K := 64 / 3) (by norm_num) hX
  rw [e]
  have hc2 : (1 + c / 2) ^ 2 ≤ (1 + c) ^ 2 := by nlinarith
  have h3 : (1 + ‖w / 2‖) ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg (w / 2)]
  calc ‖(Real.pi : ℂ) ^ (-(w + c) / 2)‖ * ‖Complex.Gamma (w / 2 + ((c / 2 : ℝ) : ℂ))‖
      ≤ 1 * (2 / (3 / 16) * Real.exp (2 * (1 + c / 2) ^ 2 * (1 + ‖w / 2‖) ^ 2)) := by gcongr
    _ ≤ 32 / 3 * Real.exp (2 * (1 + c) ^ 2 * (1 + ‖w‖) ^ 2) := by
        rw [one_mul]
        have : 2 / (3 / 16 : ℝ) = 32 / 3 := by norm_num
        rw [this]
        gcongr
    _ ≤ Real.exp (64 / 3 * (1 + ‖w‖) ^ 2) * Real.exp (2 * (1 + c) ^ 2 * (1 + ‖w‖) ^ 2) := by
        gcongr; linarith
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma HG_bF (f : Bool) {b : WeilBlock} (hb : Adm b) : HG (fun w => bF f b w) := by
  cases b with
  | one t e =>
    have ht : t = 0 := hb
    subst ht
    rw [bF_one]
    exact HG_gR (Nat.cast_nonneg _)
  | two k t =>
    obtain ⟨ht, hk⟩ := hb
    subst ht
    rw [bF_two]
    refine HG_gC ?_
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

lemma HG_archG {ι : Type*} (X : Chars ι) (par : ι → Bool) {A : List WeilBlock}
    (hA : ∀ b ∈ A, Adm b) (i : ι) : HG (archG X par A i) := by
  have h1 : HG (fun w => ((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * w / 2)) := by
    have := qg_cpow (x := X.q i) (by linarith [X.q_ge i]) (((A.map WeilBlock.dim).sum : ℂ) / 2)
    refine HG.of_qg ?_
    convert this using 3 with w
    ring
  have h2 : HG (lprod (par i) A) := HG.list_prod A (fun b w => bF (par i) b w) fun b hb =>
    HG_bF (par i) (hA b hb)
  exact h1.mul h2

lemma HG_Jinv {q : ℕ} (hq : q ≠ 0) : HG (fun w => (Jf q w)⁻¹) := by
  have hN := Nf_pos hq
  have e : (fun w => (Jf q w)⁻¹) = fun w => ((Nf q : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) * w) *
      (((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) * w) * ((1 / 2 : ℂ) * (Complex.Gamma w)⁻¹)) := by
    funext w
    unfold Jf
    rw [Gammaℂ_def, mul_inv, mul_inv, mul_inv]
    have hN' : ((Nf q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [← Complex.cpow_neg, ← Complex.cpow_neg]
    push_cast
    ring_nf
  rw [e]
  refine HG.of_qg ((qg_cpow hN _).mul ((qg_cpow (by positivity) _).mul ?_))
  exact (qg_const _).mul reciprocal_gamma_growth

lemma HG_artG (d L : ℕ) (i : PrimChar) : HG (artG d L i) := by
  have := (HG_archG charsP par (adm_archTwists d L) i).mul (HG_Jinv i.pos.ne')
  convert this using 2 with w
  unfold artG
  rw [div_eq_mul_inv]

theorem qg_of_prop {Λ G : ℂ → ℂ} {θ r C Q M : ℝ} (hθ : θ < 1 / 4) (hr0 : 0 ≤ r)
    (hQ : 0 < Q) (hM : 0 ≤ M) (hG : ∀ w : ℂ, 3 / 8 ≤ w.re → ‖G w‖ ≤ Real.exp (M * (1 + ‖w‖) ^ 2))
    (hfe : ∀ s, ‖Λ s‖ = ‖Λ (1 - conj s)‖)
    (h1 : ∀ z : ℂ, |z.re| ≤ θ / 2 → ‖Λ (1 / 2 + z)‖ ≤
      Real.exp (C + r * Real.log (Q * (2 + |z.im|))) * (‖G (1 / 2 + z)‖ + ‖G (1 / 2 - conj z)‖))
    (h2 : ∀ z : ℂ, θ / 2 ≤ z.re → ‖Λ (1 / 2 + z)‖ ≤
      Real.exp (C + r * Real.log (Q * (2 + |z.im|))) * ‖G (1 / 2 + z)‖) :
    QuadraticGrowth Λ := by
  set N : ℝ := |C| + r * |Real.log Q| + 2 * r + 2 + 4 * M with hN
  have hN0 : 0 ≤ N := by positivity
  have key : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖Λ s‖ ≤ Real.exp (N * (1 + ‖s‖) ^ 2) := by
    intro s hs
    set z := s - 1 / 2 with hz
    have hsz : s = 1 / 2 + z := by rw [hz]; ring
    have hzim : z.im = s.im := by simp [hz]
    have hzre : z.re = s.re - 1 / 2 := by simp [hz]
    have hGs := hG s (by linarith)
    have hX : 0 ≤ ‖s‖ := norm_nonneg s
    have hB : ‖Λ s‖ ≤ Real.exp (C + r * Real.log (Q * (2 + |s.im|))) *
        (2 * Real.exp (M * (2 + ‖s‖) ^ 2)) := by
      have hGs' : ‖G s‖ ≤ Real.exp (M * (2 + ‖s‖) ^ 2) :=
        hGs.trans (Real.exp_le_exp.mpr (by nlinarith))
      rcases le_or_gt (θ / 2) z.re with hc | hc
      · have := h2 z hc
        rw [← hsz, hzim] at this
        refine this.trans ?_
        gcongr
        linarith [Real.exp_pos (M * (2 + ‖s‖) ^ 2)]
      · have := h1 z (by rw [abs_le]; constructor <;> linarith)
        have e : 1 / 2 - conj z = 1 - conj s := by
          rw [hz, map_sub, map_div₀, map_one, map_ofNat]; ring
        rw [← hsz, hzim, e] at this
        refine this.trans ?_
        have hre' : 3 / 8 ≤ (1 - conj s).re := by simp; linarith
        have hG2 : ‖G (1 - conj s)‖ ≤ Real.exp (M * (2 + ‖s‖) ^ 2) :=
          (hG _ hre').trans (Real.exp_le_exp.mpr (by
            have hn' : ‖1 - conj s‖ ≤ 1 + ‖s‖ := (norm_sub_le _ _).trans (by simp)
            have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖1 - conj s‖ ≤ 2 + ‖s‖) 2
            nlinarith))
        gcongr
        linarith
    have hlog : Real.log (Q * (2 + |s.im|)) ≤ |Real.log Q| + 1 + ‖s‖ := by
      rw [Real.log_mul hQ.ne' (by positivity)]
      have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + |s.im|)
      have h4 := Complex.abs_im_le_norm s
      have h5 := le_abs_self (Real.log Q)
      linarith
    have hrl : r * Real.log (Q * (2 + |s.im|)) ≤ r * (|Real.log Q| + 1 + ‖s‖) :=
      mul_le_mul_of_nonneg_left hlog hr0
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine hB.trans ?_
    calc Real.exp (C + r * Real.log (Q * (2 + |s.im|))) * (2 * Real.exp (M * (2 + ‖s‖) ^ 2))
        ≤ Real.exp (|C| + r * (|Real.log Q| + 1 + ‖s‖)) *
            (Real.exp 1 * Real.exp (M * (2 + ‖s‖) ^ 2)) := by
          gcongr
          linarith [le_abs_self C]
      _ = Real.exp (|C| + r * |Real.log Q| + r + 1 + r * ‖s‖ + M * (2 + ‖s‖) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [hN]
          have hrq : 0 ≤ r * |Real.log Q| := mul_nonneg hr0 (abs_nonneg _)
          nlinarith [abs_nonneg C, mul_nonneg hrq hX, mul_nonneg hrq (mul_nonneg hX hX),
            mul_nonneg hr0 hX, mul_nonneg hr0 (mul_nonneg hX hX), mul_nonneg hM hX, mul_nonneg hX hX,
            mul_nonneg hM (mul_nonneg hX hX), mul_nonneg (abs_nonneg C) hX,
            mul_nonneg (abs_nonneg (Real.log Q)) hX, mul_nonneg (abs_nonneg C) (mul_nonneg hX hX),
            mul_nonneg (abs_nonneg (Real.log Q)) (mul_nonneg hX hX)]
  refine ⟨4 * N + 1, by positivity, fun s => ?_⟩
  have hX : 0 ≤ ‖s‖ := norm_nonneg s
  rcases le_or_gt (1 / 2) s.re with hs | hs
  · refine (key s hs).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg hN0 (mul_nonneg hX hX)]
  · rw [hfe s]
    have h1s : 1 / 2 ≤ (1 - conj s).re := by simp; linarith
    refine (key _ h1s).trans (Real.exp_le_exp.mpr ?_)
    have hn : ‖1 - conj s‖ ≤ 1 + ‖s‖ := (norm_sub_le _ _).trans (by simp)
    have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖1 - conj s‖ ≤ 2 + ‖s‖) 2
    nlinarith [mul_nonneg hN0 (mul_nonneg hX hX), mul_nonneg hN0 hX]

end Selberg.Artin
