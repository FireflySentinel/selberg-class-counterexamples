module

public import SelbergOrthogonality.Automorphic.RS.GL1
public import SelbergOrthogonality.Automorphic.Input
public import SelbergOrthogonality.Automorphic.Defs

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp

theorem hasProd_primesFrom_of {f : ℕ → ℂ} {a : ℂ} (hf : HasProd (fun p : Nat.Primes => f p) a)
    (h0 : ∀ p : ℕ, p.Prime → f p ≠ 0) (N : ℕ) :
    HasProd (fun p : primesFrom N => f p)
      (a * ∏ p ∈ (Finset.range N).subtype Nat.Prime, (f p)⁻¹) := by
  classical
  have hh : HasProd (fun p : Nat.Primes => if (p : ℕ) < N then (f p)⁻¹ else 1)
      (∏ p ∈ (Finset.range N).subtype Nat.Prime, (f p)⁻¹) := by
    have := hasProd_prod_of_ne_finset_one (s := (Finset.range N).subtype Nat.Prime)
      (L := SummationFilter.unconditional Nat.Primes) (f := fun p : Nat.Primes => if (p : ℕ) < N then (f p)⁻¹ else 1) (fun p hp => by
        have : ¬ (p : ℕ) < N := fun h => hp (Finset.mem_subtype.mpr (Finset.mem_range.mpr h))
        simp [this])
    convert this using 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (p : ℕ) < N := Finset.mem_range.mp (Finset.mem_subtype.mp hp)
    simp [this]
  have hm := hf.mul hh
  let g : primesFrom N → Nat.Primes := fun p => ⟨p, p.2.1⟩
  have hg : Function.Injective g := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  have e : (fun p : Nat.Primes => f p * if (p : ℕ) < N then (f p)⁻¹ else 1) =
      fun p : Nat.Primes => if (p : ℕ) < N then 1 else f p := by
    funext p
    split_ifs
    · exact mul_inv_cancel₀ (h0 p p.2)
    · exact mul_one _
  rw [e, ← hg.hasProd_iff] at hm
  · convert hm using 1
    funext p
    have : ¬ ((p : ℕ) < N) := not_lt.mpr p.2.2
    show f p = if (p : ℕ) < N then 1 else f p
    exact (ite_eq_right this).symm
  · rintro ⟨p, hp⟩ hpr
    have hpN : p < N := by
      by_contra hle
      exact hpr ⟨⟨p, hp, not_lt.mp hle⟩, rfl⟩
    simp [hpN]

theorem logPole_of_tendsto {S T : ParameterSystem} {N K : ℕ} {F : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hP : ∀ᶠ s : ℝ in 𝓝[>] 1, HasProd (fun p : primesFrom N => rankinFactor S T p s) (F s))
    (hlim : Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ K * F s) (𝓝[>] 1) (𝓝 c)) :
    LogPole S T N K := by
  have hlog : Tendsto (fun s : ℝ => Real.log ‖((s : ℂ) - 1) ^ K * F s‖) (𝓝[>] 1)
      (𝓝 (Real.log ‖c‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hc)).tendsto.comp hlim.norm
  have hne : ∀ᶠ s : ℝ in 𝓝[>] 1, ((s : ℂ) - 1) ^ K * F s ≠ 0 := hlim.eventually_ne hc
  have hclose : ∀ᶠ s : ℝ in 𝓝[>] 1,
      |Real.log ‖((s : ℂ) - 1) ^ K * F s‖ - Real.log ‖c‖| < 1 := by
    have := hlog.eventually (Metric.ball_mem_nhds _ one_pos)
    simpa [Metric.mem_ball, Real.dist_eq] using this
  refine ⟨|Real.log ‖c‖| + 1, ?_⟩
  filter_upwards [hP, hne, hclose, self_mem_nhdsWithin] with s hs hn hcl hs1
  have hs1' : (1 : ℝ) < s := hs1
  have hpos : 0 < s - 1 := sub_pos.mpr hs1'
  have hF : F s ≠ 0 := right_ne_zero_of_mul hn
  have hnorm : ‖(s : ℂ) - 1‖ = s - 1 := by
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  have hid : Real.log ‖F s‖ - K * Real.log (1 / (s - 1)) =
      Real.log ‖((s : ℂ) - 1) ^ K * F s‖ := by
    rw [norm_mul, norm_pow, hnorm, Real.log_mul (pow_ne_zero _ hpos.ne') (norm_ne_zero_iff.mpr hF),
      Real.log_pow, one_div, Real.log_inv]
    ring
  refine ⟨F s, hs, hF, ?_⟩
  rw [hid]
  have := abs_sub_abs_le_abs_sub (Real.log ‖((s : ℂ) - 1) ^ K * F s‖) (Real.log ‖c‖)
  linarith

theorem one_sub_ne_zero_of_norm_lt {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ≠ 0 := fun h => by
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at hx
  exact lt_irrefl _ hx

theorem norm_mul_cpow_lt {p : ℕ} (hp : p.Prime) {c : ℂ} (hc : ‖c‖ ≤ 1) {w : ℂ} (hw : 0 < w.re) :
    ‖c * (p : ℂ) ^ (-w)‖ < 1 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have h1 : (p : ℝ) ^ (-w.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  calc ‖c‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ < 1 := by rw [one_mul]; exact h1

theorem tendsto_eFac (N : ℕ) (c : ℕ → ℂ) (v : ℂ) :
    Tendsto (fun s : ℝ => ∏ p ∈ (Finset.range N).subtype Nat.Prime,
        ((1 - c p * (p : ℂ) ^ (-((s : ℂ) + v)))⁻¹)⁻¹) (𝓝[>] 1)
      (𝓝 (∏ p ∈ (Finset.range N).subtype Nat.Prime, ((1 - c p * (p : ℂ) ^ (-(1 + v)))⁻¹)⁻¹)) := by
  simp only [inv_inv]
  refine tendsto_finsetProd _ fun p _ => ?_
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hc : Continuous fun s : ℝ => 1 - c p * ((p : ℕ) : ℂ) ^ (-((s : ℂ) + v)) :=
    continuous_const.sub (continuous_const.mul
      ((Complex.continuous_ofReal.add continuous_const).neg.const_cpow (Or.inl hp0)))
  have := hc.tendsto 1
  simp only [Complex.ofReal_one] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem eFac_ne_zero (N : ℕ) (c : ℕ → ℂ) (hc : ∀ p, ‖c p‖ ≤ 1) {w : ℂ} (hw : 0 < w.re) :
    ∏ p ∈ (Finset.range N).subtype Nat.Prime, ((1 - c p * (p : ℂ) ^ (-w))⁻¹)⁻¹ ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p _
  rw [inv_inv]
  exact one_sub_ne_zero_of_norm_lt (norm_mul_cpow_lt p.2 (hc p) hw)

theorem tendsto_sub_one_mul_zeta :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta s) (𝓝[>] 1) (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun h => (ne_of_gt (show (1 : ℝ) < s from hs))
      (by exact_mod_cast Set.mem_singleton_iff.mp h)
  exact riemannZeta_residue_one.comp h

theorem rankinFactor_single {S T : ParameterSystem} {p : ℕ} {a b : ℂ} (hS : S p = {a})
    (hT : T p = {b}) (s : ℂ) : rankinFactor S T p s = (1 - a * conj b * (p : ℂ) ^ (-s))⁻¹ := by
  simp [rankinFactor, hS, hT]

theorem conj_natCast_cpow (p : ℕ) (z : ℂ) : conj ((p : ℂ) ^ z) = (p : ℂ) ^ (conj z) := by
  have hx : (p : ℂ).arg ≠ Real.pi := by
    rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by simp, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg p)]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ hx, Complex.conj_natCast]

theorem isCoprime_int_of_coprime' {p m : ℕ} (h : p.Coprime m) : IsCoprime (p : ℤ) (m : ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact h)

theorem changeLevel_apply_natCast {n m : ℕ} (hm : n ∣ m) (ψ : DirichletCharacter ℂ n) {p : ℕ}
    (h : p.Coprime m) : DirichletCharacter.changeLevel hm ψ (p : ZMod m) = ψ (p : ZMod n) := by
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hm (isCoprime_int_of_coprime' h)
  simpa using this

open Classical in
theorem gl1_logPole {σ σ' : ℕ → Multiset ℂ} (hσ : σ ∈ CuspSet 1) (hσ' : σ' ∈ CuspSet 1) :
    ∀ᶠ N in atTop, LogPole σ σ' N (if AgreeAlmostAll σ σ' then 1 else 0) := by
  classical
  obtain ⟨N₁, hN₁, χ₁, t₁, h₁⟩ := cuspSet_one_dirichlet hσ
  obtain ⟨N₂, hN₂, χ₂, t₂, h₂⟩ := cuspSet_one_dirichlet hσ'
  have : NeZero N₁ := ⟨hN₁⟩
  have : NeZero N₂ := ⟨hN₂⟩
  obtain ⟨P, hP⟩ := eventually_atTop.mp (h₁.and h₂)
  have hM : N₁ * N₂ ≠ 0 := mul_ne_zero hN₁ hN₂
  have : NeZero (N₁ * N₂) := ⟨hM⟩
  have hσp : ∀ p, p.Prime → P ≤ p →
      σ p = {χ₁ (p : ZMod N₁) * (p : ℂ) ^ (-((t₁ : ℂ) * Complex.I))} :=
    fun p hp hpP => (hP p hpP).1 hp
  have hσ'p : ∀ p, p.Prime → P ≤ p →
      σ' p = {χ₂ (p : ZMod N₂) * (p : ℂ) ^ (-((t₂ : ℂ) * Complex.I))} :=
    fun p hp hpP => (hP p hpP).2 hp
  have hcopM : ∀ {p : ℕ}, p.Prime → N₁ * N₂ < p → p.Coprime (N₁ * N₂) := fun hp hpM =>
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd =>
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hd) (not_le.mpr hpM)
  have hn1 : ∀ p, p.Prime → N₁ * N₂ < p → ‖χ₁ (p : ZMod N₁)‖ = 1 := fun p hp hpM => by
    have hc := (hcopM hp hpM).coprime_dvd_right (dvd_mul_right N₁ N₂)
    rw [← ZMod.coe_unitOfCoprime p hc]
    exact χ₁.unit_norm_eq_one _
  have hn2 : ∀ p, p.Prime → N₁ * N₂ < p → ‖χ₂ (p : ZMod N₂)‖ = 1 := fun p hp hpM => by
    have hc := (hcopM hp hpM).coprime_dvd_right (dvd_mul_left N₂ N₁)
    rw [← ZMod.coe_unitOfCoprime p hc]
    exact χ₂.unit_norm_eq_one _
  by_cases hag : AgreeAlmostAll σ σ'
  · rw [ite_eq_left hag]
    obtain ⟨P', hP'⟩ := eventually_atTop.mp hag
    filter_upwards [eventually_gt_atTop (max (max P P') (N₁ * N₂))] with N hN
    have hfac : ∀ p ∈ primesFrom N, ∀ s : ℂ,
        rankinFactor σ σ' p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
      intro p hp s
      have hpM : max (max P P') (N₁ * N₂) < p := lt_of_lt_of_le hN hp.2
      have hP1 : P ≤ p := (le_max_left _ _).trans ((le_max_left _ _).trans hpM.le)
      have hP2 : P' ≤ p := (le_max_right _ _).trans ((le_max_left _ _).trans hpM.le)
      have hM' : N₁ * N₂ < p := lt_of_le_of_lt (le_max_right _ _) hpM
      have e1 := hσp p hp.1 hP1
      have e2 := (hP' p hP2 hp.1).symm.trans e1
      have ha : ‖χ₁ (p : ZMod N₁) * (p : ℂ) ^ (-((t₁ : ℂ) * Complex.I))‖ = 1 := by
        rw [norm_mul, hn1 p hp.1 hM', Complex.norm_natCast_cpow_of_pos hp.1.pos]
        simp
      rw [rankinFactor_single e1 e2, Complex.mul_conj', ha]
      simp
    set E : ℝ → ℂ := fun s => ∏ p ∈ (Finset.range N).subtype Nat.Prime,
      ((1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹)⁻¹ with hEdef
    set E1 : ℂ := ∏ p ∈ (Finset.range N).subtype Nat.Prime, ((1 - (p : ℂ) ^ (-1 : ℂ))⁻¹)⁻¹
      with hE1def
    have hE : Tendsto E (𝓝[>] 1) (𝓝 E1) := by
      simpa [hEdef, hE1def] using tendsto_eFac N (fun _ => 1) 0
    have hE0 : E1 ≠ 0 := by
      simpa [hE1def] using eFac_ne_zero N (fun _ => 1) (fun _ => by simp) (w := 1) (by simp)
    refine logPole_of_tendsto (F := fun s : ℝ => riemannZeta s * E s) (mul_ne_zero one_ne_zero hE0)
      ?_ ((tendsto_sub_one_mul_zeta.mul hE).congr fun s => by ring)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < ((s : ℂ)).re := by simpa using hs
    have e : (fun p : primesFrom N => rankinFactor σ σ' p s) =
        fun p : primesFrom N => (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ)))⁻¹ :=
      funext fun p => hfac p p.2 s
    rw [e]
    exact hasProd_primesFrom_of (f := fun p : ℕ => (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹)
      (riemannZeta_eulerProduct_hasProd hs')
      (fun p hp => inv_ne_zero (one_sub_ne_zero_of_norm_lt (by
        simpa using norm_mul_cpow_lt hp (c := 1) (by simp) (w := s)
          (by simpa using zero_lt_one.trans (show (1 : ℝ) < s from hs))))) N
  · rw [ite_eq_right hag]
    set ψ : DirichletCharacter ℂ (N₁ * N₂) :=
      DirichletCharacter.changeLevel (dvd_mul_right N₁ N₂) χ₁ *
        DirichletCharacter.changeLevel (dvd_mul_left N₂ N₁) χ₂⁻¹ with hψdef
    have hψp : ∀ p, p.Prime → N₁ * N₂ < p →
        ψ (p : ZMod (N₁ * N₂)) = χ₁ (p : ZMod N₁) * conj (χ₂ (p : ZMod N₂)) := by
      intro p hp hpM
      have hc := hcopM hp hpM
      rw [hψdef, MulChar.mul_apply, changeLevel_apply_natCast _ _ hc,
        changeLevel_apply_natCast _ _ hc, ← MulChar.star_apply']
      rfl
    have hor : ψ ≠ 1 ∨ (1 + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨hψ1, hu⟩ := hcon
      have hu0 : t₁ = t₂ := by
        have := congrArg Complex.im hu
        simp at this
        linarith
      apply hag
      filter_upwards [eventually_gt_atTop (max P (N₁ * N₂))] with p hpPM hp
      have hP1 : P ≤ p := (le_max_left _ _).trans hpPM.le
      have hM' : N₁ * N₂ < p := lt_of_le_of_lt (le_max_right _ _) hpPM
      have h1 : χ₁ (p : ZMod N₁) * conj (χ₂ (p : ZMod N₂)) = 1 := by
        rw [← hψp p hp hM', hψ1, MulChar.one_apply ((ZMod.isUnit_iff_coprime p _).mpr (hcopM hp hM'))]
      have h2 : conj (χ₂ (p : ZMod N₂)) * χ₂ (p : ZMod N₂) = 1 := by
        rw [Complex.conj_mul', hn2 p hp hM']
        simp
      have h3 : χ₁ (p : ZMod N₁) = χ₂ (p : ZMod N₂) :=
        calc χ₁ (p : ZMod N₁) = χ₁ (p : ZMod N₁) * (conj (χ₂ (p : ZMod N₂)) * χ₂ (p : ZMod N₂)) := by
              rw [h2, mul_one]
          _ = (χ₁ (p : ZMod N₁) * conj (χ₂ (p : ZMod N₂))) * χ₂ (p : ZMod N₂) := by ring
          _ = χ₂ (p : ZMod N₂) := by rw [h1, one_mul]
      rw [hσp p hp hP1, hσ'p p hp hP1, hu0, h3]
    filter_upwards [eventually_gt_atTop (max P (N₁ * N₂))] with N hN
    have hfac : ∀ p ∈ primesFrom N, ∀ s : ℂ, rankinFactor σ σ' p s =
        (1 - ψ (p : ZMod (N₁ * N₂)) * (p : ℂ) ^ (-(s + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)))⁻¹ := by
      intro p hp s
      have hpM : max P (N₁ * N₂) < p := lt_of_lt_of_le hN hp.2
      have hP1 : P ≤ p := (le_max_left _ _).trans hpM.le
      have hM' : N₁ * N₂ < p := lt_of_le_of_lt (le_max_right _ _) hpM
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      have key : χ₁ (p : ZMod N₁) * (p : ℂ) ^ (-((t₁ : ℂ) * Complex.I)) *
          conj (χ₂ (p : ZMod N₂) * (p : ℂ) ^ (-((t₂ : ℂ) * Complex.I))) * (p : ℂ) ^ (-s) =
          χ₁ (p : ZMod N₁) * conj (χ₂ (p : ZMod N₂)) *
            (p : ℂ) ^ (-(s + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)) := by
        have e3 : (p : ℂ) ^ (-(s + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)) =
            (p : ℂ) ^ (-((t₁ : ℂ) * Complex.I)) * (p : ℂ) ^ (conj (-((t₂ : ℂ) * Complex.I))) *
              (p : ℂ) ^ (-s) := by
          rw [← Complex.cpow_add _ _ hp0, ← Complex.cpow_add _ _ hp0]
          congr 1
          simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
          ring
        rw [map_mul, conj_natCast_cpow, e3]
        ring
      rw [rankinFactor_single (hσp p hp.1 hP1) (hσ'p p hp.1 hP1), key, hψp p hp.1 hM']
    set E : ℝ → ℂ := fun s => ∏ p ∈ (Finset.range N).subtype Nat.Prime,
      ((1 - ψ (p : ZMod (N₁ * N₂)) * (p : ℂ) ^ (-((s : ℂ) + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)))⁻¹)⁻¹
      with hEdef
    set E1 : ℂ := ∏ p ∈ (Finset.range N).subtype Nat.Prime,
      ((1 - ψ (p : ZMod (N₁ * N₂)) * (p : ℂ) ^ (-(1 + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)))⁻¹)⁻¹
      with hE1def
    have hE : Tendsto E (𝓝[>] 1) (𝓝 E1) :=
      tendsto_eFac N (fun p => ψ (p : ZMod (N₁ * N₂))) ((((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)
    have hE0 : E1 ≠ 0 :=
      eFac_ne_zero N (fun p => ψ (p : ZMod (N₁ * N₂))) (fun p => ψ.norm_le_one _) (by simp)
    have hsh : Tendsto (fun s : ℝ => (s : ℂ) + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I) (𝓝[>] 1)
        (𝓝 (1 + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.add continuous_const).tendsto' 1 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    have hL : Tendsto (fun s : ℝ => DirichletCharacter.LFunction ψ
        ((s : ℂ) + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)) (𝓝[>] 1)
        (𝓝 (DirichletCharacter.LFunction ψ (1 + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I))) :=
      (DirichletCharacter.differentiableAt_LFunction ψ _ hor.symm).continuousAt.tendsto.comp hsh
    refine logPole_of_tendsto (K := 0)
      (F := fun s : ℝ => DirichletCharacter.LFunction ψ
        ((s : ℂ) + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I) * E s)
      (mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ hor (by simp)) hE0)
      ?_ ((hL.mul hE).congr fun s => by ring)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hw : 1 < ((s : ℂ) + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I).re := by simpa using hs
    have e : (fun p : primesFrom N => rankinFactor σ σ' p s) =
        fun p : primesFrom N => (1 - ψ ((p : ℕ) : ZMod (N₁ * N₂)) *
          ((p : ℕ) : ℂ) ^ (-((s : ℂ) + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)))⁻¹ :=
      funext fun p => hfac p p.2 s
    rw [e]
    have hLp := ψ.LSeries_eulerProduct_hasProd hw
    rw [← DirichletCharacter.LFunction_eq_LSeries ψ hw] at hLp
    exact hasProd_primesFrom_of (f := fun p : ℕ => (1 - ψ (p : ZMod (N₁ * N₂)) *
        (p : ℂ) ^ (-((s : ℂ) + (((t₁ - t₂ : ℝ)) : ℂ) * Complex.I)))⁻¹) hLp
      (fun p hp => inv_ne_zero (one_sub_ne_zero_of_norm_lt
        (norm_mul_cpow_lt hp (ψ.norm_le_one _) (by linarith)))) N

end Selberg.Automorphic.RS
