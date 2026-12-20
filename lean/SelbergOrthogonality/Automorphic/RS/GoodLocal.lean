module

public import SelbergOrthogonality.Automorphic.JPSS.Factor
public import SelbergOrthogonality.Automorphic.RS.Unram
public import SelbergOrthogonality.Automorphic.Mult.Tail

@[expose] public section

noncomputable section

open Finset MvPolynomial IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp
open scoped ComplexConjugate ENNReal

namespace Selberg.Automorphic.RS

variable {n : ℕ}

def natZ (l : Fin n → ℕ) : Fin n → ℤ := fun i => (l i : ℤ)

theorem natZ_zero : natZ (0 : Fin n → ℕ) = 0 := funext fun i => by simp [natZ]

def partZ (μ : PartIdx n) : Fin n → ℤ := natZ μ.2.1

theorem partZ_injective : Function.Injective (partZ (n := n)) := by
  rintro ⟨D, l, hl⟩ ⟨D', l', hl'⟩ h
  have hll : l = l' := funext fun i => by
    have := congrFun h i
    simpa [partZ, natZ] using this
  subst hll
  have hD : D = D' := by
    rw [← (mem_piAntidiag.mp (mem_filter.mp hl).1).1, ← (mem_piAntidiag.mp (mem_filter.mp hl').1).1]
  subst hD
  rfl

theorem mem_range_partZ {t : Fin n → ℤ} (ht : Antitone t) (h0 : ∀ i, 0 ≤ t i) :
    t ∈ Set.range (partZ (n := n)) := by
  refine ⟨⟨∑ i, (t i).toNat, ⟨fun i => (t i).toNat, ?_⟩⟩, ?_⟩
  · rw [mem_filter, mem_piAntidiag]
    exact ⟨⟨rfl, fun _ _ => mem_univ _⟩, fun i j hij => Int.toNat_le_toNat (ht hij)⟩
  · funext i
    simp [partZ, natZ, Int.toNat_of_nonneg (h0 i)]

theorem zero_off_range {M : Type*} [Zero M] {f : (Fin n → ℤ) → M}
    (h1 : ∀ t, ¬ Antitone t → f t = 0)
    (h2 : ∀ t : Fin n → ℤ, Antitone t → (∃ i, t i < 0) → f t = 0) :
    ∀ t ∉ Set.range (partZ (n := n)), f t = 0 := by
  intro t ht
  by_cases ha : Antitone t
  · refine h2 t ha ?_
    by_contra hcon
    push Not at hcon
    exact ht (mem_range_partZ ha hcon)
  · exact h1 t ha

theorem good_local (S : ParameterSystem) {p : ℕ} (hp : 0 < p) {β : Fin n → ℂ}
    (hS : S p = univ.val.map β) {σ : ℝ} (W : (Fin n → ℤ) → ℂ)
    (hW : ∀ l : Fin n → ℕ, Antitone l →
      W (natZ l) = ((√(p : ℝ) : ℝ) : ℂ) ^ (-cw l) * aeval β (schur l) * W 0)
    (hW0 : ∀ t, ¬ Antitone t → W t = 0) (c : (Fin n → ℤ) → ℝ≥0∞)
    (hc : ∀ l : Fin n → ℕ, Antitone l →
      c (natZ l) = ENNReal.ofReal (√(p : ℝ) ^ (2 * cw l) * ((p : ℝ) ^ (-σ)) ^ (∑ i, l i)))
    (hc0 : ∀ t : Fin n → ℤ, Antitone t → (∃ i, t i < 0) → c t = 0)
    (hβ : ∀ i, ‖β i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1) :
    ∑' t, c t * ‖W t‖ₑ ^ 2 = ‖W 0‖ₑ ^ 2 * ‖rankinFactor S S p σ‖ₑ := by
  set x : ℝ := (p : ℝ) ^ (-σ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hq : (0 : ℝ) < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  set a : PartIdx n → ℝ := fun μ => ‖aeval β (schur μ.2.1)‖ ^ 2 * x ^ μ.1 with ha
  have hH := hasSum_schur_sq β hx0 hβ
  have hsa : Summable a := Complex.summable_ofReal.mp hH.summable
  have ha0 : ∀ μ, 0 ≤ a μ := fun μ => by positivity
  rw [← partZ_injective.tsum_eq (Function.support_subset_iff'.mpr (zero_off_range
    (fun t ht => by rw [hW0 t ht]; simp) (fun t ht hn => by rw [hc0 t ht hn, zero_mul])))]
  have hterm : ∀ μ : PartIdx n, c (partZ μ) * ‖W (partZ μ)‖ₑ ^ 2 =
      ‖W 0‖ₑ ^ 2 * ENNReal.ofReal (a μ) := by
    rintro ⟨D, l, hl⟩
    have hla : Antitone l := (mem_filter.mp hl).2
    have hD : ∑ i, l i = D := (mem_piAntidiag.mp (mem_filter.mp hl).1).1
    show c (natZ l) * ‖W (natZ l)‖ₑ ^ 2 = ‖W 0‖ₑ ^ 2 * ENNReal.ofReal (a ⟨D, l, hl⟩)
    rw [hc l hla, hW l hla, hD, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    simp only [ha]
    have e : √(p : ℝ) ^ (2 * cw l) * (√(p : ℝ) ^ (-cw l)) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq.ne']
      ring_nf
      exact zpow_zero _
    linear_combination (x ^ D * ‖aeval β (schur l)‖ ^ 2 * ‖W 0‖ ^ 2) * e
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg ha0 hsa]
  congr 1
  have hv : ((∑' μ, a μ : ℝ) : ℂ) = (pairProd (univ.val.map β) x)⁻¹ := by
    rw [Complex.ofReal_tsum]
    exact hH.tsum_eq
  have hR : rankinFactor S S p σ = (pairProd (univ.val.map β) x)⁻¹ := by
    rw [rankinFactor_eq_inv, hx, Complex.ofReal_cpow (Nat.cast_nonneg p)]
    unfold localDet pairProd
    rw [hS]
    push_cast
    rfl
  rw [hR, ← hv, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg ha0)]

theorem good_local_pair (S T : ParameterSystem) {p : ℕ} (hp : 0 < p) {β β' : Fin n → ℂ}
    (hS : S p = univ.val.map β) (hT : T p = univ.val.map β') {σ : ℝ} (W W' : (Fin n → ℤ) → ℂ)
    (hW : ∀ l : Fin n → ℕ, Antitone l →
      W (natZ l) = ((√(p : ℝ) : ℝ) : ℂ) ^ (-cw l) * aeval β (schur l) * W 0)
    (hW0 : ∀ t, ¬ Antitone t → W t = 0)
    (hW' : ∀ l : Fin n → ℕ, Antitone l →
      W' (natZ l) = ((√(p : ℝ) : ℝ) : ℂ) ^ (-cw l) * aeval β' (schur l) * W' 0)
    (c : (Fin n → ℤ) → ℝ)
    (hc : ∀ l : Fin n → ℕ, Antitone l →
      c (natZ l) = √(p : ℝ) ^ (2 * cw l) * ((p : ℝ) ^ (-σ)) ^ (∑ i, l i))
    (hc0 : ∀ t : Fin n → ℤ, Antitone t → (∃ i, t i < 0) → c t = 0)
    (hβ : ∀ i, ‖β i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1) (hβ' : ∀ i, ‖β' i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1) :
    Summable (fun t => ‖(c t : ℂ) * (W t * conj (W' t))‖) ∧
      HasSum (fun t => (c t : ℂ) * (W t * conj (W' t))) (W 0 * conj (W' 0) * rankinFactor S T p σ) := by
  set x : ℝ := (p : ℝ) ^ (-σ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hq : (0 : ℝ) < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have hq0 : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set f : (Fin n → ℤ) → ℂ := fun t => (c t : ℂ) * (W t * conj (W' t)) with hf
  have hz : ∀ t ∉ Set.range (partZ (n := n)), f t = 0 :=
    zero_off_range (fun t ht => by simp [hf, hW0 t ht]) (fun t ht hn => by simp [hf, hc0 t ht hn])
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hb : ∀ i, ‖β i‖ ^ 2 * ‖(x : ℂ)‖ < 1 := fun i => by rw [hxn]; exact hβ i
  have hb' : ∀ i, ‖β' i‖ ^ 2 * ‖(x : ℂ)‖ < 1 := fun i => by rw [hxn]; exact hβ' i
  have hcomp : ∀ μ : PartIdx n, f (partZ μ) = W (natZ μ.2.1) * conj (W' (natZ μ.2.1)) *
      ((√(p : ℝ) : ℝ) : ℂ) ^ (2 * cw μ.2.1) * (x : ℂ) ^ μ.1 := by
    rintro ⟨D, l, hl⟩
    have hla : Antitone l := (mem_filter.mp hl).2
    have hD : ∑ i, l i = D := (mem_piAntidiag.mp (mem_filter.mp hl).1).1
    show (c (natZ l) : ℂ) * (W (natZ l) * conj (W' (natZ l))) = _
    rw [hc l hla, hD]
    push_cast
    ring
  have hAB : ∀ μ : PartIdx n, f (partZ μ) = (aeval β (schur μ.2.1) * W 0) *
      conj (aeval β' (schur μ.2.1) * W' 0) * ((x ^ μ.1 : ℝ) : ℂ) := by
    intro μ
    obtain ⟨D, l, hl⟩ := μ
    have hla : Antitone l := (mem_filter.mp hl).2
    rw [hcomp]
    dsimp only
    rw [hW l hla, hW' l hla]
    simp only [map_mul, map_zpow₀, Complex.conj_ofReal]
    have e : ((√(p : ℝ) : ℝ) : ℂ) ^ (-cw l) * ((√(p : ℝ) : ℝ) : ℂ) ^ (-cw l) *
        ((√(p : ℝ) : ℝ) : ℂ) ^ (2 * cw l) = 1 := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
      ring_nf
      exact zpow_zero _
    push_cast
    linear_combination (aeval β (schur l) * W 0 * conj (aeval β' (schur l)) * conj (W' 0) *
      (x : ℂ) ^ D) * e
  have hsn : Summable (fun μ : PartIdx n => ‖f (partZ μ)‖) := by
    have h1 := (summable_schur_sq β hx0 hβ).mul_left (‖W 0‖ ^ 2 / 2)
    have h2 := (summable_schur_sq β' hx0 hβ').mul_left (‖W' 0‖ ^ 2 / 2)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun μ => ?_) (h1.add h2)
    rw [hAB]
    refine (norm_mul_mul_le _ _ _ (by positivity)).trans (le_of_eq ?_)
    rw [Complex.norm_conj, norm_mul, norm_mul]
    ring
  have hu := unram_local_sum (√(p : ℝ)) hq β β' (fun l => W (natZ l)) (fun l => W' (natZ l))
    (fun l hl => by simp only [hW l hl, natZ_zero]) (fun l hl => by simp only [hW' l hl, natZ_zero])
    (x : ℂ) hb hb'
  have hval : W 0 * conj (W' 0) * (∏ q : Fin n × Fin n, (1 - β q.1 * conj (β' q.2) * (x : ℂ)))⁻¹ =
      W 0 * conj (W' 0) * rankinFactor S T p σ := by
    rw [JPSS.rankinFactor_eq (m := n) (k := 0) S T (fun _ => β) (fun _ => β') hS hT, hx,
      Complex.ofReal_cpow (Nat.cast_nonneg p)]
    push_cast
    rfl
  refine ⟨(partZ_injective.summable_iff fun t ht => by show ‖f t‖ = 0; rw [hz t ht, norm_zero]).mp hsn,
    (partZ_injective.hasSum_iff hz).mp ?_⟩
  rw [← hval]
  convert hu using 1
  · funext μ
    exact hcomp μ
  · rw [natZ_zero]

theorem adD_single (v : Place) (lam : Place → Fin n → ℤ) :
    adD {v} lam = liftGL v (ofP v (pD (lam v))) :=
  Finset.noncommProd_singleton _ _

theorem whit_single {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {v : Place} {β : Fin n → ℂ}
    (hE : ExactAt φ (pr v) β) (y : GL (Fin n) ℝ) {g : GL (Fin n) FiniteAdeles}
    (hg : localComponent v g = 1) :
    (∀ l : Fin n → ℕ, Antitone l → whit φ (y, g * adD {v} fun _ => natZ l) =
      ((√(pr v : ℝ) : ℝ) : ℂ) ^ (-cw l) * aeval β (schur l) * whit φ (y, g * adD {v} fun _ => 0)) ∧
    ∀ t, ¬ Antitone t → whit φ (y, g * adD {v} fun _ => t) = 0 := by
  have h1 : adD {v} (fun _ => (0 : Fin n → ℤ)) = 1 := by
    rw [adD_single, pD_zero, map_one, map_one]
  refine ⟨fun l hl => ?_, fun t ht => ?_⟩
  · have h := whit_adD hφ (fun _ => β) {v} (fun w hw => by rw [mem_singleton.mp hw]; exact hE)
      (fun _ => l) (fun _ _ => hl) y g (fun w hw => by rw [mem_singleton.mp hw]; exact hg)
    rw [prod_singleton] at h
    rw [h1, mul_one]
    exact h
  · exact whit_adD_eq_zero hφ {v} (fun _ => t) (mem_singleton_self v)
      (hE v (asIdeal_eq_span_pr v)).1 ht y g hg

end Selberg.Automorphic.RS
