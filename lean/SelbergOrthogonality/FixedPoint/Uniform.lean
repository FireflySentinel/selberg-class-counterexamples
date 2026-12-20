module

public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Finset

namespace Selberg

variable {d n p K J : ℕ} {C D : ℝ} {S : LocalData} {B : PowerSeries ℂ}

theorem CoeffBound.enlarge (h : CoeffBound d C p B) (hc : 0 ≤ C) (hd : C ≤ D) :
    CoeffBound d D p B := by
  intro l hl
  have hp : (1 : ℝ) ≤ 1 + Real.log p := by linarith [Real.log_natCast_nonneg p]
  have h1 : (1 : ℝ) ≤ 1 + l := by simp
  apply (h l hl).trans
  exact mul_le_mul (mul_le_mul hd (Real.rpow_le_rpow_of_exponent_le h1 hd)
    (by positivity) (hc.trans hd))
    (min_le_min (Real.rpow_le_rpow_of_exponent_le hp (mul_le_mul_of_nonneg_right hd (by positivity)))
      le_rfl) (le_min (Real.rpow_nonneg (by linarith) _) (by positivity))
    (mul_nonneg (hc.trans hd) (by positivity))

theorem InverseBound.enlarge (h : InverseBound C p B) (hc : 0 ≤ C) (hd : C ≤ D) :
    InverseBound D p B := by
  intro l hl
  have hp : (1 : ℝ) ≤ 1 + Real.log p := by linarith [Real.log_natCast_nonneg p]
  have h1 : (1 : ℝ) ≤ (1 + l) * (1 + Real.log p) := one_le_mul_of_one_le_of_one_le (by simp) hp
  exact (h l hl).trans (mul_le_mul hd (Real.rpow_le_rpow_of_exponent_le h1 hd)
    (Real.rpow_nonneg (by linarith) _) (hc.trans hd))

theorem IsLocalData.enlarge (h : IsLocalData d S C K) (hd : C ≤ D) (hj : K ≤ J) :
    IsLocalData d S D J := by
  have hc : 0 ≤ C := by
    have he := (h.boundA 1 2 Nat.prime_two).2.2.2.1 1 le_rfl
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans he)
      (Real.rpow_pos_of_pos (by have := Real.log_natCast_nonneg 2; positivity) _)
  refine ⟨h.constA,fun e p c hp hk => h.constQ e p c hp (hj.trans hk),
    fun e p hp hk => h.zero e p hp (hj.trans hk),?_,?_,
    fun e p c hp hk => h.linear e p c hp (hj.trans hk),?_⟩
  · intro e p hp
    obtain ⟨a,b,c,u,v⟩ := h.boundA e p hp
    exact ⟨a.enlarge hc hd,b.enlarge hc hd,c.enlarge hc hd,u.enlarge hc hd,v.enlarge hc hd⟩
  · intro e p c hp hk ha
    obtain ⟨a,b,c⟩ := h.boundQ e p c hp (hj.trans hk) ha
    exact ⟨a.enlarge hc hd,b.enlarge hc hd,c.enlarge hc hd⟩
  · intro e p x y hp hk hx hy l hl
    have hp' : (1 : ℝ) ≤ 1 + Real.log p := by linarith [Real.log_natCast_nonneg p]
    have ht : 0 ≤ (1 + Real.log p) ^ C := Real.rpow_nonneg (by linarith) _
    exact (h.lipschitz e p x y hp (hj.trans hk) hx hy l hl).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc ht)
        (mul_le_mul hd (Real.rpow_le_rpow_of_exponent_le hp' hd) ht (hc.trans hd)) l)
        (norm_nonneg _))

theorem simultaneous {extra : Coeff → Prop} (h : MainTheorem extra) (hd : 5 ≤ d)
    (A : Fin n → LocalData) (hA : ∀ i, ∃ C K, IsLocalData d (A i) C K) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∃ (ε : ℕ → ℤˣ) (c : Fin n → ℕ → ℂ), ∀ i,
      (∀ p : ℕ, p.Prime → L ≤ p →
        ‖c i p‖ ≤ (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) ∧
      BaseConclusion d L (localCoeff (A i) L ε (c i)) ∧
      ((∃ K, RealData (A i) K) → RealCoeff (localCoeff (A i) L ε (c i))) ∧
      extra (localCoeff (A i) L ε (c i)) := by
  classical
  choose C K hK using hA
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  have hr (i) : ∃ J, (∃ K, RealData (A i) K) → RealData (A i) J := by
    by_cases he : ∃ K, RealData (A i) K
    · exact ⟨_,fun _ => he.choose_spec⟩
    · exact ⟨0,fun hh => (he hh).elim⟩
  choose J hJ using hr
  let M := max (univ.sup K) (univ.sup J)
  have hu (i) : IsLocalData d (A i) D M := (hK i).enlarge (hD (Set.mem_range_self i))
    ((le_sup (f := K) (mem_univ i)).trans (le_max_left ..))
  obtain ⟨L₁,hL⟩ := h d hd n A D M hu
  refine ⟨L₁,fun L hl => ?_⟩
  obtain ⟨ε,c,hc⟩ := hL L hl
  refine ⟨ε,c,fun i => ?_⟩
  obtain ⟨hb,hf,hreal,hex⟩ := hc i
  refine ⟨hb,hf,fun he => hreal ?_,hex⟩
  obtain ⟨ha,hb,hq⟩ := hJ i he
  have hj : J i ≤ M := (le_sup (f := J) (mem_univ i)).trans (le_max_right ..)
  exact ⟨ha,hb,fun e p x l hp hk => hq e p x l hp (hj.trans hk)⟩

end Selberg
