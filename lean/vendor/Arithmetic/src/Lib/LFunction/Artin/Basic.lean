module

public import Lib.LFunction.Artin.Frobenius
public import Lib.Representation.Character

@[expose] public section

open IsDedekindDomain LSeries Module Complex
open scoped BigOperators

namespace NumberField

variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G L]

noncomputable def artinVonMangoldt (χ : G → ℂ) (n : ℕ) : ℂ :=
  𝔼 σ, χ σ * frobeniusVonMangoldt L σ n

noncomputable def artinLSeries (χ : G → ℂ) (s : ℂ) : ℂ := ofLogDeriv (artinVonMangoldt L χ) s

omit [Fintype G] in
theorem isBigO_frobeniusVonMangoldt (σ : G) :
    (fun n => (frobeniusVonMangoldt L σ n : ℂ)) =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  isBigO_vonMangoldt_of_le (frobeniusVonMangoldt_nonneg L σ) (frobeniusVonMangoldt_le L σ)

theorem isBigO_artinVonMangoldt (χ : G → ℂ) :
    artinVonMangoldt L χ =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  (Asymptotics.IsBigO.fun_sum fun σ _ => (isBigO_frobeniusVonMangoldt L σ).const_mul_left (χ σ))
    |>.const_mul_left _ |>.congr_left fun _ => (NNRat.smul_def ..).symm

theorem artinLSeries_inducedClassFun (H : Subgroup G) [Fintype H] (φ : H → ℂ) :
    artinLSeries L (H.inducedClassFun φ) = artinLSeries L φ :=
  congrArg ofLogDeriv <| funext fun _ =>
    H.expect_inducedClassFun_mul φ fun σ τ => by rw [frobeniusVonMangoldt_conj]

variable (K) [IsGaloisGroup G K L]

variable {K L} in
open Classical in

theorem artinVonMangoldt_eq_weightedVonMangoldt {χ : G → ℂ} (hχ : IsClassFun χ)
    {P : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 L)} (under : ∀ v, (P v).under (𝓞 K) = v)
    {φ : HeightOneSpectrum (𝓞 K) → G} (hφ : ∀ v, ActsAsPow (φ v) (Ideal.absNorm v.asIdeal) (P v)) :
    artinVonMangoldt L χ =
      weightedVonMangoldt fun v j => 𝔼 τ : (P v).asIdeal.inertia G, χ (τ * φ v ^ j) := by
  ext n
  rw [artinVonMangoldt, Fintype.expect_eq_sum_div_card, div_eq_iff (by simp), mul_comm,
    Fintype.card_eq_nat_card]
  simp only [frobeniusVonMangoldt_eq_sum K L, weightedVonMangoldt, Complex.ofReal_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨v, j, hj⟩ hx => ?_
  have hn : Ideal.absNorm v.asIdeal ^ j = n := by simpa using mem_primePowersOfNorm.1 hx
  set T := (v.finite_setOf_under_eq L).toFinset
  let I := (P v).asIdeal.inertia G
  let t := 𝔼 τ : I, χ (τ * φ v ^ j)
  have over_group (Q) (hQ : Q ∈ T) :
      ∑ σ with ActsAsPow σ n Q, χ σ = Q.asIdeal.ramificationIdx (𝓞 K) * t := by
    obtain ⟨g, rfl⟩ : ∃ g : G, g • P v = Q :=
      exists_smul_eq_of_under_eq (K := K) ((under v).trans (.symm (by simpa [T] using hQ)))
    have card_eq : Nat.card I = (g • P v).asIdeal.ramificationIdx (𝓞 K) := by
      rw [(P v).card_inertia K G, asIdeal_smul, Ideal.ramificationIdx_smul]
    let e : G ≃ G := (Equiv.mulRight (φ v ^ j)).trans (MulAut.conj g).toEquiv
    have acts_iff (τ : G) : ActsAsPow (e τ) n (g • P v) ↔ τ ∈ I :=
      actsAsPow_conj_iff.trans (hn ▸ ((hφ v).pow j).mul_iff_mem_inertia)
    calc ∑ σ with ActsAsPow σ n (g • P v), χ σ
      _ = ∑ τ with τ ∈ I, χ (τ * φ v ^ j) :=
          (Finset.sum_equiv e (by simp [acts_iff]) fun τ _ => (hχ _ g).symm).symm
      _ = ∑ τ : I, χ (τ * φ v ^ j) := Finset.sum_subtype _ (by simp) _
      _ = _ := by rw [← Fintype.card_mul_expect, Fintype.card_eq_nat_card, card_eq]
  calc ∑ σ, ∑ Q ∈ T with ActsAsPow σ n Q, χ σ * Q.logNorm
    _ = ∑ Q ∈ T, (∑ σ with ActsAsPow σ n Q, χ σ) * Q.logNorm := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm' (by simp [and_comm])
    _ = t * (∑ Q ∈ T, Q.asIdeal.ramificationIdx (𝓞 K) * Q.logNorm : ℝ) := by
      push_cast [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ => by rw [over_group Q hQ, mul_assoc, mul_left_comm]
    _ = Nat.card G * (t * v.logNorm) := by
      push_cast [T, sum_ramificationIdx_mul_logNorm, IsGaloisGroup.card_eq_finrank G K L]
      ring

theorem artinVonMangoldt_one :
    artinVonMangoldt L (fun _ : G => 1) = fun n => (vonMangoldt K n : ℂ) := by
  classical
  choose P under using under_surjective (K := K) L
  choose φ hφ using fun v => exists_actsAsPow G (under v)
  simpa [weightedVonMangoldt_one] using
    artinVonMangoldt_eq_weightedVonMangoldt (χ := fun _ => 1) (fun _ _ => rfl) under hφ

theorem artinLSeries_one {s : ℂ} (hs : 1 < s.re) :
    artinLSeries L (fun _ : G => 1) s = dedekindZeta K s := by
  rw [artinLSeries, artinVonMangoldt_one K, dedekindZeta_eq_ofLogDeriv_vonMangoldt K hs]

variable {K L}

end NumberField
