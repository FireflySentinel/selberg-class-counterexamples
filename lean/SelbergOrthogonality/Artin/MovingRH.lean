module

public import SelbergOrthogonality.Artin.MovingInst
public import SelbergOrthogonality.Artin.Finish
public import SelbergOrthogonality.Artin.HeckeBridge
public import SelbergOrthogonality.Automorphic.LocalRep
public import SelbergOrthogonality.TwistPrimitive.SmallOf
public import SelbergOrthogonality.Artin.TrivZero
public import SelbergOrthogonality.DegreeGapTwo
public import SelbergOrthogonality.DegreeOne.AvoidInst

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Reflection.Data

theorem params {m : ℝ} (hm : 0 < m) :
    ∃ δ Cφ κ₀ ε₀ r : ℝ, 0 < δ ∧ δ ≤ m / 6 ∧
      (∀ x, |Artin.Profile.ph m δ x| ≤ Cφ / (1 + x ^ 2)) ∧ 0 < κ₀ ∧ κ₀ ≤ m / 4 ∧
      (∀ (Y : Set (Nat.Primes → ℝ)) (γ : (Nat.Primes → ℝ) → ℤ → ℝ)
        (Φ Φ' : (Nat.Primes → ℝ) → ℝ → ℝ) (c₀ κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        (∀ y ∈ Y, ∀ t, HasDerivAt (Φ y) (Φ' y t) t) →
        (∀ y ∈ Y, ∀ n : ℤ, Φ y (γ y n) = c₀ + n * Real.pi) →
        (∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
          (m / 2 - κ) * Real.log T ≤ Φ' y t ∧ Φ' y t ≤ (m / 2 + κ) * Real.log T) →
        ∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ a : ℤ, γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
          ∀ x, |x - γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
            (∀ n ∈ J, γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
            ∑ n ∈ J, |Artin.Profile.ph m δ ((γ y n - x) * Real.log T) -
              ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ ε₀) ∧
      ε₀ * (8 * (Selberg.Explicit.Lam 0 + 1)) ≤ 1 ∧
      0 < r ∧ r ≤ 1 / 100 ∧ r < κ₀ ∧ 2 * r < δ := by
  have hL := Selberg.Explicit.Lam_nonneg 0
  have hε : 0 < 1 / (8 * (Selberg.Explicit.Lam 0 + 1)) := by positivity
  obtain ⟨δ, hδ, hδm, Cφ, hCφ, κ₀, hκ₀, hκ₀m, htwo⟩ := Artin.Profile.two_field.{0} hm hε
  have hmin : 0 < min (1 / 100) (min κ₀ (δ / 2)) := lt_min (by norm_num) (lt_min hκ₀ (by linarith))
  have h1 := min_le_left (1 / 100 : ℝ) (min κ₀ (δ / 2))
  have h2 := min_le_right (1 / 100 : ℝ) (min κ₀ (δ / 2))
  have h3 := min_le_left κ₀ (δ / 2)
  have h4 := min_le_right κ₀ (δ / 2)
  refine ⟨δ, Cφ, κ₀, _, min (1 / 100) (min κ₀ (δ / 2)) / 2, hδ, hδm, hCφ, hκ₀, hκ₀m,
    fun Y γ Φ Φ' c₀ κ => htwo Y γ Φ Φ' c₀ κ, ?_, by linarith, by linarith, by linarith,
    by linarith⟩
  rw [div_mul_cancel₀ _ (by positivity)]

theorem arch_line {ι : Type*} {X : Chars ι} {par : ι → Bool} {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {P : Params} {Y : Chars ι} {Γ : GammaData P Y}
    (hG : ∀ i s, Γ.G i s = PowerRH.archG X par (archTwists d L) i s) (i : ι) :
    ∃ K₀ : ℝ, ∀ t, (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re ≤
        (d : ℝ) / 2 * Real.log (2 + |t|) + K₀ ∧
      (d : ℝ) / 2 * Real.log (2 + |t|) - K₀ ≤
        (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re := by
  refine ⟨max ((d : ℝ) / 2 * Real.log (X.q i) + ((archTwists d L).map Artin.bcst).sum)
    (Real.log 2 + PowerRH.C0 * d), fun t => ?_⟩
  have h := Artin.archG_line' (Artin.adm_archTwists d L) (Artin.big_archTwists hd L)
    (L := (L : ℝ)) (by exact_mod_cast hL) (by exact_mod_cast Artin.le_weightK d L) hG i t
  rw [Automorphic.archTwists_dim] at h
  have := le_max_left ((d : ℝ) / 2 * Real.log (X.q i) + ((archTwists d L).map Artin.bcst).sum)
    (Real.log 2 + PowerRH.C0 * d)
  have := le_max_right ((d : ℝ) / 2 * Real.log (X.q i) + ((archTwists d L).map Artin.bcst).sum)
    (Real.log 2 + PowerRH.C0 * d)
  constructor <;> linarith [h.1, h.2]

theorem one_rvm : ∃ C₀ T₁ : ℝ, ∀ t₀ U : ℝ, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
    zerosIn (fun _ : ℂ => (1 : ℂ)) t₀ U ≤
      0 / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀) :=
  ⟨0, 0, fun _ _ _ _ _ => by simp [zerosIn]⟩

theorem one_count : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    zerosIn (fun _ : ℂ => (1 : ℂ)) (-t) (2 * t) ≤ C * t * Real.log (2 + t) :=
  ⟨0, fun _ _ => by simp [zerosIn]⟩

theorem one_summ : Summable fun ρ : {ρ : ℂ // (fun _ : ℂ => (1 : ℂ)) ρ = 0} =>
    (analyticOrderNatAt (fun _ : ℂ => (1 : ℂ)) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 := by
  have : IsEmpty {ρ : ℂ // (fun _ : ℂ => (1 : ℂ)) ρ = 0} := ⟨fun ρ => one_ne_zero ρ.2⟩
  exact summable_empty

variable {ι : Type} [DecidableEq ι] {A : Data ι}

theorem rh_moving (hS : A.Small) (hκ : 0 < A.κ) {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {X : Chars ι} {par : ι → Bool}
    (hG : ∀ i s, A.Γ.G i s = PowerRH.archG X par (archTwists d L) i s)
    (hℓ : ∀ i t, A.Γ.ℓ i t = Real.log (A.X.q i * (L + |t|))) {r CE : ℝ} (hr : A.P.r = r)
    (hθ : A.P.θ = 7 / 30)
    (hE : ∀ i t, A.Γ.E i t ≤ CE * (2 + |t|) ^ (-(((d : ℝ) - 2 * r) * (7 / 30))))
    {δ Cφ κ₀ ε₀ : ℝ} (hδ : 0 < δ) (hδm : δ ≤ d / 6)
    (hCφ : ∀ x, |Artin.Profile.ph d δ x| ≤ Cφ / (1 + x ^ 2)) (hκ₀ : 0 < κ₀) (hκ₀m : κ₀ ≤ d / 4)
    (htwo : ∀ (Y : Set (Nat.Primes → ℝ)) (γ : (Nat.Primes → ℝ) → ℤ → ℝ)
      (Φ Φ' : (Nat.Primes → ℝ) → ℝ → ℝ) (c₀ κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      (∀ y ∈ Y, ∀ t, HasDerivAt (Φ y) (Φ' y t) t) →
      (∀ y ∈ Y, ∀ n : ℤ, Φ y (γ y n) = c₀ + n * Real.pi) →
      (∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
        ((d : ℝ) / 2 - κ) * Real.log T ≤ Φ' y t ∧ Φ' y t ≤ ((d : ℝ) / 2 + κ) * Real.log T) →
      ∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ a : ℤ, γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
        ∀ x, |x - γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
          (∀ n ∈ J, γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
          ∑ n ∈ J, |Artin.Profile.ph d δ ((γ y n - x) * Real.log T) -
            ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ ε₀)
    (hε₀ : ε₀ * (8 * (Selberg.Explicit.Lam 0 + 1)) ≤ 1) (hrκ : r < κ₀) (hrδ : 2 * r < δ)
    (i : ι) (χ : PrimChar) (Fc : (ℕ → ℝ) → Coeff)
    (hmov : ∀ y, Artin.MovAt d L χ (Fc (Artin.famτ _ (fixY hS hκ.le le_rfl y))) (fun _ => 1)
      ((A.solY hS hκ.le le_rfl y).Lam i)) :
    ∃ H : Explicit.Moving Nat.Primes, ∀ y ∈ Explicit.cube Nat.Primes,
      H.F y = twist (Fc (Artin.famτ _ (fixY hS hκ.le le_rfl y))) χ := by
  obtain ⟨K₀, hK₀⟩ := arch_line hd hL hG i
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  exact moving_main hS hκ i d L χ Fc (fun _ => 1) (differentiable_const _) hmov 0
    ⟨0, one_ne_zero⟩ (fun _ h => absurd h one_ne_zero) one_rvm one_count one_summ
    (small_one _ _) (by positivity) hδ hδm hCφ hκ₀ hκ₀m htwo hε₀ (hr ▸ hrκ) (hr ▸ hrδ)
    (fun t => Artin.ℓ_line hL' hℓ i t) (fun t => (hK₀ t).1) (fun t => (hK₀ t).2)
    (fun t => by rw [hr, hθ]; exact hE i t)

open Classical in
theorem artin_moving {A : Data PrimChar} (hS : A.Small) (hκ : 0 < A.κ) {d L : ℕ} (hd : 11 ≤ d)
    (hL : 1 ≤ L) (hG : ∀ i s, A.Γ.G i s = Artin.artG d L i s)
    (hℓ : ∀ i t, A.Γ.ℓ i t = Real.log (A.X.q i * (L + |t|))) {r CE : ℝ} (hr : A.P.r = r)
    (hθ : A.P.θ = 7 / 30)
    (hE : ∀ i t, A.Γ.E i t ≤ CE * (2 + |t|) ^ (-(((d : ℝ) - 2 - 2 * r) * (7 / 30))))
    {δ Cφ κ₀ ε₀ : ℝ} (hδ : 0 < δ) (hδm : δ ≤ ((d : ℝ) - 2) / 6)
    (hCφ : ∀ x, |Artin.Profile.ph ((d : ℝ) - 2) δ x| ≤ Cφ / (1 + x ^ 2)) (hκ₀ : 0 < κ₀)
    (hκ₀m : κ₀ ≤ ((d : ℝ) - 2) / 4)
    (htwo : ∀ (Y : Set (Nat.Primes → ℝ)) (γ : (Nat.Primes → ℝ) → ℤ → ℝ)
      (Φ Φ' : (Nat.Primes → ℝ) → ℝ → ℝ) (c₀ κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      (∀ y ∈ Y, ∀ t, HasDerivAt (Φ y) (Φ' y t) t) →
      (∀ y ∈ Y, ∀ n : ℤ, Φ y (γ y n) = c₀ + n * Real.pi) →
      (∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
        (((d : ℝ) - 2) / 2 - κ) * Real.log T ≤ Φ' y t ∧
          Φ' y t ≤ (((d : ℝ) - 2) / 2 + κ) * Real.log T) →
      ∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ a : ℤ, γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
        ∀ x, |x - γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
          (∀ n ∈ J, γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
          ∑ n ∈ J, |Artin.Profile.ph ((d : ℝ) - 2) δ ((γ y n - x) * Real.log T) -
            ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ ε₀)
    (hε₀ : ε₀ * (8 * (Selberg.Explicit.Lam 0 + 1)) ≤ 1) (hrκ : r < κ₀) (hrδ : 2 * r < δ)
    (χ : PrimChar) (Fc : (ℕ → ℝ) → Coeff) (Mf : ℂ → ℂ) (hMd : Differentiable ℂ Mf)
    (hMline : ∀ s, Mf s = 0 → s.re = 1 / 2)
    (hmov : ∀ y, Artin.MovAt d L χ (Fc (Artin.famτ _ (fixY hS hκ.le le_rfl y))) Mf
      ((A.solY hS hκ.le le_rfl y).Lam χ))
    (degM : ℝ)
    (hrvm : ∃ C₀ T₁ : ℝ, ∀ t₀ U : ℝ, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
      zerosIn Mf t₀ U ≤ degM / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀))
    (hcount : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → zerosIn Mf (-t) (2 * t) ≤ C * t * Real.log (2 + t))
    (hsumm : Summable fun ρ : {ρ : ℂ // Mf ρ = 0} =>
      (analyticOrderNatAt Mf ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hsmall : ∀ᵐ y ∂(Measure.infinitePi fun _ : Nat.Primes => Selberg.unif),
      y ∈ Explicit.cube Nat.Primes →
      ∀ (b c : Coeff) (Ab Ac : Archimedean) (mb mc : ℕ) (gb gc : ℂ → ℂ),
        SelbergClass b → SelbergClass c → Continuation b Ab mb gb → Continuation c Ac mc gc →
        twist (Fc (Artin.famτ _ (fixY hS hκ.le le_rfl y))) χ = b * c → b ≠ 1 → c ≠ 1 →
        Ab.degree ≤ degM →
        ∃ W₀ : ℝ, ∀ W, W₀ ≤ W → ∃ n : ℤ,
          analyticOrderNatAt Mf
              (((1 / 2 : ℝ) : ℂ) + ((A.solY hS hκ.le le_rfl y).zeroOrd χ n : ℂ) * I) <
            analyticOrderNatAt gb
              (((1 / 2 : ℝ) : ℂ) + ((A.solY hS hκ.le le_rfl y).zeroOrd χ n : ℂ) * I) ∧
          |(A.solY hS hκ.le le_rfl y).zeroOrd χ n - W ^ 4| ≤ W ^ 2 / 4) :
    ∃ H : Explicit.Moving Nat.Primes, ∀ y ∈ Explicit.cube Nat.Primes,
      H.F y = twist (Fc (Artin.famτ _ (fixY hS hκ.le le_rfl y))) χ := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd' : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hMne : ∃ c, Mf c ≠ 0 := ⟨2, fun h => by have := hMline 2 h; norm_num at this⟩
  have hup := fun t => (Artin.artG_line (by omega) hL hG χ t).1
  have hlow := fun t => (Artin.artG_line (by omega) hL hG χ t).2
  set K₀ := max ((d : ℝ) / 2 * Real.log (charsP.q χ) + Artin.CartU d L)
    (Real.log 2 + Artin.Cart d)
  have k1 := le_max_left ((d : ℝ) / 2 * Real.log (charsP.q χ) + Artin.CartU d L)
    (Real.log 2 + Artin.Cart d)
  have k2 := le_max_right ((d : ℝ) / 2 * Real.log (charsP.q χ) + Artin.CartU d L)
    (Real.log 2 + Artin.Cart d)
  exact moving_main hS hκ χ d L χ Fc Mf hMd hmov degM hMne hMline hrvm hcount hsumm hsmall
    (K₀ := K₀) (by linarith) hδ hδm hCφ hκ₀ hκ₀m htwo hε₀ (hr ▸ hrκ) (hr ▸ hrδ)
    (fun t => Artin.ℓ_line hL' hℓ χ t) (fun t => by linarith [hup t]) (fun t => by linarith [hlow t])
    (fun t => by rw [hr, hθ]; exact hE χ t)

open Classical in
theorem artin_avoid {A : Data PrimChar} (hS : A.Small) (hκ : 0 < A.κ) {d L : ℕ} (hd : 11 ≤ d)
    (hL : 1 ≤ L) (hG : ∀ i s, A.Γ.G i s = Artin.artG d L i s)
    (hℓ : ∀ i t, A.Γ.ℓ i t = Real.log (A.X.q i * (L + |t|))) {r CE : ℝ} (hr : A.P.r = r)
    (hθ : A.P.θ = 7 / 30)
    (hE : ∀ i t, A.Γ.E i t ≤ CE * (2 + |t|) ^ (-(((d : ℝ) - 2 - 2 * r) * (7 / 30))))
    {δ κ₀ ε₀ : ℝ} (hδ : 0 < δ) (hδm : δ ≤ ((d : ℝ) - 2) / 6) (hκ₀ : 0 < κ₀)
    (htwo : ∀ (Y : Set (Nat.Primes → ℝ)) (γ : (Nat.Primes → ℝ) → ℤ → ℝ)
      (Φ Φ' : (Nat.Primes → ℝ) → ℝ → ℝ) (c₀ κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      (∀ y ∈ Y, ∀ t, HasDerivAt (Φ y) (Φ' y t) t) →
      (∀ y ∈ Y, ∀ n : ℤ, Φ y (γ y n) = c₀ + n * Real.pi) →
      (∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
        (((d : ℝ) - 2) / 2 - κ) * Real.log T ≤ Φ' y t ∧
          Φ' y t ≤ (((d : ℝ) - 2) / 2 + κ) * Real.log T) →
      ∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ a : ℤ, γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
        ∀ x, |x - γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
          (∀ n ∈ J, γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
          ∑ n ∈ J, |Artin.Profile.ph ((d : ℝ) - 2) δ ((γ y n - x) * Real.log T) -
            ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ ε₀)
    (hε₀ : ε₀ * (8 * (Selberg.Explicit.Lam 0 + 1)) ≤ 1) (hrκ : r < κ₀) (hrδ : 2 * r < δ)
    (χ : PrimChar) :
    ∀ Z : Set ℝ, Z.Countable → ∃ R : ℝ,
      ∀ᵐ y ∂(Measure.infinitePi fun _ : Nat.Primes => Selberg.unif),
        y ∈ Explicit.cube Nat.Primes → ∀ n, R < (A.solY hS hκ.le le_rfl y).zeroOrd χ n →
          (A.solY hS hκ.le le_rfl y).zeroOrd χ n ∉ Z := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd' : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hup := fun t => (Artin.artG_line (by omega) hL hG χ t).1
  have hlow := fun t => (Artin.artG_line (by omega) hL hG χ t).2
  set K₀ := max ((d : ℝ) / 2 * Real.log (charsP.q χ) + Artin.CartU d L)
    (Real.log 2 + Artin.Cart d)
  have k1 := le_max_left ((d : ℝ) / 2 * Real.log (charsP.q χ) + Artin.CartU d L)
    (Real.log 2 + Artin.Cart d)
  have k2 := le_max_right ((d : ℝ) / 2 * Real.log (charsP.q χ) + Artin.CartU d L)
    (Real.log 2 + Artin.Cart d)
  exact avoid_main hS hκ χ (K₀ := K₀) (by linarith) hδ hδm hκ₀ htwo hε₀ (hr ▸ hrκ) (hr ▸ hrδ)
    (fun t => Artin.ℓ_line hL' hℓ χ t) (fun t => by linarith [hup t]) (fun t => by linarith [hlow t])
    (fun t => by rw [hr, hθ]; exact hE χ t)

end Selberg.Reflection.Data

namespace Selberg.Artin

open Reflection Reflection.Data

open Classical in
theorem rh_h9 : ∀ d (hd : 9 ≤ d), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ : ℕ → ℝ,
    RHData d L (fun _ => True) ((rhTypes d (by omega)).Fc τ) ((rhTypes d (by omega)).alp τ) ∧
      ∀ χ : PrimChar, PrimitiveFunction (twist ((rhTypes d (by omega)).Fc τ) χ) := by
  intro d hd
  obtain ⟨δ, Cφ, κ₀, ε₀, r, hδ, hδm, hCφ, hκ₀, hκ₀m, htwo, hε₀, hr0, hr1, hrκ, hrδ⟩ :=
    params (m := d) (by exact_mod_cast (show 0 < d by omega))
  obtain ⟨L₀, hL⟩ := rh_setup hd hr0 hr1
  refine ⟨L₀, fun L hL' => ?_⟩
  obtain ⟨hL1, A, hS, hAr, hAθ, hAκ, -, -, hG, hℓ, ⟨CE, hE⟩, hfix⟩ := hL L hL'
  have hκ : 0 < A.κ := by rw [hAκ]; norm_num
  have hM := fun χ : PrimChar => rh_moving hS hκ (by omega) hL1 hG hℓ hAr hAθ hE hδ hδm hCφ hκ₀
    hκ₀m htwo hε₀ hrκ hrδ χ χ (rhTypes d (by omega)).Fc
    (fun y => (hfix _ _ (fixY hS hκ.le le_rfl y)).2 χ)
  obtain ⟨a, hgood, hP⟩ := exists_primitive (fun y => famτ _ (fixY hS hκ.le le_rfl y))
    (fun τ => RHData d L (fun _ => True) ((rhTypes d (by omega)).Fc τ)
      ((rhTypes d (by omega)).alp τ))
    (fun y _ => (hfix _ _ (fixY hS hκ.le le_rfl y)).1) (rhTypes d (by omega)).Fc
    (fun _ => True) (fun _ _ => True) (fun _ _ => ae_of_all _ fun _ => trivial)
    (fun χ _ => (hM χ).choose) (fun χ _ => (hM χ).choose_spec)
  exact ⟨a, hgood, fun χ => (hP χ trivial).2⟩

theorem rh_h5 : ∀ d (hd : 5 ≤ d), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ : ℕ → ℝ,
    RHData d L (fun χ => χ.q = 1) ((rhTypes d hd).Fc τ) ((rhTypes d hd).alp τ) ∧
      ∀ χ : PrimChar, χ.q = 1 → PrimitiveFunction (twist ((rhTypes d hd).Fc τ) χ) := by
  intro d hd
  obtain ⟨δ, Cφ, κ₀, ε₀, r, hδ, hδm, hCφ, hκ₀, hκ₀m, htwo, hε₀, hr0, hr1, hrκ, hrδ⟩ :=
    params (m := d) (by exact_mod_cast (show 0 < d by omega))
  obtain ⟨L₀, hL⟩ := rh_setup0 hd hr0 hr1
  refine ⟨L₀, fun L hL' => ?_⟩
  obtain ⟨hL1, A, hS, hAr, hAθ, hAκ, -, -, hG, hℓ, ⟨CE, hE⟩, hfix⟩ := hL L hL'
  have hκ : 0 < A.κ := by rw [hAκ]; norm_num
  have hM := rh_moving hS hκ (by omega) hL1 hG hℓ hAr hAθ hE hδ hδm hCφ hκ₀
    hκ₀m htwo hε₀ hrκ hrδ () PrimChar.one (rhTypes d hd).Fc
    (fun y => (hfix _ _ (fixY hS hκ.le le_rfl y)).2)
  obtain ⟨a, hgood, hP⟩ := exists_primitive (fun y => famτ _ (fixY hS hκ.le le_rfl y))
    (fun τ => RHData d L (fun χ => χ.q = 1) ((rhTypes d hd).Fc τ) ((rhTypes d hd).alp τ))
    (fun y _ => (hfix _ _ (fixY hS hκ.le le_rfl y)).1) (rhTypes d hd).Fc
    (fun χ => χ.q = 1) (fun _ _ => True) (fun _ _ => ae_of_all _ fun _ => trivial)
    (fun _ _ => hM.choose) (fun χ hχ y hy => by rw [eq_one_of_q hχ]; exact hM.choose_spec y hy)
  exact ⟨a, hgood, fun χ hχ => (hP χ hχ).2⟩

open Classical in
def ArtinNoDegOne : Prop :=
  ∀ d (hd : 11 ≤ d) (L : ℕ), 2 ≤ L → ∀ (A : Data PrimChar) (hS : A.Small) (hκ : 0 < A.κ)
    (χ : PrimChar) (M : ℂ → ℂ) (v : ℂ), Differentiable ℂ M → QuadraticGrowth M →
    (∀ s : ℂ, 1 < s.re → M s = Jf χ.q s * LSeries (twist artinL χ) s) → ‖v‖ = 1 →
    (∀ s, M s = v * conj (M (1 - conj s))) → (∀ s, M s = 0 → s.re = 1 / 2) →
    (∀ y, ArtinGood d L hd (famτ _ (fixY hS hκ.le le_rfl y))) →
    (∀ y, MovAt d L χ ((artinTypes d hd).Fc (famτ _ (fixY hS hκ.le le_rfl y))) M
      ((A.solY hS hκ.le le_rfl y).Lam χ)) →
    (∀ Z : Set ℝ, Z.Countable → ∃ R : ℝ,
      ∀ᵐ y ∂(Measure.infinitePi fun _ : Nat.Primes => Selberg.unif),
        y ∈ Explicit.cube Nat.Primes → ∀ n, R < (A.solY hS hκ.le le_rfl y).zeroOrd χ n →
          (A.solY hS hκ.le le_rfl y).zeroOrd χ n ∉ Z) →
    ∀ᵐ y ∂(Measure.infinitePi fun _ : Nat.Primes => Selberg.unif),
      y ∈ Explicit.cube Nat.Primes →
      ∀ (b c : Coeff) (Ab Ac : Archimedean) (mb mc : ℕ) (gb gc : ℂ → ℂ),
        SelbergClass b → SelbergClass c → Continuation b Ab mb gb → Continuation c Ac mc gc →
        twist ((artinTypes d hd).Fc (famτ _ (fixY hS hκ.le le_rfl y))) χ = b * c → c ≠ 1 →
        Ab.degree = 1 → False

open Classical in
theorem artin_small {d : ℕ} (hd : 11 ≤ d) {L : ℕ} (hL : 2 ≤ L) {A : Data PrimChar}
    (hS : A.Small) (hκ : 0 < A.κ) (χ : PrimChar) {M : ℂ → ℂ} {v : ℂ}
    (hMd : Differentiable ℂ M) (hMg : QuadraticGrowth M)
    (hM1 : ∀ s : ℂ, 1 < s.re → M s = Jf χ.q s * LSeries (twist artinL χ) s) (hv : ‖v‖ = 1)
    (hfe : ∀ s, M s = v * conj (M (1 - conj s))) (hMline : ∀ s, M s = 0 → s.re = 1 / 2)
    (hmov : ∀ y, MovAt d L χ ((artinTypes d hd).Fc (famτ _ (fixY hS hκ.le le_rfl y))) M
      ((A.solY hS hκ.le le_rfl y).Lam χ))
    (hone : ∀ᵐ y ∂(Measure.infinitePi fun _ : Nat.Primes => Selberg.unif),
      y ∈ Explicit.cube Nat.Primes →
      ∀ (b c : Coeff) (Ab Ac : Archimedean) (mb mc : ℕ) (gb gc : ℂ → ℂ),
        SelbergClass b → SelbergClass c → Continuation b Ab mb gb → Continuation c Ac mc gc →
        twist ((artinTypes d hd).Fc (famτ _ (fixY hS hκ.le le_rfl y))) χ = b * c → c ≠ 1 →
        Ab.degree = 1 → False) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : Nat.Primes => Selberg.unif),
      y ∈ Explicit.cube Nat.Primes →
      Explicit.SmallAt (fun y => twist ((artinTypes d hd).Fc (famτ _ (fixY hS hκ.le le_rfl y))) χ)
        (fun y => (A.solY hS hκ.le le_rfl y).zeroOrd χ) M 2 y := by
  have hc := hecke_completed hMd hMg hM1 hv hfe
  filter_upwards [hone] with y hy hyc
  exact Explicit.smallAt_of
    (F := fun y => twist ((artinTypes d hd).Fc (famτ _ (fixY hS hκ.le le_rfl y))) χ)
    (γ := fun y => (A.solY hS hκ.le le_rfl y).zeroOrd χ) (A := twArch d L χ)
    (g := fun y => twG d L χ fun s => M s * (A.solY hS hκ.le le_rfl y).Lam χ s) (hmov y).1 (hmov y).2.2.1 (fun s hs => movAt_fix _ χ hMd (hmov y) s hs)
    hMd hMline hc.cont (twist_artinL_euler χ).2 (twist_artinL_one χ) hc.ord
    (heckeArch_degree χ v hv)
    (fun c hc' => twist_ne_hecke hL (hmov y).1 (hmov y).2.2.1 hMd hMg hM1 hv hfe c hc') (hy hyc)
    no_degree_between_one_and_two

open Classical in
theorem artin_hT (hM : HeckeCompletion) (hone : ArtinNoDegOne) :
    ∀ d (hd : 11 ≤ d), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ : Fin 3 → ℕ → ℝ,
      (∀ i, ArtinGood d L hd (τ i)) ∧
        (∀ i j, i ≠ j → ∀ χ : PrimChar,
          twist ((artinTypes d hd).Fc (τ i)) χ ≠ twist ((artinTypes d hd).Fc (τ j)) χ) ∧
        ∀ i (χ : PrimChar), PrimitiveFunction (twist ((artinTypes d hd).Fc (τ i)) χ) := by
  intro d hd
  have hd' : (11 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨δ, Cφ, κ₀, ε₀, r, hδ, hδm, hCφ, hκ₀, hκ₀m, htwo, hε₀, hr0, hr1, hrκ, hrδ⟩ :=
    params (m := (d : ℝ) - 2) (by linarith)
  obtain ⟨M, v, hMv, hMc, L₀, hL⟩ := artin_setup hM hd hr0 hr1
  refine ⟨max L₀ 2, fun L hL' => ?_⟩
  have hL2 : 2 ≤ L := le_of_max_le_right hL'
  obtain ⟨hL1, A, hS, hAr, hAθ, hAκ, -, -, hG, hℓ, ⟨CE, hE⟩, hfix⟩ := hL L (le_of_max_le_left hL')
  have hκ : 0 < A.κ := by rw [hAκ]; norm_num
  have hmv := fun χ y => (hfix _ _ (fixY hS hκ.le le_rfl y)).2 χ
  have hH := fun χ : PrimChar => by
    obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hMv χ
    exact artin_moving hS hκ hd hL1 hG hℓ hAr hAθ hE hδ hδm hCφ hκ₀
      hκ₀m htwo hε₀ hrκ hrδ χ (artinTypes d hd).Fc (M χ) h1 h7 (hmv χ) 2 (hMc χ).2.1
      (hMc χ).2.2.1 (hMc χ).2.2.2
      (artin_small hd hL2 hS hκ χ h1 h2 h3 h4 h6 h7 (hmv χ)
        (hone d hd L hL2 A hS hκ χ (M χ) (v χ) h1 h2 h3 h4 h6 h7
          (fun y => (hfix _ _ (fixY hS hκ.le le_rfl y)).1) (hmv χ)
          (artin_avoid hS hκ hd hL1 hG hℓ hAr hAθ hE hδ hδm hκ₀ htwo hε₀ hrκ hrδ χ)))
  obtain ⟨a, hgood, hdist, hP⟩ := exists_primitive3 (fun y => famτ _ (fixY hS hκ.le le_rfl y))
    (fun τ => ArtinGood d L hd τ) (fun y _ => (hfix _ _ (fixY hS hκ.le le_rfl y)).1)
    (artinTypes d hd).Fc (fun _ => True) (fun χ _ => (hH χ).choose) (fun χ _ => (hH χ).choose_spec)
  exact ⟨a, hgood, fun i j hij χ => hdist i j hij χ trivial, fun i χ => hP i χ trivial⟩

theorem rh_theorem (h : RankinSelbergInput) : RHTheorem :=
  rh_theorem_of h rh_h5 rh_h9

theorem twists_theorem (h : RankinSelbergInput) (hone : ArtinNoDegOne) : Selberg.TwistsData :=
  twists_theorem_of h (artin_hT hecke_completion hone)

end Selberg.Artin
