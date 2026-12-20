module

public import SelbergOrthogonality.Artin.MovingSetup
public import SelbergOrthogonality.Artin.MovingTwo
public import SelbergOrthogonality.TwistPrimitive.MovingBasic
public import SelbergOrthogonality.Artin.MovingLocal
public import SelbergOrthogonality.Artin.MovingFields
public import SelbergOrthogonality.Artin.MovingBridge
public import SelbergOrthogonality.Factorization
public import SelbergOrthogonality.GlobalLog
public import SelbergOrthogonality.DegreeGrowth

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory

namespace Selberg.Reflection.Data

variable {ι : Type} [DecidableEq ι] {A : Data ι}

def fixY (hS : A.Small) {ε : ℝ} (hε : 0 ≤ ε) (hεκ : ε ≤ A.κ) (y : Nat.Primes → ℝ) :
    (A.atY hε hεκ y).Fix :=
  (A.atY hε hεκ y).fixF (A.small_withU hS (A.uY_le hε hεκ y))

omit [DecidableEq ι] in
theorem movAt_ord {d L : ℕ} {χ : PrimChar} {a : Coeff} {M : ℂ → ℂ} {X : Chars ι} {P : Params}
    {Γ : GammaData P X} (G : Sol Γ) (i : ι) (hM : Differentiable ℂ M)
    (h : Artin.MovAt d L χ a M (G.Lam i)) (s : ℂ) :
    analyticOrderAt (Explicit.xi (Artin.twArch d L χ) 0
      (Artin.twG d L χ fun s => M s * G.Lam i s)) s =
      analyticOrderAt M s + analyticOrderAt (G.Lam i) s := by
  have hC : ((Artin.twC d L χ : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.mpr (twistGammaConstant_pos d L (twistE d χ)).ne')
  have e : Explicit.xi (Artin.twArch d L χ) 0 (Artin.twG d L χ fun s => M s * G.Lam i s) =
      (fun _ => ((Artin.twC d L χ : ℝ) : ℂ)⁻¹) * (M * G.Lam i) := funext fun s => by
    rw [h.2.2.2 s]
    rfl
  rw [e, analyticOrderAt_mul analyticAt_const ((hM.mul (G.Lam_entire i)).analyticAt _),
    analyticOrderAt_mul (hM.analyticAt _) ((G.Lam_entire i).analyticAt _),
    (analyticAt_const.analyticOrderAt_eq_zero).mpr hC, zero_add]

lemma half_eq : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring

omit [DecidableEq ι] in
theorem movAt_fix {d L : ℕ} {χ : PrimChar} {a : Coeff} {M : ℂ → ℂ} {X : Chars ι} {P : Params}
    {Γ : GammaData P X} (G : Sol Γ) (i : ι) (hM : Differentiable ℂ M)
    (h : Artin.MovAt d L χ a M (G.Lam i)) (s : ℂ)
    (hs : ∀ n, s ≠ ((1 / 2 : ℝ) : ℂ) + (G.zeroOrd i n : ℂ) * I) :
    analyticOrderAt (Explicit.xi (Artin.twArch d L χ) 0
      (Artin.twG d L χ fun s => M s * G.Lam i s)) s = analyticOrderAt M s := by
  rw [movAt_ord G i hM h]
  have h0 : G.Lam i s ≠ 0 := by
    rw [Ne, Sol.Lam_zero_iff]
    rintro ⟨n, hn⟩
    exact hs n (by rw [half_eq]; exact hn)
  rw [analyticOrderAt_eq_zero.mpr (Or.inr h0), add_zero]

def movOf (hS : A.Small) {ε : ℝ} (hε : 0 ≤ ε) (hεκ : ε ≤ A.κ) (i : ι) (d L : ℕ)
    (χ : PrimChar) (Fc : (ℕ → ℝ) → Coeff) (Mf : ℂ → ℂ) (hMd : Differentiable ℂ Mf)
    (hmov : ∀ y, Artin.MovAt d L χ (Fc (Artin.famτ _ (fixY hS hε hεκ y))) Mf
      ((A.solY hS hε hεκ y).Lam i))
    (degM : ℝ) (hMne : ∃ c, Mf c ≠ 0) (hMline : ∀ s, Mf s = 0 → s.re = 1 / 2)
    (hrvm : ∃ C₀ T₁ : ℝ, ∀ t₀ U : ℝ, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
      zerosIn Mf t₀ U ≤ degM / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀))
    (hcount : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → zerosIn Mf (-t) (2 * t) ≤ C * t * Real.log (2 + t))
    (hsumm : Summable fun ρ : {ρ : ℂ // Mf ρ = 0} =>
      (analyticOrderNatAt Mf ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hsmall : ∀ᵐ y ∂(Measure.infinitePi fun _ : Nat.Primes => Selberg.unif),
      y ∈ Explicit.cube Nat.Primes →
      ∀ (b c : Coeff) (Ab Ac : Archimedean) (mb mc : ℕ) (gb gc : ℂ → ℂ),
        SelbergClass b → SelbergClass c → Continuation b Ab mb gb → Continuation c Ac mc gc →
        twist (Fc (Artin.famτ _ (fixY hS hε hεκ y))) χ = b * c → b ≠ 1 → c ≠ 1 →
        Ab.degree ≤ degM →
        ∃ W₀ : ℝ, ∀ W, W₀ ≤ W → ∃ n : ℤ,
          analyticOrderNatAt Mf (((1 / 2 : ℝ) : ℂ) + ((A.solY hS hε hεκ y).zeroOrd i n : ℂ) * I) <
            analyticOrderNatAt gb
              (((1 / 2 : ℝ) : ℂ) + ((A.solY hS hε hεκ y).zeroOrd i n : ℂ) * I) ∧
          |(A.solY hS hε hεκ y).zeroOrd i n - W ^ 4| ≤ W ^ 2 / 4)
    (φ : ℝ → ℝ) (v : ℕ → ℝ → Nat.Primes → ℝ) (S : ℕ → Finset Nat.Primes)
    (m κ ε₀ C K ρ : ℝ) (hm : 0 < m) (hκ0 : 0 ≤ κ) (hκm : κ ≤ m / 4) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hK : 0 ≤ K)
    (hup : ∀ y t, deriv ((A.solY hS hε hεκ y).phase i) t ≤ C * Real.log (2 + |t|))
    (horig : ∀ y, |(A.solY hS hε hεκ y).phase i 0| ≤ C)
    (hsp : ∀ᶠ T : ℕ in atTop, ∀ y, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
      (m / 2 - κ) * Real.log T ≤ deriv ((A.solY hS hε hεκ y).phase i) t ∧
        deriv ((A.solY hS hε hεκ y).phase i) t ≤ (m / 2 + κ) * Real.log T)
    (hsupp : ∀ T Y p, p ∉ S T → v T Y p = 0)
    (hvb : ∀ T Y p, |v T Y p| ≤ (T : ℝ) ^ K)
    (hcard : ∀ᶠ T : ℕ in atTop, ((S T).card : ℝ) ≤ (T : ℝ) ^ K)
    (hresp : ∀ᶠ T : ℕ in atTop, ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : Nat.Primes → ℝ),
      y ∈ Explicit.cube Nat.Primes →
      y + Explicit.dirSum (fun k => v T (Y k)) σ ∈ Explicit.cube Nat.Primes →
      (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) → ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
        |(A.solY hS hε hεκ (y + Explicit.dirSum (fun k => v T (Y k)) σ)).phase i t -
          (A.solY hS hε hεκ y).phase i t - ∑ k, σ k * φ ((t - Y k) * Real.log T)| ≤
          (T : ℝ) ^ (-ρ) * ∑ k, |σ k|)
    (hcrude : ∀ᶠ T : ℕ in atTop, ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : Nat.Primes → ℝ),
      y ∈ Explicit.cube Nat.Primes →
      y + Explicit.dirSum (fun k => v T (Y k)) σ ∈ Explicit.cube Nat.Primes →
      (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) → ∀ t, |t| ≤ (T : ℝ) ^ 2 →
        |(A.solY hS hε hεκ (y + Explicit.dirSum (fun k => v T (Y k)) σ)).phase i t -
          (A.solY hS hε hεκ y).phase i t| ≤ (T : ℝ) ^ K * ∑ k, |σ k|)
    (hφ : ∀ x, |φ x| ≤ C / (1 + x ^ 2))
    (htwo : ∀ᶠ T : ℕ in atTop, ∀ y, ∀ n₀ : ℤ,
      (A.solY hS hε hεκ y).zeroOrd i n₀ ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
      ∀ x, |x - (A.solY hS hε hεκ y).zeroOrd i n₀| ≤ 1 / T → ∀ J : Finset ℤ,
        (∀ n ∈ J, (A.solY hS hε hεκ y).zeroOrd i n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
        ∑ n ∈ J, |φ (((A.solY hS hε hεκ y).zeroOrd i n - x) * Real.log T) -
          ((if n = n₀ then 1 else 0) - (if n = n₀ + 1 then 1 else 0))| ≤ ε₀)
    (hε₀ : ε₀ * (8 * (Selberg.Explicit.Lam 0 + 1)) ≤ 1) : Explicit.Moving Nat.Primes where
  A := Artin.twArch d L χ
  F y := twist (Fc (Artin.famτ _ (fixY hS hε hεκ y))) χ
  g y := Artin.twG d L χ fun s => Mf s * (A.solY hS hε hεκ y).Lam i s
  γ y := (A.solY hS hε hεκ y).zeroOrd i
  Φ y := (A.solY hS hε hεκ y).phase i
  Φ' y t := deriv ((A.solY hS hε hεκ y).phase i) t
  φ := φ
  v := v
  S := S
  c₀ := A.Γ.c0 i
  m := m
  κ := κ
  ε₀ := ε₀
  C := C
  c := 1 / 2
  K := K
  ρ := ρ
  sel y _ := (hmov y).1
  ne_one y _ := (hmov y).2.1
  cont y _ := (hmov y).2.2.1
  Mz := Mf
  degM := degM
  ord_mov y _ n := by
    rw [movAt_ord _ i hMd (hmov y), half_eq,
      Sol.Lam_order_one _ i (((A.solY hS hε hεκ y).Lam_zero_iff i _).mpr ⟨n, rfl⟩)]
  ord_fix y _ s hs := movAt_fix _ i hMd (hmov y) s hs
  Mz_diff := hMd
  Mz_ne := hMne
  Mz_line := hMline
  Mz_rvm := hrvm
  Mz_count := hcount
  Mz_summ := hsumm
  small := hsmall
  mono y _ := (A.solY hS hε hεκ y).zeroOrd_strictMono i
  meas n := A.solY_zeroOrd_measurable hS hε hεκ i n
  hasDeriv y _ t := ((A.solY hS hε hεκ y).phase_differentiable i t).hasDerivAt
  phase y _ n := (A.solY hS hε hεκ y).phase_zeroOrd i n
  c_pos := by norm_num
  lower y _ t := (A.solY hS hε hεκ y).phase_deriv_ge_half i t
  upper y _ t := hup y t
  origin y _ := horig y
  m_pos := hm
  κ_nonneg := hκ0
  κ_le := hκm
  ρ_pos := hρ0
  ρ_le := hρ1
  K_nonneg := hK
  spacing := hsp.mono fun _ h y _ t ht => h y t ht
  supp T Y p hp := hsupp T Y p hp
  v_le := hvb
  card_le := hcard
  response := hresp.mono fun _ h M Y σ y hy hy' hY _ => h M Y σ y hy hy' hY
  crude := hcrude.mono fun _ h M Y σ y hy hy' hY _ => h M Y σ y hy hy' hY
  φ_dec := hφ
  two := htwo.mono fun _ h y _ n₀ hn x hx J hJ => h y n₀ hn x hx J hJ
  ε₀_le := hε₀

theorem small_one {ι' : Type} (F : (ι' → ℝ) → Coeff) (γ : (ι' → ℝ) → ℤ → ℝ) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ι' => Selberg.unif), y ∈ Explicit.cube ι' →
      ∀ (b c : Coeff) (Ab Ac : Archimedean) (mb mc : ℕ) (gb gc : ℂ → ℂ),
        SelbergClass b → SelbergClass c → Continuation b Ab mb gb → Continuation c Ac mc gc →
        F y = b * c → b ≠ 1 → c ≠ 1 → Ab.degree ≤ 0 →
        ∃ W₀ : ℝ, ∀ W, W₀ ≤ W → ∃ n : ℤ,
          analyticOrderNatAt (fun _ : ℂ => (1 : ℂ)) (((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) <
            analyticOrderNatAt gb (((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) ∧
          |γ y n - W ^ 4| ≤ W ^ 2 / 4 :=
  ae_of_all _ fun _ _ b _ Ab _ _ _ _ _ hb _ hbc _ _ hb1 _ hd =>
    absurd (hbc.unit_of_zero_degree ((member_iff_selbergClass b).mpr hb)
      (le_antisymm hd Ab.degree_nonneg)) hb1

theorem moving_main (hS : A.Small) (hκ : 0 < A.κ) (i : ι) (d L : ℕ) (χ : PrimChar)
    (Fc : (ℕ → ℝ) → Coeff) (Mf : ℂ → ℂ) (hMd : Differentiable ℂ Mf)
    (hmov : ∀ y, Artin.MovAt d L χ (Fc (Artin.famτ _ (fixY hS hκ.le le_rfl y))) Mf
      ((A.solY hS hκ.le le_rfl y).Lam i))
    (degM : ℝ) (hMne : ∃ c, Mf c ≠ 0) (hMline : ∀ s, Mf s = 0 → s.re = 1 / 2)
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
              (((1 / 2 : ℝ) : ℂ) + ((A.solY hS hκ.le le_rfl y).zeroOrd i n : ℂ) * I) <
            analyticOrderNatAt gb
              (((1 / 2 : ℝ) : ℂ) + ((A.solY hS hκ.le le_rfl y).zeroOrd i n : ℂ) * I) ∧
          |(A.solY hS hκ.le le_rfl y).zeroOrd i n - W ^ 4| ≤ W ^ 2 / 4)
    {m δ Cφ κ₀ ε₀ cℓ K₀ CE : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ ≤ m / 6)
    (hCφ : ∀ x, |Artin.Profile.ph m δ x| ≤ Cφ / (1 + x ^ 2)) (hκ₀ : 0 < κ₀) (hκ₀m : κ₀ ≤ m / 4)
    (htwo : ∀ (Y : Set (Nat.Primes → ℝ)) (γ : (Nat.Primes → ℝ) → ℤ → ℝ)
      (Φ Φ' : (Nat.Primes → ℝ) → ℝ → ℝ) (c₀ κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      (∀ y ∈ Y, ∀ t, HasDerivAt (Φ y) (Φ' y t) t) →
      (∀ y ∈ Y, ∀ n : ℤ, Φ y (γ y n) = c₀ + n * Real.pi) →
      (∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
        (m / 2 - κ) * Real.log T ≤ Φ' y t ∧ Φ' y t ≤ (m / 2 + κ) * Real.log T) →
      ∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ a : ℤ, γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
        ∀ x, |x - γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
          (∀ n ∈ J, γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
          ∑ n ∈ J, |Artin.Profile.ph m δ ((γ y n - x) * Real.log T) -
            ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ ε₀)
    (hε₀ : ε₀ * (8 * (Selberg.Explicit.Lam 0 + 1)) ≤ 1)
    (hrκ : A.P.r < κ₀) (hrδ : 2 * A.P.r < δ)
    (hℓ : ∀ t, A.Γ.ℓ i t ≤ cℓ + Real.log (2 + |t|))
    (hup : ∀ t, (deriv (A.Γ.G i) (1 / 2 + pt 0 t) / A.Γ.G i (1 / 2 + pt 0 t)).re ≤
      m / 2 * Real.log (2 + |t|) + K₀)
    (hlow : ∀ t, m / 2 * Real.log (2 + |t|) - K₀ ≤
      (deriv (A.Γ.G i) (1 / 2 + pt 0 t) / A.Γ.G i (1 / 2 + pt 0 t)).re)
    (hE : ∀ t, A.Γ.E i t ≤ CE * (2 + |t|) ^ (-((m - 2 * A.P.r) * A.P.θ))) :
    ∃ H : Explicit.Moving Nat.Primes, ∀ y ∈ Explicit.cube Nat.Primes,
      H.F y = twist (Fc (Artin.famτ _ (fixY hS hκ.le le_rfl y))) χ := by
  have hθ0 := A.P.θ_pos
  have hθ1 := A.P.θ_lt
  have hr0 := A.P.r_pos
  set θ := A.P.θ
  set r := A.P.r
  set b := m - δ with hbdef
  have hab : δ ≤ b := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hαa : ∀ v, v ≤ δ → Artin.Profile.prof m δ v = 0 :=
    fun v hv => Artin.Profile.prof_zero hδ (Or.inl hv)
  have hαb : ∀ v, b ≤ v → Artin.Profile.prof m δ v = 0 :=
    fun v hv => Artin.Profile.prof_zero hδ (Or.inr hv)
  have hMα := Artin.Profile.norm_prof_le (δ := δ) hm
  have hα := Artin.Profile.prof_bump (m := m) hδ
  have hθb : θ * b ≤ b := by nlinarith
  have hθb0 : 0 ≤ θ * b := mul_nonneg hθ0.le hb0
  obtain ⟨N, hN⟩ := exists_nat_ge (θ * b + 2)
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  have hgap : (m - 2 * r) * θ - θ * b = θ * (δ - 2 * r) := by rw [hbdef]; ring
  have hgap0 : 0 < θ * (δ - 2 * r) := mul_pos hθ0 (by linarith)
  have hbE : 0 ≤ (m - 2 * r) * θ := mul_nonneg (by linarith) hθ0.le
  set ρ := min (1 / 2) (θ * (δ - 2 * r) / 2) with hρdef
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρh : ρ ≤ 1 / 2 := min_le_left _ _
  have hρg : ρ ≤ θ * (δ - 2 * r) / 2 := min_le_right _ _
  have hθd : θ * (δ - 2 * r) < 1 / 4 * (δ - 2 * r) :=
    mul_lt_mul_of_pos_right hθ1 (by linarith)
  have hρ1 : ρ < δ / 4 := by linarith
  have hρ2 : ρ < δ * θ := by nlinarith
  have hρ3 : ρ < (m - 2 * r) * θ - θ * b := by rw [hgap]; linarith
  have hρ4 : ρ < N - θ * b := by linarith
  have hph : phiL (Artin.Profile.prof m δ) = Artin.Profile.ph m δ :=
    funext fun x => Artin.Profile.lap_prof hm hδ x
  have hresp := ev_response A hS hκ le_rfl hα hδ hab hαa hαb hMα i hN2 hbE hE hℓ hρ1 hρ2 hρ3 hρ4
  rw [hph] at hresp
  have hK2 : Tendsto (fun K : ℝ => (2 : ℝ) ^ (K - b / 2)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
      (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨K, hK1, hK3⟩ := ((eventually_ge_atTop (b + 1)).and
    (hK2.eventually_ge_atTop (2 * (2 / m) * b / A.κ))).exists
  have hcrude := ev_crude A hS hκ le_rfl hα hδ hab hαa hαb hMα i hN2 hbE hE hℓ
    (by linarith) (by linarith) (K := K) (by linarith)
  obtain ⟨C₁, -, hup', horig, hsp⟩ := solY_fields A hS hκ.le le_rfl i hℓ hup hlow hrκ
    (by linarith)
  have htw := htwo univ (fun y => (A.solY hS hκ.le le_rfl y).zeroOrd i)
    (fun y => (A.solY hS hκ.le le_rfl y).phase i)
    (fun y t => deriv ((A.solY hS hκ.le le_rfl y).phase i) t) (A.Γ.c0 i) κ₀ hκ₀.le le_rfl
    (fun y _ t => ((A.solY hS hκ.le le_rfl y).phase_differentiable i t).hasDerivAt)
    (fun y _ n => (A.solY hS hκ.le le_rfl y).phase_zeroOrd i n)
    (hsp.mono fun _ h y _ t ht => h y t ht)
  have hl : ∀ t : ℝ, 0 ≤ Real.log (2 + |t|) := fun t =>
    Real.log_nonneg (by linarith [abs_nonneg t])
  refine ⟨movOf hS hκ.le le_rfl i d L χ Fc Mf hMd hmov degM hMne hMline hrvm hcount hsumm hsmall
    (Artin.Profile.ph m δ) (fun T Y => dir A.X i (Artin.Profile.prof m δ) A.κ T Y)
    (fun T => Sp b T) m κ₀ ε₀ (max C₁ Cφ) K ρ hm hκ₀.le hκ₀m hρ0 (by linarith) (by linarith)
    (fun y t => (hup' y t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hl t)))
    (fun y => (horig y).trans (le_max_left _ _)) hsp
    (fun T Y p hp => dir_supp hαa hαb hp)
    (fun T Y p => dir_le_pow A.X i hαa hαb hκ hMα (by linarith) hK3 T Y p)
    (ev_card hb0 (by linarith)) hresp hcrude
    (fun x => (hCφ x).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
    (htw.mono fun _ h y n₀ hn x hx J hJ => h y (mem_univ _) n₀ hn x hx J hJ) hε₀,
    fun y _ => rfl⟩

end Selberg.Reflection.Data
