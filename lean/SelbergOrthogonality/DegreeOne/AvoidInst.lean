module

public import SelbergOrthogonality.Artin.MovingInst
public import SelbergOrthogonality.DegreeOne.AvoidHigh

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory

namespace Selberg.Reflection.Data

variable {ι : Type} [DecidableEq ι] {A : Data ι}

theorem avoid_main (hS : A.Small) (hκ : 0 < A.κ) (i : ι)
    {m δ κ₀ ε₀ cℓ K₀ CE : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ ≤ m / 6)
    (hκ₀ : 0 < κ₀)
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
    ∀ Z : Set ℝ, Z.Countable → ∃ R : ℝ,
      ∀ᵐ y ∂(Measure.infinitePi fun _ : Nat.Primes => Selberg.unif),
        y ∈ Explicit.cube Nat.Primes → ∀ n, R < (A.solY hS hκ.le le_rfl y).zeroOrd i n →
          (A.solY hS hκ.le le_rfl y).zeroOrd i n ∉ Z := by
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
  obtain ⟨C₁, -, -, -, hsp⟩ := solY_fields A hS hκ.le le_rfl i hℓ hup hlow hrκ
    (by linarith)
  have htw := htwo univ (fun y => (A.solY hS hκ.le le_rfl y).zeroOrd i)
    (fun y => (A.solY hS hκ.le le_rfl y).phase i)
    (fun y t => deriv ((A.solY hS hκ.le le_rfl y).phase i) t) (A.Γ.c0 i) κ₀ hκ₀.le le_rfl
    (fun y _ t => ((A.solY hS hκ.le le_rfl y).phase_differentiable i t).hasDerivAt)
    (fun y _ n => (A.solY hS hκ.le le_rfl y).phase_zeroOrd i n)
    (hsp.mono fun _ h y _ t ht => h y t ht)
  let H : Explicit.AvoidCore Nat.Primes :=
    { γ := fun y => (A.solY hS hκ.le le_rfl y).zeroOrd i
      Φ := fun y => (A.solY hS hκ.le le_rfl y).phase i
      φ := Artin.Profile.ph m δ
      v := fun T Y => dir A.X i (Artin.Profile.prof m δ) A.κ T Y
      S := fun T => Sp b T
      c₀ := A.Γ.c0 i
      K := K
      ρ := ρ
      ε₀ := ε₀
      meas := fun n => A.solY_zeroOrd_measurable hS hκ.le le_rfl i n
      phase := fun y _ n => (A.solY hS hκ.le le_rfl y).phase_zeroOrd i n
      supp := fun T Y p hp => dir_supp hαa hαb hp
      v_le := fun T Y p => dir_le_pow A.X i hαa hαb hκ hMα (by linarith) hK3 T Y p
      ε₀_le := hε₀
      ρ_pos := hρ0
      response := hresp.mono fun _ h M Y σ y hy hy' hY _ => h M Y σ y hy hy' hY
      two := htw.mono fun _ h y _ n₀ hn x hx J hJ => h y (mem_univ _) n₀ hn x hx J hJ }
  intro Z hZ
  exact H.ae_avoid_high hZ

end Selberg.Reflection.Data
