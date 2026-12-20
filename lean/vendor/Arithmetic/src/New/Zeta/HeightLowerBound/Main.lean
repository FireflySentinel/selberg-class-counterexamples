module

public import Lib.LFunction.Artin.PrimeSums
public import New.Zeta.LocalGain
public import New.Zeta.HeightLowerBound.RandomVector
public import New.Zeta.PrimeSide.StepFunctions

@[expose] public section

open Function Discrete CatZeroCone NumberField ModP Module Filter LatticeBox
  IsDedekindDomain FiltrationCone Real LSeries
open scoped BigOperators NNReal RealInnerProductSpace

noncomputable section

theorem NumberField.sum_primesAbove_Icc_ite {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q t : ℕ} (prime : Q.Prime) (discr_lt : |discr L| < Q) (le : Q ≤ t)
    (f : HeightOneSpectrum (𝓞 L) → ℝ) (c : ℝ) :
    ∑ 𝔭 ∈ primesAbove L (Finset.Icc Q t),
        𝔭.normalizedLogNorm * (if 𝔭.p = Q then c else f 𝔭) =
      log Q * c + ∑ 𝔭 ∈ primesAbove L (Finset.Ioc Q t), 𝔭.normalizedLogNorm * f 𝔭 := by
  set S := primesAbove L (Finset.Icc Q t)
  have above : {𝔭 ∈ S | 𝔭.p = Q} = primesAbove L {Q} := by grind [mem_primesAbove]
  have beyond : {𝔭 ∈ S | ¬𝔭.p = Q} = primesAbove L (Finset.Ioc Q t) := by
    grind [mem_primesAbove]
  have weight_above : ∑ 𝔭 ∈ primesAbove L {Q}, 𝔭.normalizedLogNorm = log Q :=
    sum_normalizedLogNorm_eq_log prime (not_dvd_discr_of_lt discr_lt)
  simp only [mul_ite, Finset.sum_ite, beyond, above, ← weight_above, Finset.sum_mul]

namespace ExplicitFormula.Ladder

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {γ : Type} [Fintype γ] {𝔮 : PadicIntPoint L} {z : ℝ} {N : ℕ} {T : Ladder Gal(L/ℚ) N 𝔮.p}
  {n : Fin N → ℕ}

variable {Q r : ℕ}

theorem mul_sqrt_le {K t c : ℕ} {l : ℝ} (one_le : 1 ≤ l) (le : K * l ≤ z) :
    K * t * √(c * (K * l)) ≤ t * z * √(c * z) := by
  have K_le : K ≤ z := by grw [← le, ← one_le, mul_one]
  grw [le, K_le, mul_comm z]

theorem pow_le_sqrt {p t n K M : ℕ} (pos : 0 < t) (p_le : p ≤ t) (hK : n * (p.log t + 1) = K)
    (hM : t ^ (8 * n) ≤ M) : p ^ (K + K) ≤ M.sqrt := by
  have orbit_le : p ^ (p.log t + 1) ≤ t ^ 2 := by
    grw [pow_succ, Nat.pow_log_le_self _ pos.ne', p_le, sq]
  rw [Nat.le_sqrt', ← hK]
  calc _ = (p ^ (p.log t + 1)) ^ (4 * n) := by ring
    _ ≤ (t ^ 2) ^ (4 * n) := by gcongr
    _ ≤ M := by rwa [← pow_mul, ← mul_assoc]

section LocalTerm

variable {G Λ : Type} [Fintype G] [CommRing Λ] {q : ℝ} {t : ℕ}
  (T : Ladder G N q)
  {Φ : SplittingHoms L Λ (γ × G)}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)}
  {φ : Equiv.Perm (γ × G)} (laws : Φ.IsFrobenius 𝔭 φ)
  (narrow : 2 * q ≤ 𝔭.p) (p_le : 𝔭.p ≤ t) (wide : ∀ i, 2 * q * T.scale i ≤ t)
  {V : SampleSpace → Λ} {o : X}
include laws narrow p_le wide

local notation "𝐲" i:max => X.digitPoint (T.windowProfile n i ∘ Prod.snd) (Φ ∘ V)

local notation "localGain" u:max => ∑ i, 𝔭.pairing.pair (𝐲 i) u + 𝔭.pairing.pair o u

theorem exists_localPrimeSide_le {M : ℕ} (hM : t ^ (8 * ∑ i, n i) ≤ M) (size : log M ≤ z)
    (uniform : ∀ m ∈ Finset.Ioc 0 M.sqrt, UniformMod m V)
    (cost : ∀ θ, DigitProfile.IsCompactlySupported θ →
      -profileMass θ ≤ ⟪X.digitPoint θ (Φ ∘ V), o⟫) :
    ∃ u, ‖u‖ ≤ t * z * √(Fintype.card (γ × G) * z) ∧
      localPrimeSide φ 𝔭.p t (T.sheetWindowCount n ·.2) ≤ localGain u := by
  let K := (∑ i, n i) * (𝔭.p.log t + 1)
  have p_pos : 0 < 𝔭.p := 𝔭.prime_p.pos
  have pos : 0 < t := p_pos.trans_le p_le
  have modulus_le : 𝔭.p ^ (K + K) ≤ M.sqrt := pow_le_sqrt pos p_le rfl hM
  have hV : UniformMod (𝔭.p ^ (K + K)) V :=
    uniform _ (Finset.mem_Ioc.2 ⟨pow_pos p_pos _, modulus_le⟩)
  have scales (i) : T.scale i ∈ Set.Icc (1 : ℝ) t := ⟨T.one_le_scale i,
    (le_mul_of_one_le_left (T.scale_pos i).le (by linarith [T.two_le])).trans (wide i)⟩
  have period (i) (k : γ × G) :
      (T.windowProfile n i k.2).IsSupportedIn (.window (∑ i, n i) (T.scale i)
      (min t (𝔭.p * T.scale i))) :=
    (T.isSupportedIn_windowProfile n i k.2).mono
      (Finset.single_le_sum (by simp) (Finset.mem_univ i)) le_rfl
      (le_min (wide i) (mul_le_mul_of_nonneg_right narrow (T.scale_pos i).le))
  obtain ⟨θ, θ_le, index : localPrimeSide φ 𝔭.p t (T.sheetWindowCount n ·.2) + profileMass θ ≤
      ∑ i, 𝔭.pairing.pair (𝐲 i) (X.digitPoint θ (Φ ∘ V))⟩ :=
    laws.exists_localPrimeSide_add_profileMass_le rfl hV
      (funext fun k => (Finset.sum_apply ..).trans (T.sum_windowProfile n k.2))
      pos scales period
  let u := X.digitPoint θ (Φ ∘ V)
  have stack : IsPeriodSum 𝔭.p K (.window K t (𝔭.p * t)) :=
    isPeriodSum_period 𝔭.prime_p (by positivity) K
  have compact : DigitProfile.IsCompactlySupported θ :=
    stack.isCompactlySupported_of_isSupportedIn (stack.isSupportedIn_of_le θ_le)
  have pow_le : 𝔭.p ^ K ≤ M := by grw [← M.sqrt_le_self, ← modulus_le, ← K.le_add_right K]
  have log_le : K * log 𝔭.p ≤ z := by
    grw [← size, ← log_pow]
    exact log_le_log (by positivity) (mod_cast pow_le)
  have norm_le := calc ‖u‖
    _ ≤ √((K * t) ^ 2 * (Fintype.card (γ × G) * (K * log 𝔭.p))) :=
        (X.norm_digitPoint_le compact).trans (sqrt_le_sqrt (stack.profileInner_self_le θ_le))
    _ = K * t * √(Fintype.card (γ × G) * (K * log 𝔭.p)) := by
        rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    _ ≤ t * z * √(Fintype.card (γ × G) * z) := mul_sqrt_le (T.one_le_log narrow) log_le
  have loss : -profileMass θ ≤ 𝔭.pairing.pair o u := by
    grw [cost θ compact, inner_comm, 𝔭.pairing.inner_le_pairing]
  exact ⟨u, norm_le, by linarith⟩

theorem exists_sum_mul_lebesgueWeight_le (hr : t ^ (8 * ∑ i, n i) ≤ 𝔭.p ^ r)
    (size : r * log 𝔭.p ≤ z) (hV : UniformMod (𝔭.p ^ r) V)
    (acute : 0 ≤ ⟪info X (coordMod Φ.basis (𝔭.p ^ r) ∘ V), o⟫) :
    ∃ u, ‖u‖ ≤ t * z * √(Fintype.card (γ × G) * z) ∧
      Fintype.card γ * ∑ i, (r - n i) * lebesgueWeight (windowStack q (T.scale i) (n i)) ≤
        localGain u := by
  set A := coordMod Φ.basis (𝔭.p ^ r) ∘ V
  let u := (r * t : ℝ≥0) • info X A
  have short : ‖info X A‖ ≤ √(Fintype.card (γ × G) * (r * log 𝔭.p)) :=
    le_sqrt_of_sq_le (by simp [A, hV.uniform.norm_info_sq, Nat.card_fun])
  have norm_le : ‖u‖ ≤ t * z * √(Fintype.card (γ × G) * z) := by
    grw [← mul_sqrt_le (T.one_le_log narrow) size, CatZeroCone.norm_smul, short]
    simp
  have sum_le : 8 * ∑ i, n i ≤ r := by
    grw [← Nat.pow_le_pow_iff_right 𝔭.prime_p.one_lt, ← hr, p_le]
  have n_le (i) : n i ≤ r := by
    grind [Finset.single_le_sum (f := n) (by simp) (Finset.mem_univ i)]
  have term (i) : (r - n i) * ∑ k : γ × G, lebesgueWeight (T.windowProfile n i k.2) ≤
      𝔭.pairing.pair (𝐲 i) u := by
    have pos := T.scale_pos i
    let top : ℝ≥0 := ⟨2 * q * T.scale i, by positivity [T.two_le]⟩
    have top_le : top ≤ t := mod_cast (wide i : (top : ℝ) ≤ t)
    exact laws.mul_lebesgueWeight_le_pairing_info pos hV (t' := top)
      (T.isSupportedIn_windowProfile n i ·.2) (mul_le_mul_of_nonneg_right narrow pos.le) (n_le i)
      (by grw [top_le])
  have no_loss : 0 ≤ 𝔭.pairing.pair o u := by
    grw [← 𝔭.pairing.inner_le_pairing, CatZeroCone.inner_smul_right, inner_comm]
    positivity
  refine ⟨u, norm_le, ?_⟩
  calc _ = ∑ i, (r - n i) * ∑ k : γ × G, lebesgueWeight (T.windowProfile n i k.2) := by
        simp [Fintype.sum_prod_type, sum_lebesgueWeight_windowProfile,
          Finset.mul_sum, mul_left_comm]
    _ ≤ localGain u := le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => term i) no_loss

end LocalTerm

variable [IsGalois ℚ L]

local notation "d" => (Fintype.card Gal(L/ℚ) : ℝ)

theorem primeSide_le_sum_localPrimeSide (discr_lt : |discr L| < Q) {t : ℕ}
    {f : Gal(L/ℚ) → ℝ → ℕ} (subset : ∀ τ, support (f τ · : ℝ → ℝ) ⊆ Set.Ioc 1 t) :
    primeSide (roughPart Q <| frobeniusVonMangoldt L ·) (f · ·) / d ≤
      ∑ 𝔭 ∈ primesAbove L (Finset.Ioc Q t), 𝔭.normalizedLogNorm *
        localPrimeSide (.mulLeft (arithFrobAt ℤ Gal(L/ℚ) 𝔭.asIdeal)) 𝔭.p t f := by
  let corr (σ : Gal(L/ℚ)) (m : ℕ) := ∑ τ, Mellin.correlation (f τ ·) (f (σ * τ) ·) m
  have nonneg (σ m) : 0 ≤ corr σ m := by
    unfold corr Mellin.correlation
    positivity
  have le := calc primeSide (roughPart Q <| frobeniusVonMangoldt L ·) (f · ·)
    _ = ∑ σ, ∑ m ∈ Finset.Iic t, roughPart Q (frobeniusVonMangoldt L σ) m * corr σ m :=
        primeSide_eq_sum _ subset
    _ ≤ ∑ 𝔭 ∈ primesAbove L (Finset.Ioc Q t), 𝔭.logNorm *
          ∑ j ∈ Finset.range (𝔭.p.log t),
            corr (arithFrobAt ℤ Gal(L/ℚ) 𝔭.asIdeal ^ (j + 1)) (𝔭.p ^ (j + 1)) :=
        sum_frobeniusVonMangoldt_mul_le discr_lt.le nonneg
  grw [le, Finset.sum_div, ← Nat.card_eq_fintype_card (α := Gal(L/ℚ)), IsGalois.card_aut_eq_finrank]
  refine Finset.sum_le_sum fun 𝔭 _ => le_of_eq ?_
  rw [localPrimeSide, HeightOneSpectrum.normalizedLogNorm]
  push_cast [corr, Equiv.pow_mulLeft, Equiv.coe_mulLeft]
  ring

omit [IsGalois ℚ L] in

theorem nearHeightLEOn_windowProfile {i : Fin N} {ρ B D : ℝ}
    (h : NearHeightLEOn X ρ (houseBall B) (fun _ : γ => windowStack 𝔮.p (T.scale i) (n i)) D) :
    NearHeightLEOn X ρ (houseBall B) (T.windowProfile n i ∘ Prod.snd (α := γ)) D :=
  h.of_comp (.sectL γ (T.sheet i)) (fun _ => (ite_eq_left rfl).symm)
    fun k off => ite_eq_right fun eq => off ⟨k.1, Prod.ext rfl eq⟩

omit [IsGalois ℚ L] in

theorem sum_mul_gain_le_of_coneSum_eq_zero {y : Fin N → X} {o : X} {D ρ : Fin N → ℝ} {R Λ₀ : ℝ}
    {S : Finset (HeightOneSpectrum (𝓞 L))} {gain : HeightOneSpectrum (𝓞 L) → ℝ}
    (hy : ∀ i, NearHeightLE (ρ i) (y i) (D i)) (free : HeightLE o 0)
    (total : coneSum .univ y ∔ o = 0) (factor : (∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm) * R ≤ Λ₀)
    (gains : ∀ 𝔭 ∈ S, ∃ u, ‖u‖ ≤ R ∧
      gain 𝔭 ≤ ∑ i, 𝔭.pairing.pair (y i) u + 𝔭.pairing.pair o u) :
    ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭 ≤ ∑ i, (D i + 2 * (Λ₀ * ρ i)) := by
  have bound : NearHeightLE (∑ i, ρ i) (coneSum .univ y ∔ o)
      (∑ i, (D i + 2 * (Λ₀ * ρ i)) - ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭) :=
    nearHeightLE_coneSum_sub_gain hy free factor
      (by simpa only [total, BusemannPairing.zero_left, add_zero] using gains)
  simpa using lipschitzHeight_nonneg.trans (bound 0)

variable (X 𝔮) in

theorem index_inequality : ∀ᶠ Q : ℕ in atTop, Q.Prime →
    ∀ {γ : Type} [Fintype γ] [Nonempty γ] {N : ℕ} (T : Ladder Gal(L/ℚ) N 𝔮.p) {n : Fin N → ℕ}
      {t r : ℕ} {z : ℝ} {D δ : Fin N → ℝ},
      letI f (i) := windowStack 𝔮.p (T.scale i) (n i)
      (le_t : Q ≤ t) → (wide : ∀ i, 2 * 𝔮.p * T.scale i ≤ t) →
      (hr : t ^ (8 * ∑ i, n i) ≤ Q ^ r) →
      (hz : (r + 1) * log Q + (∑ i, n i) / d * log 𝔮.p ≤ z) →
      (heights : ∀ i, NearHeightLEOn X (√(Fintype.card γ * z) * δ i) (houseBall (exp z))
        (fun _ : γ => f i) (Fintype.card γ * D i)) →
      primeSide (roughPart Q <| frobeniusVonMangoldt L ·) (T.sheetWindowCount n · ·) / d +
          log Q * ∑ i, (r - n i) * lebesgueWeight (f i) ≤
        ∑ i, (D i + 2 * √d * (t ^ 3 * z ^ 2 * δ i)) := by
  let ω : Basis Gal(L/ℚ) ℤ (𝓞 L) := (finBasis ℤ _).reindex <| .symm <|
    Finite.equivFinOfCardEq (by rw [RingOfIntegers.rank, IsGalois.card_aut_eq_finrank])
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |discr L|,
    eventually_ge_atTop (2 * 𝔮.p),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((∑ k, house (ω k : L) + 1) ^ 2),
    eventually_forall_ge_atTop.2 <| eventually_comap.1 <|
      HeightOneSpectrum.comap_p_atTop_le (eventually_isFrobenius ω)]
    with Q discr_lt le_Q house_le frobenius prime γ _ _ N T n t r z D δ le_t wide hr hz heights
  set m := (Fintype.card γ : ℝ)
  let ν := √(Fintype.card (γ × Gal(L/ℚ)) * z)
  classical
  let e (τ) := ∑ i with T.sheet i = τ, n i
  have sum_e : ∑ τ, e τ = ∑ i, n i := Finset.sum_fiberwise ..
  have fills (k : γ × _) : IsPeriodSum 𝔮.p (e k.2) ((∑ i, T.windowProfile n i ∘ Prod.snd) k) := by
    simpa using T.isPeriodSum_sum_windowProfile n 𝔮.prime_p k.2
  have room := calc (∑ k, house (ω k : L) + 1) ^ 2 * ((Q ^ r : ℕ) * 𝔮.p ^ 𝔼 τ, (e τ : ℝ))
    _ ≤ Q ^ (r + 1) * 𝔮.p ^ ((∑ i, n i) / d) := by
        grw [house_le, Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, sum_e, pow_succ', mul_assoc,
          Nat.cast_pow]
    _ ≤ exp z := by
        grw [← hz, exp_add, mul_comm _ (log 𝔮.p), ← rpow_def_of_pos (mod_cast 𝔮.prime_p.pos),
          ← Nat.cast_add_one, exp_nat_mul, exp_log (mod_cast prime.pos)]
  obtain ⟨V, o, free : HeightLE o 0, small, hV, uniform, full, total, cost, acute⟩ :=
    exists_coneSum_digitPoint_eq_zero (X := X) ω (pow_pos prime.pos r).ne' fills room
  let y (i) := X.digitPoint (T.windowProfile n i ∘ Prod.snd) (SplittingHoms.conjugates ω γ ∘ V)
  replace total : coneSum .univ y ∔ o = 0 := total
  have hy (i) : NearHeightLE (√(m * z) * δ i) (y i) (m * D i) :=
    nearHeightLEOn_windowProfile (heights i) _ small (full i)
  let c (𝔭 : HeightOneSpectrum (𝓞 L)) := arithFrobAt ℤ Gal(L/ℚ) 𝔭.asIdeal
  let S := primesAbove L (Finset.Icc Q t)
  let gain (𝔭 : HeightOneSpectrum (𝓞 L)) := if 𝔭.p = Q then
      ∑ i, (r - n i) * lebesgueWeight (windowStack 𝔮.p (T.scale i) (n i))
    else localPrimeSide (.mulLeft (c 𝔭)) 𝔭.p t (T.sheetWindowCount n)
  let β (𝔭 : HeightOneSpectrum (𝓞 L)) := (𝔭.pairing (X := X)).pair
  have size : r * log Q ≤ z := by
    have : 0 ≤ log Q + (∑ i, n i) / d * log 𝔮.p := by positivity
    linarith
  have gains (𝔭) (h𝔭 : 𝔭 ∈ S) : ∃ u, ‖u‖ ≤ t * z * ν ∧
      m * gain 𝔭 ≤ ∑ i, β 𝔭 (y i) u + β 𝔭 o u := by
    obtain ⟨le_p, p_le⟩ : Q ≤ 𝔭.p ∧ 𝔭.p ≤ t := Finset.mem_Icc.1 (mem_primesAbove.1 h𝔭)
    have laws : (SplittingHoms.conjugates ω γ).IsFrobenius 𝔭
        (.prodCongr (.refl γ) (.mulLeft (c 𝔭))) :=
      frobenius _ le_p 𝔭 rfl γ (actsAsPow_arithFrobAt _ ℤ (Ideal.ringChar_quot _).symm)
    have narrow : 2 * (𝔮.p : ℝ) ≤ 𝔭.p := mod_cast le_Q.trans le_p
    rw [mul_ite, ← localPrimeSide_prodCongr]
    split_ifs with eq
    ·
      subst eq
      exact T.exists_sum_mul_lebesgueWeight_le laws narrow p_le wide hr size hV acute
    ·
      exact T.exists_localPrimeSide_le laws narrow p_le wide hr (by simpa using size) uniform cost
  have nonneg : 0 ≤ z := size.trans' (by positivity)
  have factor : (∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm) * (t * z * ν) ≤ t ^ 3 * z * ν := by
    grw [sum_weight_primesAbove_le_sq]
    exact le_of_eq (by ring)
  have scaled := calc m * ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭
    _ = ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * (m * gain 𝔭) := by simp only [Finset.mul_sum, mul_left_comm]
    _ ≤ ∑ i, (m * D i + 2 * (t ^ 3 * z * ν * (√(m * z) * δ i))) :=
        sum_mul_gain_le_of_coneSum_eq_zero hy free total factor gains
    _ = m * ∑ i, (D i + 2 * √d * (t ^ 3 * z ^ 2 * δ i)) := by
        rw [Finset.mul_sum]
        congr with i
        simp [ν, m, nonneg, field]
  calc _ ≤ ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭 := by
        grw [primeSide_le_sum_localPrimeSide discr_lt (T.support_sheetWindowCount_subset n wide),
          sum_primesAbove_Icc_ite prime discr_lt le_t, add_comm]
    _ ≤ _ := le_of_mul_le_mul_left scaled (by positivity)

omit [IsGalois ℚ L] in

theorem exists_mul_scale_le {G : Type} {q : ℝ} (T : Ladder G N q) (pos : 0 < N) (le_Q : 2 * q ≤ Q) :
    ∃ t ≥ Q, (∀ i, 2 * q * T.scale i ≤ t) ∧ log t ≤ 2 * log Q * (N * T.step) := by
  have large : 1 ≤ N * T.step := one_le_mul_of_one_le_of_one_le (mod_cast pos) T.one_le_step
  have Q_pos : (0 : ℝ) < Q := by linarith [T.two_le]
  let k := ⌈N * T.step⌉₊
  have k_pos : 0 < k := Nat.ceil_pos.2 (by linarith)
  have k_le : k ≤ 2 * (N * T.step) := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans large)]
  have exp_le : exp (N * T.step) ≤ Q ^ k := by
    grw [← le_log_iff_exp_le (by positivity), log_pow, ← T.one_le_log le_Q, mul_one, ← Nat.le_ceil]
  refine ⟨Q ^ k, Nat.le_self_pow k_pos.ne' Q, fun i => ?_, ?_⟩
  · grw [T.mul_scale_le i.2, exp_le, Nat.cast_pow]
  · grw [Nat.cast_pow, log_pow, k_le, mul_right_comm]

theorem exists_size_mem_Icc {l e : ℝ} (pos : 0 < l) (le : l + e ≤ z) :
    ∃ r : ℕ, (r + 1) * l + e ∈ Set.Icc (z - l) z := by
  obtain ⟨u, rfl⟩ : ∃ u, (u + 1) * l + e = z := ⟨(z - e) / l - 1, by field⟩
  have nonneg : 0 ≤ u := nonneg_of_mul_nonneg_left (by linarith) pos
  refine ⟨⌊u⌋₊, ?_, by grw [Nat.floor_le nonneg]⟩
  linear_combination l * (Nat.lt_floor_add_one u).le

theorem mul_distance_le {B n : ℝ} (hz : 0 < z) (hB : 0 < B) (large : log B ≤ z / n / 64) :
    B * z ^ 2 * (1 / (z / n) ^ 2 / exp (z / n / 64)) ≤ n ^ 2 :=
  calc _ ≤ B * z ^ 2 * (1 / (z / n) ^ 2 / B) := by grw [← le_exp_of_log_le large]
    _ = n ^ 2 := by field

variable (X 𝔮) in

theorem primeSide_le_of_nearHeightLEOn : ∀ᶠ Q : ℕ in atTop, Q.Prime → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ {γ : Type} [Fintype γ] [Nonempty γ] {N : ℕ} (T : Ladder Gal(L/ℚ) N 𝔮.p) {n : Fin N → ℕ}
      {z : ℝ} {ε : Fin N → ℝ},
      letI w (i) := windowStack 𝔮.p (T.scale i) (n i)
      letI ρ (i) := √(Fintype.card γ * z) / (z / n i) ^ 2 / exp (z / n i / 64)
      (hn : ∀ i, 0 < n i) → (large : c * (N * T.step) * ∑ i, (n i : ℝ) ≤ z) →
      (heights : ∀ i, NearHeightLEOn X (ρ i) (houseBall (exp z)) (fun _ : γ => w i)
        (Fintype.card γ * (z * lebesgueWeight (w i) + ε i))) →
      primeSide (roughPart Q <| frobeniusVonMangoldt L ·) (T.sheetWindowCount n · ·) ≤
        T.degreeProduct (n ·) + d * ∑ i, (ε i + C * (T.scale i * n i ^ 2)) := by
  filter_upwards [index_inequality X 𝔮, eventually_ge_atTop (2 * 𝔮.p)] with Q inequality le_Q prime
  have log_pos := prime.log_pos
  let κ := ∫ μ in Set.Ioi 0, Mellin.trapezoid 𝔮.p μ
  have κ_nonneg : 0 ≤ κ := MeasureTheory.integral_nonneg (Mellin.trapezoid_nonneg _)
  let C := 3 * log Q * κ
  refine ⟨64 * 3 * (2 * log Q), by positivity, C + 2 * √d, by positivity,
    fun {γ _ _ N} T n z ε hn large heights => ?_⟩
  obtain rfl | pos := N.eq_zero_or_pos
  · simp [primeSide, Mellin.correlation, sheetWindowCount, degreeProduct]
  obtain ⟨t, le_t, wide, log_le⟩ := T.exists_mul_scale_le (Q := Q) pos (mod_cast le_Q)
  let M := ∑ i, n i
  let e := M / d * log 𝔮.p
  have n_le (i) : n i ≤ M := Finset.single_le_sum (by simp) (Finset.mem_univ i)
  have M_pos : 0 < M := (hn ⟨0, pos⟩).trans_le (n_le _)
  have Q_pos := prime.pos
  have t_pos := Q_pos.trans_le le_t
  have le_z : 64 * 3 * log t * M ≤ z := by grw [log_le, ← mul_assoc, Nat.cast_sum, large]
  have Q_le : log Q ≤ M * log t := by grw [← le_t, ← M_pos.nat_succ_le, Nat.cast_one, one_mul]
  have e_le : e ≤ M * log t := by
    unfold e
    gcongr
    · exact div_le_self M.cast_nonneg (mod_cast Fintype.card_pos)
    · exact mod_cast 𝔮.prime_p.pos
    · omega
  have z_pos : 0 < z := by linarith
  have ratio (i) : log (t ^ 3) ≤ z / n i / 64 := by
    grw [le_div_iff₀' (by norm_num), le_div_iff₀ (mod_cast hn i), log_pow, n_le i]
    push_cast
    linarith
  obtain ⟨r, z_le_size, size_le⟩ : ∃ r : ℕ, (r + 1) * log Q + e ∈ Set.Icc (z - log Q) z :=
    exists_size_mem_Icc log_pos (by linarith)
  have hr : t ^ (8 * M) ≤ Q ^ r := by
    have log_le : log (t ^ (8 * M)) ≤ log (Q ^ r) := by
      push_cast [log_pow]
      linarith
    exact mod_cast (log_le_log_iff (by positivity) (by positivity)).1 log_le
  rw [degreeProduct]
  set B := primeSide (G := Gal(L/ℚ)) _ _
  let ℓ (i) := lebesgueWeight (windowStack 𝔮.p (T.scale i) (n i))
  let δ (i) := 1 / (z / n i) ^ 2 / exp (z / n i / 64)
  have distance (i) : t ^ 3 * z ^ 2 * δ i ≤ n i ^ 2 :=
    mul_distance_le z_pos (by positivity) (ratio i)
  have index : B / d + log Q * ∑ i, (r - n i) * ℓ i ≤
      ∑ i, (z * ℓ i + ε i + 2 * √d * (t ^ 3 * z ^ 2 * δ i)) :=
    inequality prime T le_t wide hr size_le fun i => by
      simpa only [δ, ← mul_div_assoc, mul_one] using heights i
  let main (i) := e * (n i * (κ * T.scale i))
  let error (i) := ε i + (C + 2 * √d) * (T.scale i * n i ^ 2)
  have rest (i) : (z - (r - n i) * log Q) * ℓ i ≤ main i + C * (T.scale i * n i ^ 2) := by
    have ℓ_nonneg : 0 ≤ ℓ i := by unfold ℓ lebesgueWeight; positivity
    have ℓ_le : ℓ i ≤ n i * (κ * T.scale i) :=
      lebesgueWeight_windowStack_le (T.scale_pos i) (one_lt_two.trans_le T.two_le)
    have add_two_le : (n i + 2 : ℝ) ≤ 3 * n i := mod_cast by grind
    calc _ ≤ (e + (n i + 2) * log Q) * ℓ i := by linear_combination ℓ i * z_le_size
      _ ≤ (e + 3 * n i * log Q) * (n i * (κ * T.scale i)) := by gcongr
      _ = _ := by ring
  have each (i) : z * ℓ i + ε i + 2 * √d * n i ^ 2 ≤
      main i + error i + log Q * ((r - n i) * ℓ i) := by
    linear_combination rest i + 2 * √d * n i ^ 2 * T.one_le_scale i
  have total : B / d ≤ ∑ i, (main i + error i) := le_of_add_le_add_right <|
    calc B / d + log Q * ∑ i, (r - n i) * ℓ i
      _ ≤ ∑ i, (main i + error i + log Q * ((r - n i) * ℓ i)) := by grw [index, distance, each]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have degrees : d * ∑ i, main i =
      κ * log 𝔮.p * (∑ i, n i * T.scale i) * ∑ j, (n j : ℝ) := by
    simp [e, M, main, ← Finset.mul_sum, mul_left_comm (n _ : ℝ)]
    field
  calc B = d * (B / d) := by field
    _ ≤ d * ∑ i, (main i + error i) := by gcongr
    _ = _ := by rw [Finset.sum_add_distrib, mul_add, degrees]

end ExplicitFormula.Ladder
