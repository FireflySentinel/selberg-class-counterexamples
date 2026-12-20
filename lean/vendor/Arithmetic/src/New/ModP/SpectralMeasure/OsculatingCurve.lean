module

public import Lib.Polynomial.ProjectiveLine.JetFamily
public import Lib.WittJet.Teichmuller
public import New.ModP.SpectralMeasure.Orbit.Scalars
public import New.ModP.DigitProfile.Integral

@[expose] public section

open Function Set Discrete CatZeroCone ParabolicBundle LimitBundleFiltration
  MeasureTheory RealFiltration ModP
open DigitProfile FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {p : ℕ} {𝔥 : ℝ≥0} {n : ℕ}

local notation "K" => 𝔽̄_[p]

namespace ModP.SpectralMeasure

open CenteredFamily

variable (p 𝔥 n) in

abbrev IsInRange (θ : DigitProfile) : Prop := θ.IsSupportedIn (window n (1 / 𝔥) (p / 𝔥))

variable (p 𝔥) in

def parameter : Profile := (Profile.ramp (p / 𝔥)).indicator (Ioc (1 / 𝔥) (p / 𝔥))

theorem parameter_apply {μ : ℝ} (mem : μ ∈ Ioc (1 / 𝔥 : ℝ) (p / 𝔥)) :
    (parameter p 𝔥 μ : ℝ) = μ := by
  have nonneg : 0 ≤ μ := mem.1.le.trans' (by positivity)
  simp [parameter, Profile.ramp, mem, mem.2, nonneg, -mem_Ioc, -one_div]

theorem IsInRange.le_add {c c' : DigitProfile} (hc : IsInRange p 𝔥 n c)
    (le : ∀ j, ∀ μ > (0 : ℝ), (c j μ : ℝ) ≤ c' j μ + μ) :
    c ≤ c' + onAllDigits (parameter p 𝔥) :=
  le_of_forall_ne_zero fun j μ ne =>
    have mem := (hc.mem_box ne).2
    calc (c j μ : ℝ) ≤ c' j μ + μ := le j μ (mem.1.trans_le' (by positivity))
      _ = c' j μ + parameter p 𝔥 μ := by rw [parameter_apply mem]

variable [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {S : SpectralMeasure W 𝔥}
  {σ : Type} [Fintype σ] {a d A : σ → DigitProfile} {E : SampleSpace → σ → ZMod (p ^ n)}

local notation "ζ" => S.piFiltration n

theorem inner_piFiltration_eq (h : ∀ x, IsInRange p 𝔥 n (A x)) :
    ⟪ζ A, ζ a⟫ = profileInner A a := by
  simp only [inner_piFiltration, inner_filtration, profileInner, (h _).logInner_eq_sum]

theorem norm_piFiltration_eq (h : ∀ x, IsInRange p 𝔥 n (A x)) :
    ‖ζ A‖ = profileNorm A := by
  rw [← Real.sqrt_sq (CatZeroCone.norm_nonneg _), ← inner_self, inner_piFiltration_eq h]

namespace PolynomialCoords

variable {P : PolynomialCoords σ} {C : σ → DigitProfile} {β : ℝ}

section Weights

section Order

omit [Fintype σ]

variable (P)

theorem apply_add_sub_le_of_interlaced (h : P.IsChain Interlaced a) (b)
    (l m : Fin (P.r + 1)) (i) : a (P.coord (b, l)) (i + (m - l)) ≤ a (P.coord (b, m)) i := by
  obtain low | high := le_or_gt m l
  · have antitone : Antitone fun m => a (P.coord (b, m)) :=
      Fin.antitone_iff_succ_le.2 fun m => (h (b, m)).le
    simpa [Nat.sub_eq_zero_of_le low] using antitone low i
  obtain ⟨m, rfl⟩ := m.eq_succ_of_ne_zero high.ne_bot
  calc _ = a (P.coord (b, l)) (i + 1 + (m.castSucc - l)) := congrArg _ (by grind)
    _ ≤ a (P.coord (b, m.castSucc)) (i + 1) := apply_add_sub_le_of_interlaced h b l m.castSucc _
    _ ≤ _ := (h (b, m)).succ_le i

end Order

variable (P C) in

def HasSmallGaps : Prop := P.IsChain (fun c c' => ∀ j, ∀ μ > (0 : ℝ), (c j μ : ℝ) ≤ c' j μ + μ) C

variable (P a C β) in

def ForcesLocalParabolicDegree : Prop :=
  ∃ C' D,
    C = C' + D ∘ P.rev ∧
    P.HasSmallGaps C' ∧
    P.IsChain (· ≤ ·) D ∧
    β ≤ profileInner a C' + profileInner a D

theorem HasSmallGaps.forcesLocalParabolicDegree (h : P.HasSmallGaps C) :
    P.ForcesLocalParabolicDegree a C (profileInner a C) :=
  ⟨C, 0, by simp, h, fun _ => le_rfl, by simp⟩

theorem ForcesLocalParabolicDegree.smul (h : P.ForcesLocalParabolicDegree a C β) (c : ℝ≥0) :
    P.ForcesLocalParabolicDegree (c • a) C (c * β) :=
  let ⟨C', D, split, gaps, rises, le⟩ := h
  ⟨C', D, split, gaps, rises, by
    grw [le, profileInner_smul_left, profileInner_smul_left, mul_add]⟩

variable (P a) in

def orbitDegreeBound : ℝ := ∑ x, (P.order (P.rev x) - P.order x) * lebesgueWeight (a x)

omit [Fact p.Prime] in

theorem orbitDegreeBound_smul (c : ℝ≥0) :
    P.orbitDegreeBound (c • a) = c * P.orbitDegreeBound a := by
  simp [orbitDegreeBound, lebesgueWeight, tsum_mul_left, MeasureTheory.integral_const_mul,
    Finset.mul_sum, mul_left_comm (c : ℝ)]

theorem orbitDegreeBound_eq {ω : DigitProfile} (eq : ∀ x j μ, a x j μ ≠ 0 → (ω j μ : ℝ) = μ) :
    P.orbitDegreeBound a = profileInner a (fun x => (P.order (P.rev x) : ℝ≥0) • ω) -
      profileInner a fun x => (P.order x : ℝ≥0) • ω := by
  simp [orbitDegreeBound, profileInner, logInner_smul_right, logInner_eq_lebesgueWeight (eq _),
    sub_mul]

end Weights

variable (S P) in

abbrev taylorFlag (A : σ → DigitProfile) (s : OnePoint (ZMod (p ^ n))) :=
  (ζ A).comap (P.chart s) (.of_bijective (P.chart s).bijective)

theorem taylorFlag_zero : P.taylorFlag S A (.some 0) = ζ A :=
  ext fun E hE => by simp [hE, comp_def, chart_zero]

theorem taylorFlag_infty : P.taylorFlag S A .infty = ζ (A ∘ P.rev) := by
  rw [← S.piFiltration_comp_comap P.rev.toEmbedding (by simp)]
  exact ext fun E hE => by simp [hE, comp_def]

open Classical in

theorem inner_taylorFlag_of_le (ha : P.IsChain (· ≤ ·) a) (s : ZMod (p ^ n)) :
    ⟪P.taylorFlag S A s, ζ a⟫ = ⟪ζ A, ζ a⟫ := by
  have fixed : P.taylorFlag S a s = ζ a := IsSelfAbsorbing.comap_eq_self_of_leAlong
    (piFiltration_leAlong (P.chart _).toLinearMap (P.le_of_chart_ne_zero s ha)) _
  nth_rw 1 [← fixed]
  exact inner_comap ..

open ValuedModule Matrix Matrix.Module WittVector Classical Pointwise

variable {t t' : 𝔽̄_[p]ˣ} (interlaced : P.IsChain Interlaced A)
  (s : OnePoint (ZMod (p ^ n))) (hE : Uniform E)

section Points

variable {δ : Profile} {Z : (S.characters n δ).Sub σ}

local notation "𝐜" s:max => P.formAction (Units.val (frame s))
local notation "τ" t:max => teichmuller p (t : K)
local notation "res" => GeneralLinearGroup.map constantCoeff

variable (P Z) in

theorem family_map_chart :
    (Z.map (𝐜 s)).family = Z.family.comap (P.chart s) (.of_bijective (P.chart s).bijective) := by
  have same : ⇑(P.chart s) = (𝐜 s).vecMulLinear.toAddMonoidHom := funext (by simp [chart_apply])
  simp only [same, ← family_map_eq_comap]

local notation "Z₁" => Z.map (𝐜 (OnePoint.some 1))
local notation "N" => orbitMap (p ^ n • P.order)

variable [Module (WittVector p 𝔽̄_[p]) (S.characters n δ).Carrier]

local notation g:max " ⋆ " Z:max => P.formAction (R := WittVector p K) g • SetLike.coe Z

variable (P Z) in

theorem coe_map_chart (s : OnePoint ℤ) :
    Z.map (𝐜 (s.map (Int.castRingHom _))) = (frame (s.map (Int.castRingHom _))).1 ⋆ Z := by
  simp [← map_frame, ← formAction_map, Set.ext_iff, Sub.mem_map, Set.mem_smul_set, funext_iff,
    onTuples_apply, Int.cast_smul_eq_zsmul, -Int.coe_castRingHom]

variable (h : S.IsTeichmullerAction n δ) (hZ : Z.family = S.piFiltration n A)
include h hZ

theorem coe_orbitMap_map_chart : N t Z₁ = (frame (.some (τ t))).1 ⋆ Z := by
  let D := !![τ t, 0; 0, 1]
  have scale (x : (S.characters n δ).Sub σ) : N t x = D ⋆ x := by
    simp [h.coe_orbitMap, D, formAction_diagonal, -nsmul_eq_mul]
  have one : Z₁ = (frame (.some 1)).1 ⋆ Z := by simpa using P.coe_map_chart Z (.some 1)
  have swap : D * (frame (.some 1)).1 = (frame (.some (τ t))).1 * D := by simp [D, val_frame]
  rw [scale, one, smul_smul, ← map_mul, swap, map_mul, mul_smul, ← scale, orbitMap_of_family_eq hZ]

include interlaced

theorem formAction_smul_subset {g g' : GL (Fin 2) (WittVector p K)}
    (eq : res g • ((0 : K) : OnePoint K) = res g' • ((0 : K) : OnePoint K)) :
    g.1 ⋆ Z ⊆ g'.1 ⋆ Z := by
  obtain ⟨u, rfl⟩ : ∃ u, g = g' * u := ⟨_, (mul_inv_cancel_left g' g).symm⟩
  have fixes : res u • ((0 : K) : OnePoint K) = (0 : K) := by
    rwa [map_mul, mul_smul, smul_left_cancel_iff] at eq
  have dvd : ↑p ∣ u.1 0 1 := by
    rw [OnePoint.smul_some_eq_ite] at fixes
    rw [natCast_dvd_iff_coeff_zero_eq_zero]
    split_ifs at fixes <;> simp_all
  have keeps : u.1 ⋆ Z ⊆ Z := by
    refine h.smul_subset hZ hZ (P.coord.surjective.forall₂.2 fun (b, m) (b', l) ne => ?_)
    obtain rfl : b' = b := by_contra fun apart => ne (by simp [formAction_coord, apart])
    exact ⟨m - l, by simpa [formAction_coord] using pow_sub_dvd_substMatrix dvd l m,
      P.apply_add_sub_le_of_interlaced interlaced _ l m⟩
  grw [Units.val_mul, map_mul, mul_smul, keeps]

theorem map_chart_orbitMap
    (eq : frame (s.map ZMod.cast : OnePoint K) • ((t : K) : OnePoint K) = (t' : K)) :
    (N t Z₁).map (𝐜 s) = N t' Z₁ := by
  let k := s.map fun c => (c.val : ℤ)
  let F := frame (k.map (Int.castRingHom (WittVector p K)))
  let α (t : Kˣ) := frame (.some (τ t))
  have lift : s = k.map (Int.castRingHom _) := by cases s <;> simp [k]
  have residue (w : OnePoint (WittVector p K)) : res (frame w) = frame (w.map constantCoeff) :=
    Units.ext (map_frame ..)
  have res_F : res F = frame (s.map ZMod.cast) := by
    cases s <;> simp [F, k, residue, ← ZMod.natCast_val]
  have res_α (t : Kˣ) : res (α t) • ((0 : K) : OnePoint K) = (t : K) := by
    simp [α, residue, frame_smul_zero, teichmuller_coeff_zero]
  have same : res (F * α t) • ((0 : K) : OnePoint K) = res (α t') • ((0 : K) : OnePoint K) := by
    rw [map_mul, mul_smul, res_α, res_α, res_F, eq]
  have left : (N t Z₁).map (𝐜 s) = (F * α t).1 ⋆ Z := by
    rw [lift, coe_map_chart, coe_orbitMap_map_chart h hZ, smul_smul, ← map_mul, Units.val_mul]
  have right : N t' Z₁ = (α t').1 ⋆ Z := coe_orbitMap_map_chart h hZ
  rw [← SetLike.coe_set_eq, left, right]
  exact (formAction_smul_subset interlaced h hZ same).antisymm
    (formAction_smul_subset interlaced h hZ same.symm)

end Points

local notation "δ" => (𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥

theorem pow_smul_unit : p ^ n • δ = 𝔥 • parameter p 𝔥 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, Nat.cast_pow, smul_smul, mul_div_cancel₀ _ (NeZero.ne _)]

variable (S n) in

theorem exists_isTeichmullerAction_unit [NeZero n] :
    ∃ _ : Module (WittVector p K) (S.characters n δ).Carrier, S.IsTeichmullerAction n δ := by
  refine S.exists_isTeichmullerAction n pow_smul_unit fun μ => ?_
  show 𝔥 * parameter p 𝔥 μ = 0 ∨ (𝔥 * parameter p 𝔥 μ : ℝ) = 𝔥 * μ
  by_cases mem : μ ∈ Ioc (1 / 𝔥 : ℝ) (p / 𝔥)
  · exact .inr (by rw [parameter_apply mem])
  · exact .inl (by simp [parameter, mem, -mem_Ioc, -one_div])

theorem exists_smul_le_unit [NeZero 𝔥] (hA : ∀ x, IsInRange p 𝔥 n (A x)) :
    ∃ c > (0 : ℝ≥0), ∀ x, (c • A) x ≤ onAllDigits δ := by
  obtain ⟨r, r_pos, le⟩ := exists_smul_le ⟨one_div_pos.2 (NeZero.pos 𝔥), hA⟩
  have below (x) : r • A x ≤ onAllDigits (parameter p 𝔥) := by
    simpa using IsInRange.le_add (c' := 0) ((hA x).smul r) (by simpa using le x)
  let ε := 𝔥 / (p : ℝ≥0) ^ n
  refine ⟨ε * r, by positivity [NeZero.pos 𝔥, NeZero.pos p], fun x => ?_⟩
  calc (ε * r) • A x = ε • r • A x := mul_smul ..
    _ ≤ ε • onAllDigits (parameter p 𝔥) := by grw [below]
    _ = onAllDigits δ := rfl

local notation "𝐱" => P.taylorFlag S
local notation "G" => S.splitting δ (p ^ n • P.order)

section Orbit

local notation "𝐦" => 𝔥 • onAllDigits (parameter p 𝔥)
local notation "u" => ζ fun x => (P.order x : ℝ≥0) • 𝐦
local notation "η" => Splitting.orbitHNFiltration (G hE) (𝐱 A (OnePoint.some 1) E)

theorem splitting_up : (G hE).up = u E := by
  simp only [splitting, Pi.smul_apply, smul_eq_mul, mul_comm (p ^ n), mul_smul, pow_smul_unit,
    Nat.cast_smul_eq_nsmul]
  rfl

variable [NeZero n] (small : ∀ x, A x ≤ onAllDigits ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥))
include small

theorem hasOrbit : (G hE).HasOrbit (𝐱 A (.some 1) E) := by
  obtain ⟨Z, hZ⟩ := exists_family_eq (S.piFiltration_mono (n := n) small)
  obtain ⟨_, h⟩ := exists_isTeichmullerAction_unit n S
  rw [taylorFlag, ← hZ, ← family_map_chart]
  exact (h.hasOrbit _).splitting hE

include interlaced

theorem orbitMap_chart
    (eq : frame (s.map ZMod.cast : OnePoint K) • ((t : K) : OnePoint K) = (t' : K)) :
    (G (hE.comp_equiv (P.chart s))).orbitMap t (𝐱 A (.some 1) (P.chart s ∘ E)) =
      (G hE).orbitMap t' (𝐱 A (.some 1) E) := by
  obtain ⟨Z, hZ⟩ := exists_family_eq (S.piFiltration_mono (n := n) small)
  obtain ⟨_, h⟩ := exists_isTeichmullerAction_unit n S
  let Z₁ := Z.map (P.formAction (frame (.some 1)).val)
  let N (t) := orbitMap (p ^ n • P.order) t Z₁
  have flag : 𝐱 A (.some 1) = Z₁.family := by rw [family_map_chart, hZ]
  have moved : (N t).map (P.formAction (frame s).val) = N t' :=
    map_chart_orbitMap interlaced s h hZ eq
  calc _ = (N t).family (P.chart s ∘ E) := by rw [flag, family_orbitMap_apply]
    _ = (N t').family E := by rw [← moved, family_map_chart, comap_apply _ _ _ hE]
    _ = _ := by rw [flag, family_orbitMap_apply]

theorem inner_le_inner_taylorFlag_one (ha : P.IsChain (· ≤ ·) a) (hd : P.IsChain (· ≤ ·) d) :
    ⟪ζ A, ζ (a + d)⟫ ≤ ⟪𝐱 A (.some 1), ζ (a + d ∘ P.rev)⟫ := by
  set y := 𝐱 A (.some 1)
  have fixed : y.comap (P.chart .infty) (.of_bijective (P.chart _).bijective) = y :=
    ext fun E hE => by
      rw [comap_apply _ _ _ hE, ← hasOrbit hE small, ← hasOrbit (hE.comp_equiv _) small]
      exact orbitMap_chart interlaced .infty hE small
        (by simp [OnePoint.smul_some_eq_ite, val_frame])
  have reversed : ⟪y, ζ (d ∘ P.rev)⟫ = ⟪y, ζ d⟫ := by
    nth_rw 1 [← fixed, ← taylorFlag_infty]
    exact inner_comap ..
  calc _ = ⟪y, ζ a⟫ + ⟪y, ζ (d ∘ P.rev)⟫ := by
        rw [reversed, inner_taylorFlag_of_le ha, inner_taylorFlag_of_le hd, inner_piFiltration_add]
    _ ≤ _ := by grw [inner_add_inner_le, piFiltration_add]

theorem le_localParabolicDegree_orbitHNFiltration (ha : P.IsChain (· ≤ · + 𝐦) a)
    (hd : P.IsChain (· ≤ ·) d) :
    ⟪ζ A, ζ (a + d)⟫ ≤ localParabolicDegree (s.map ZMod.cast) (𝐱 (a + d ∘ P.rev) s E) η := by
  set b := fun x => (P.order x : ℝ≥0) • 𝐦
  have rise (c) (l : Fin P.r) : b (P.coord (c, l.succ)) = b (P.coord (c, l.castSucc)) + 𝐦 := by
    simp [b, add_smul]
  have hb : P.IsChain (· ≤ ·) b := fun i => by simp [rise]
  have increasing : P.IsChain (· ≤ ·) (a + b) := fun i =>
    (add_le_add (ha i) le_rfl).trans_eq (by rw [Pi.add_apply, rise, add_assoc, add_comm (b _)])
  let L := P.chart s ∘ E
  have hL : Uniform L := hE.comp_equiv _
  set c := a + d ∘ P.rev
  set y := 𝐱 A (.some 1)
  let g := frame (s.map ZMod.cast : OnePoint K)
  calc _ = ⟪ζ A, ζ (a + b + d)⟫ - ⟪ζ A, ζ b⟫ := by simp [inner_piFiltration_add, add_right_comm]
    _ ≤ ⟪y, ζ (c + b)⟫ - ⟪y, ζ b⟫ := by
        grw [inner_le_inner_taylorFlag_one interlaced small increasing hd, add_right_comm,
          inner_taylorFlag_of_le hb]
    _ = ⟪ζ c L ∔ (G hL).up, y L⟫ - ⟪(G hL).up, y L⟫ := by
        rw [splitting_up, ← CenteredFamily.add_apply, inner_apply, inner_apply, piFiltration_add,
          inner_comm y, inner_comm y]
    _ ≤ localParabolicDegree (g • ((0 : K) : OnePoint K)) (ζ c L) η :=
        (hasOrbit hL small).inner_sub_inner_le_localParabolicDegree _
          (fun _ _ => orbitMap_chart interlaced s hE small) (splits_piFiltration ..)
    _ = _ := by
        simp [g, frame_smul_zero, L, y, hE]

theorem ForcesLocalParabolicDegree.mul_le_localParabolicDegree
    (touches : P.ForcesLocalParabolicDegree A C β) (hA : ∀ x, IsInRange p 𝔥 n (A x))
    (hC : ∀ x, IsInRange p 𝔥 n (C x)) :
    𝔥 * β ≤ localParabolicDegree (s.map ZMod.cast) ((𝔥 • 𝐱 C s) E) η := by
  obtain ⟨C', D, rfl, gaps, rises, le⟩ := touches
  have inside (x) : IsInRange p 𝔥 n (C' x) := (hC x).of_le (by simp)
  have drops : P.IsChain (· ≤ · + 𝐦) (𝔥 • C') := fun i =>
    (smul_le_smul_of_nonneg_left (a := 𝔥) ((inside _).le_add (gaps i)) zero_le).trans_eq
      (smul_add ..)
  have grows : P.IsChain (· ≤ ·) (𝔥 • D) := fun i j μ => mul_le_mul_right (rises i j μ) _
  calc _ ≤ 𝔥 * (⟪ζ A, ζ C'⟫ + ⟪ζ A, ζ D⟫) := by
        grw [le, inner_piFiltration_eq hA, inner_piFiltration_eq hA]
    _ = ⟪ζ A, ζ (𝔥 • C' + 𝔥 • D)⟫ := by
        rw [← smul_add, piFiltration_smul, CatZeroCone.inner_smul_right, inner_piFiltration_add]
    _ ≤ localParabolicDegree (s.map ZMod.cast) (𝐱 (𝔥 • C' + (𝔥 • D) ∘ P.rev) s E) η :=
        le_localParabolicDegree_orbitHNFiltration interlaced s hE small drops grows
    _ = _ := by rw [Pi.smul_comp, ← smul_add, taylorFlag, piFiltration_smul, comap_smul]

theorem fibre_orbitHNFiltration : (η).fibre (s.map ZMod.cast) = 𝐱 A s E := by
  have low (x j μ) : A x j μ ≤ (𝔥 • parameter p 𝔥) μ :=
    calc _ ≤ (δ) μ := small x j μ
      _ ≤ (p ^ n • δ) μ := le_self_nsmul zero_le (NeZero.ne (p ^ n))
      _ = _ := by rw [pow_smul_unit]
  have gaps : P.IsChain (· ≤ · + 𝐦) A := fun _ j μ => (low _ j μ).trans le_add_self
  have full : ⟪ζ A, ζ A⟫ ≤ localParabolicDegree (s.map ZMod.cast) (𝐱 A s E) η := by
    simpa using le_localParabolicDegree_orbitHNFiltration interlaced s hE small gaps (d := 0)
      fun _ => le_rfl
  have length (t) : ‖𝐱 A t E‖ = ‖ζ A‖ := by rw [norm_apply, norm_comap]
  have short : ‖η‖ ≤ ‖𝐱 A s E‖ := by grw [Splitting.norm_orbitHNFiltration_le, length, length]
  exact fibre_eq_of_le_localParabolicDegree short (by rwa [length, ← inner_self])

theorem degree_orbitHNFiltration_le (hA : ∀ x, IsInRange p 𝔥 n (A x)) :
    (η).degree ≤ 𝔥 * P.orbitDegreeBound A := by
  let ω := onAllDigits (parameter p 𝔥)
  let b (x) := (P.order x : ℝ≥0) • ω
  have linear (x j μ) (ne : A x j μ ≠ 0) : (ω j μ : ℝ) = μ := parameter_apply ((hA x).mem_box ne).2
  have bound : P.orbitDegreeBound A = profileInner (A ∘ P.rev) b - profileInner A b := by
    rw [orbitDegreeBound_eq linear, profileInner, ← Equiv.sum_comp P.rev]
    simp [profileInner, b]
  have at_zero : (η).fibre (0 : K) = ζ A E := by
    simpa [taylorFlag_zero] using fibre_orbitHNFiltration interlaced (.some 0) hE small
  have at_infty : (η).fibre .infty = ζ (A ∘ P.rev) E := by
    simpa [taylorFlag_infty] using fibre_orbitHNFiltration interlaced .infty hE small
  calc _ ≤ localParabolicDegree (0 : K) (G hE).down η + localParabolicDegree .infty (G hE).up η :=
        (Splitting.degreeLE_add_localParabolicDegree (hasOrbit hE small)).degree_le
    _ ≤ -⟪ζ A E, (G hE).up⟫ + ⟪ζ (A ∘ P.rev) E, (G hE).up⟫ := by
        grw [localParabolicDegree_le_inner_fibre, localParabolicDegree_le_inner_fibre, at_zero,
          at_infty, (splits_piFiltration hE A).inner_eq_neg (G hE).isOpposite]
    _ = ⟪ζ (A ∘ P.rev), ζ (𝔥 • b)⟫ - ⟪ζ A, ζ (𝔥 • b)⟫ := by
        simp only [splitting_up, inner_apply, neg_add_eq_sub, smul_comm _ 𝔥]
        rfl
    _ = _ := by
        rw [inner_piFiltration_eq hA, inner_piFiltration_eq (A := A ∘ P.rev) fun _ => hA _,
          profileInner_smul_right, profileInner_smul_right, bound, mul_sub]

end Orbit

theorem le_inner_taylorFlag_fibre_hnFiltration [NeZero n] [NeZero 𝔥]
    (interlaced : P.IsChain Interlaced A)
    (hA : ∀ x, IsInRange p 𝔥 n (A x)) {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {s : ι → OnePoint (ZMod (p ^ n))} (nodes : ∀ i, ν i = (s i).map ZMod.cast) {C b : ι → _}
    (touches : ∀ i, P.ForcesLocalParabolicDegree A (C i) (b i))
    (hC : ∀ i x, IsInRange p 𝔥 n (C i x)) (t) :
    ∑ i, b i - P.orbitDegreeBound A ≤ ⟪P.taylorFlag S A t,
      hnFibreInUnit 𝔥 ν (fun i => P.taylorFlag S (C i) (s i)) (t.map ZMod.cast)⟫ := by
  wlog small : ∀ x, A x ≤ onAllDigits δ generalizing A b with claim
  · obtain ⟨c, c_pos, scaled_small⟩ := exists_smul_le_unit hA
    set y := hnFibreInUnit 𝔥 ν (fun i => P.taylorFlag S (C i) (s i)) (t.map ZMod.cast)
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 c_pos)
    calc _ = ∑ i, c * b i - P.orbitDegreeBound (c • A) := by
          rw [orbitDegreeBound_smul, mul_sub, Finset.mul_sum]
      _ ≤ ⟪P.taylorFlag S (c • A) t, y⟫ :=
          claim (fun i => (interlaced i).smul c) (fun x => (hA x).smul c)
            (fun i => (touches i).smul c) scaled_small
      _ = c * ⟪P.taylorFlag S A t, y⟫ := by
          rw [taylorFlag, piFiltration_smul, comap_smul, CatZeroCone.inner_smul_left]
  rw [CatZeroCone.inner_smul_right, NNReal.coe_inv, le_inv_mul_iff₀ (mod_cast NeZero.pos 𝔥)]
  let E := uniformVariable (σ → ZMod (p ^ n))
  have hE : Uniform E := uniform_uniformVariable _
  let grading := S.splitting δ (p ^ n • P.order) hE
  let η := grading.orbitHNFiltration (P.taylorFlag S A (.some 1) E)
  set m := fun i => 𝔥 • P.taylorFlag S (C i) (s i)
  have contacts (i) : 𝔥 * b i ≤ localParabolicDegree (ν i) (m i E) η :=
    nodes i ▸ (touches i).mul_le_localParabolicDegree interlaced (s i) hE small hA (hC i)
  have degree : η.degree ≤ 𝔥 * P.orbitDegreeBound A :=
    degree_orbitHNFiltration_le interlaced hE small hA
  calc 𝔥 * (∑ i, b i - P.orbitDegreeBound A) ≤ parabolicDegree ν (m · E) η := by
        grw [parabolicDegree, ← contacts, degree, ← Finset.mul_sum, mul_sub]
    _ ≤ ⟪η, hnFiltration ν (m · E)⟫ :=
        parabolicDegree_le_inner_hnFiltration _ _ (isGradientOn_hnFiltration _ _).mem
    _ ≤ ⟪η.fibre (t.map ZMod.cast), (hnFiltration ν (m · E)).fibre (t.map ZMod.cast)⟫ := by
        grw [inner_hnFiltration_le_inner_fibre]
    _ = _ := by
        rw [fibre_orbitHNFiltration interlaced t hE small, ← fibre_hnFiltration_apply _ _ _ hE,
          inner_apply]

end PolynomialCoords

end ModP.SpectralMeasure
