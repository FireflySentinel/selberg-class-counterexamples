module

public import New.ModP.SpectralMeasure.Orbit.Subspaces

@[expose] public section

open Function Discrete CatZeroCone ParabolicBundle RealFiltration ModP.DigitProfile
  MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily

variable {p n : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {δ : Profile}

local notation "K" => 𝔽̄_[p]

theorem _root_.ParabolicBundle.fibre_hnFiltration_swap {Y : Type*} [CatZeroCone Y]
    [WeightCone K W.M Y] (x y z : Y) {s t : K} (sum : s + t = 1) :
    (hnFiltration (zeroOneInfty K) ![y, x, z]).fibre t =
      (hnFiltration (zeroOneInfty K) ![x, y, z]).fibre s := by
  have data : ![y, x, z] = (![x, y, z] <| Equiv.swap 0 1 ·) :=
    (Matrix.cons_cons_comp_swap_zero_one ..).symm
  have point : -1 * t + 1 = s := by linear_combination -sum
  rw [data, fibre_hnFiltration_comp_equiv _ _ (neg_ne_zero.2 one_ne_zero) 1, point]
  simp [Fin.forall_fin_succ, coe_zeroOneInfty, Equiv.swap_apply_def]

open Matrix ValuedModule MetricLattice IsSelfAbsorbing

variable {c : ZMod (p ^ n)} {ϱ : ℝ≥0} {s t : 𝔽̄_[p]ˣ}

local notation "R" => ZMod (p ^ n)
local notation "ζ" a:max => S.piFiltration n (onAllDigits ∘ a)

local notation "V" => S.filtration n (onAllDigits δ)

omit [Fact p.Prime] in

theorem isBalanced_vecMul_col (c : R) :
    IsBalanced (replicateCol Unit ![1, c]).vecMulLinear.toAddMonoidHom :=
  .of_surjective_addMonoidHom _ fun v => ⟨![v (), 0], by simp [funext_iff, vecHead]⟩

variable (S δ c) in

def line : (S.characters n δ).Sub (Fin 2) := .map (replicateCol Unit ![1, c]) ⊤

@[simp] theorem mem_line {a} : a ∈ S.line δ c ↔ c • a 0 = a 1 := by
  trans ∃ u, u = a 0 ∧ c • u = a 1
  · simp [line, Sub.mem_map, funext_iff, onTuples_apply, (Equiv.funUnique ..).exists_congr_left]
  · exact exists_eq_left

local notation "ℓ" c:max => Sub.family (S.line δ c)
local notation "N" => orbitMap ![0, 1]
local notation "h" t:max =>
  LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty K) ![ℓ 0, ℓ c, ζ ![0, δ]]) (t : K)

theorem family_line : ℓ c = (ζ fun _ => δ).comap _ (isBalanced_vecMul_col c) := by
  rw [line, family_map_eq_comap, family_top]
  rfl

theorem line_leAlong_iff {Θ : Type} [Finite Θ] [Nonempty Θ] {f : Θ → Fin 2 → R}
    {y : CenteredFamily W.M.Filtration Θ} :
    (ℓ c).LeAlong f y ↔ LeAlong (fun d => f d 0 + c * f d 1) V y := by
  rw [family_line, ← restrict_eq_comap, restrict_leAlong_iff, piFiltration_leAlong_iff]
  simp [vecMul, dotProduct, mul_comm]

theorem family_line_zero : ℓ 0 = ζ ![δ, 0] := by
  rw [family_line, ← S.piFiltration_comp_comap (σ := Fin 2) (.punit 0)
    (by simp [Embedding.punit, DigitProfile.ext_iff])]
  congr 1
  ext
  simp [Embedding.punit, vecMul, dotProduct]

variable (le : ∀ μ, δ μ ≤ ϱ)
include le

local notation "T" => ζ fun _ => δ
local notation "T'" => ζ fun _ => ϱ • 1 - δ

theorem splits_line : Splits T T' (ℓ c) := by
  let U := ζ fun _ : Unit => δ
  have seen (γ) : ⟪U, ζ fun _ => γ⟫ ≤ ⟪ℓ c, ζ fun _ => γ⟫ := by
    rw [family_line]
    exact (piFiltration_onAllDigits_leAlong (by simp)).inner_le_inner_comap le_self _
  exact .of_le <| calc ⟪ℓ c, T ∔ T'⟫
    _ = ⟪U, T ∔ T'⟫ := by
        simp [piFiltration_coneAdd_sub, le, family_line, U, CatZeroCone.inner_smul_right]
    _ = ⟪U, T⟫ + ⟪U, T'⟫ := by rw [← piFiltration_add, inner_piFiltration_add]
    _ ≤ ⟪ℓ c, T⟫ + ⟪ℓ c, T'⟫ := add_le_add (seen _) (seen _)

theorem family_orbitMap_line : (N t (S.line δ c)).family ∔ ϱ • 1 = h t ∔ T' := by
  let z := ![ℓ 0, ℓ c, ζ ![0, δ]]
  have splits : ∀ v, Splits T T' (z v)
    | 0 | 1 => splits_line le
    | 2 => by simp [z, Splits, ← piFiltration_add, inner_piFiltration_add]
  have masses : ⟪h t, T ∔ T'⟫ = ∑ v, ⟪z v, T ∔ T'⟫ := by
    simp only [piFiltration_coneAdd_sub fun _ => le, CatZeroCone.inner_smul_right, z,
      inner_fibre_hnFiltration_one, Finset.mul_sum]
  have bound : ∀ i μ, (![0, 1] i • δ) μ ≤ ϱ := by simp [le]
  have weights (i) : ![0, 1] i • δ = ![0, δ] i := by fin_cases i <;> simp
  have first : (ζ fun i => ϱ • 1 - ![0, δ] i) = ℓ 0 ∔ T' := by
    rw [family_line_zero, ← piFiltration_add]
    congr 1 with i
    fin_cases i <;> simp [le]
  calc _ = (hnFiltration (zeroOneInfty K) ![ℓ 0 ∔ T', ℓ c, ζ ![0, δ]]).fibre (t : K) := by
        simp only [family_orbitMap_coneAdd bound, weights, first]
    _ = _ := fibre_hnFiltration_triple_coneAdd splits masses

omit le

theorem reflection_mem_hom (sum : (s : K) + t = 1) :
    !![1, 0; c, -1] ∈ (N t (S.line δ c)).hom (N s (S.line δ c)) := by
  obtain ⟨ϱ, le⟩ := δ.exists_upper_bound
  have fibres : (h t).LeAlong !![1, 0; c, -1].vecMulLinear (h s) := by
    rw [← fibre_hnFiltration_swap _ _ _ sum]
    exact .fibre_hnFiltration _ _ fun
      | 0 | 1 => mem_hom_iff_leAlong.1 <| Sub.mem_hom.2 fun a mem => by
        simp [onTuples_apply, ← mem_line.1 mem]
      | 2 => piFiltration_onAllDigits_leAlong fun i j _ μ => by
        fin_cases i <;> fin_cases j <;> simp_all
  refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
  rw [family_orbitMap_line le, family_orbitMap_line le]
  exact fibres.leAlong_coneAdd (piFiltration_onAllDigits_leAlong (by simp))

local notation "ℙ" => OnePoint.primeFieldPoint p

theorem fibre_one_leAlong (rounded : (leastSaturating V).LeAlong (AddMonoidHom.mulLeft c) V) :
    (h (1 : Kˣ)).LeAlong (fun d => ![-c * d, d]) V := by
  have saturates : Saturates ℙ (multiples p (.mulLeft c)) V V :=
    saturates_leastSaturating.mono_right rounded
  let y := translates (multiples p (.mulLeft c)) V 0 V
  let e : R × R →+ Fin 2 → R := .pi ![.fst R R, .snd R R]
  have line (a : ZMod p) : (ℓ (a.val • c)).LeAlong e (y a) :=
    line_leAlong_iff.2 (le_self.shear_right .zero (by simp [e, mul_assoc]))
  have among : ∀ k, (![ℓ 0, ℓ c, ζ ![0, δ]] k).LeAlong e (y (zeroOneInfty (ZMod p) k))
    | 0 => by simpa using! line 0
    | 1 => by simpa [ZMod.val_one] using! line 1
    | 2 => piFiltration_leAlong_iff.2 fun
      | 0 => S.filtration_zero ▸ .zero_left
      | 1 => le_self.prod_snd
  have fewer : (h (1 : Kˣ)).LeAlong e ((hnFiltration ℙ y).fibre (ℙ (.some 1))) := by
    have nodes : zeroOneInfty K = (zeroOneInfty (ZMod p)).trans ℙ :=
      DFunLike.ext _ _ fun k => (map_zeroOneInfty (ZMod.castHom (dvd_refl p) K) k).symm
    have one : ℙ (.some 1) = .some 1 := (DFunLike.congr_fun nodes 1).symm
    rw [one, nodes]
    exact .fibre_hnFiltration_of_embedding _ _ _ among
  have graph : ((hnFiltration ℙ y).fibre (ℙ (.some 1))).LeAlong (fun d => (-c * d, d)) V := by
    rw [saturates.fibre_hnFiltration_eq]
    exact LeAlong.zero.shear_left le_self (by simp [ZMod.val_one])
  exact (fewer.trans graph).congr (by simp [e, funext_iff])

theorem hasOrbit_line (rounded : (leastSaturating V).LeAlong (AddMonoidHom.mulLeft c) V) :
    HasOrbit (S.line δ c) ![0, 1] := by
  let J : Matrix Unit (Fin 2) R := of fun _ => ![-c, 1]
  have along : (h (1 : Kˣ)).LeAlong J.vecMulLinear T :=
    ((fibre_one_leAlong rounded).piFiltration (α := ())).congr
      (by simp [J, funext_iff, vecMul, dotProduct, mul_comm])
  obtain ⟨ϱ, le⟩ := δ.exists_upper_bound
  have killed : J ∈ (N 1 (S.line δ c)).hom ⊥ := by
    refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
    rw [family_orbitMap_line le, family_bot, zero_coneAdd, ← piFiltration_coneAdd_sub fun _ => le]
    exact along.leAlong_coneAdd (piFiltration_onAllDigits_leAlong (by simp))
  have below : N 1 (S.line δ c) ≤ S.line δ c := Sub.le_def.2 fun a mem => mem_line.2 <| by
    simpa [J, funext_iff, onTuples_apply, neg_add_eq_zero] using Sub.mem_hom.1 killed a mem
  exact .of_le below (by simpa)

end ModP.SpectralMeasure
