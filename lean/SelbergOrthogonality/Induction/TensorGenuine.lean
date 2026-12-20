module

public import SelbergOrthogonality.Induction.TensorRep
public import SelbergOrthogonality.Induction.PadicBridge
public import SelbergOrthogonality.Statement.GenuineDefs

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open scoped Classical
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local Selberg.Automorphic.Arch

namespace Selberg.Induction

section PreHilbertTensorSpace

def posHermitianOfInner (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    PosHermitian E where
  toFun x y := @inner ℂ E _ y x
  add_left x y z := inner_add_right z x y
  smul_left c x y := inner_smul_right y x c
  conj_symm x y := (inner_conj_symm x y).symm
  self_im x := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖x‖ : ℂ) ^ 2).im = 0
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  self_re_nonneg x := by
    change 0 ≤ RCLike.re (@inner ℂ E _ x x)
    rw [inner_self_eq_norm_sq]
    exact sq_nonneg _
  self_pos x hx := by
    change 0 < RCLike.re (@inner ℂ E _ x x)
    rw [inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)

theorem posHermitianOfInner_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) :
    (posHermitianOfInner E).toFun x y = @inner ℂ E _ y x := rfl

structure PreHilbertTensor
    {E₁ E₂ : Type} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    (H₁ : PosHermitian E₁) (H₂ : PosHermitian E₂) where
  val : TensorProduct ℂ E₁ E₂

namespace PreHilbertTensor

variable {E₁ E₂ : Type} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
  {H₁ : PosHermitian E₁} {H₂ : PosHermitian E₂}

@[ext]
theorem ext {u v : PreHilbertTensor H₁ H₂} (h : u.val = v.val) : u = v := by
  cases u; cases v; exact congrArg PreHilbertTensor.mk h

instance : Zero (PreHilbertTensor H₁ H₂) := ⟨⟨0⟩⟩
instance : Add (PreHilbertTensor H₁ H₂) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg (PreHilbertTensor H₁ H₂) := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub (PreHilbertTensor H₁ H₂) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : SMul ℂ (PreHilbertTensor H₁ H₂) := ⟨fun c u => ⟨c • u.val⟩⟩

instance : AddCommGroup (PreHilbertTensor H₁ H₂) where
  add_assoc u v w := ext (add_assoc u.val v.val w.val)
  zero_add u := ext (zero_add u.val)
  add_zero u := ext (add_zero u.val)
  neg_add_cancel u := ext (neg_add_cancel u.val)
  add_comm u v := ext (add_comm u.val v.val)
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.val v.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (PreHilbertTensor H₁ H₂) where
  one_smul u := ext (one_smul ℂ u.val)
  mul_smul c₁ c₂ u := ext (mul_smul c₁ c₂ u.val)
  smul_zero c := ext (smul_zero c)
  smul_add c u v := ext (smul_add c u.val v.val)
  add_smul c₁ c₂ u := ext (add_smul c₁ c₂ u.val)
  zero_smul u := ext (zero_smul ℂ u.val)

@[instance_reducible]
def innerCore (H₁ : PosHermitian E₁) (H₂ : PosHermitian E₂) :
    InnerProductSpace.Core ℂ (PreHilbertTensor H₁ H₂) where
  inner u v := (tensorProductHermitian H₁ H₂).toFun v.val u.val
  conj_inner_symm u v := ((tensorProductHermitian H₁ H₂).conj_symm u.val v.val).symm
  re_inner_nonneg u := (tensorProductHermitian H₁ H₂).self_re_nonneg u.val
  definite u hu := by
    apply ext
    by_contra hne
    have hpos : 0 < ((tensorProductHermitian H₁ H₂).toFun u.val u.val).re :=
      (tensorProductHermitian H₁ H₂).self_pos u.val hne
    rw [hu, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  add_left u v w := (tensorProductHermitian H₁ H₂).add_right w.val u.val v.val
  smul_left u v c := (tensorProductHermitian H₁ H₂).smul_right c v.val u.val

instance : NormedAddCommGroup (PreHilbertTensor H₁ H₂) :=
  (innerCore H₁ H₂).toNormedAddCommGroup

instance : InnerProductSpace ℂ (PreHilbertTensor H₁ H₂) :=
  InnerProductSpace.ofCore (innerCore H₁ H₂).toCore

theorem norm_sq_eq (u : PreHilbertTensor H₁ H₂) :
    ‖u‖ ^ 2 = ((tensorProductHermitian H₁ H₂).toFun u.val u.val).re := by
  have h := @inner_self_eq_norm_sq ℂ (PreHilbertTensor H₁ H₂) _ _ _ u
  exact h.symm

theorem inner_tmul (x₁ x₂ : E₁) (φ₁ φ₂ : E₂) :
    @inner ℂ (PreHilbertTensor H₁ H₂) _ ⟨x₂ ⊗ₜ[ℂ] φ₂⟩ ⟨x₁ ⊗ₜ[ℂ] φ₁⟩ =
      H₁.toFun x₁ x₂ * H₂.toFun φ₁ φ₂ :=
  tensorProductHermitian_tmul H₁ H₂ x₁ x₂ φ₁ φ₂

theorem norm_tmul (x : E₁) (φ : E₂) :
    ‖(⟨x ⊗ₜ[ℂ] φ⟩ : PreHilbertTensor H₁ H₂)‖ =
      Real.sqrt (H₁.toFun x x).re * Real.sqrt (H₂.toFun φ φ).re := by
  have hsq : ‖(⟨x ⊗ₜ[ℂ] φ⟩ : PreHilbertTensor H₁ H₂)‖ ^ 2 =
      (Real.sqrt (H₁.toFun x x).re * Real.sqrt (H₂.toFun φ φ).re) ^ 2 := by
    rw [norm_sq_eq, tensorProductHermitian_tmul, Complex.mul_re,
      H₁.self_im x, H₂.self_im φ, mul_zero, sub_zero, mul_pow,
      Real.sq_sqrt (H₁.self_re_nonneg x), Real.sq_sqrt (H₂.self_re_nonneg φ)]
  have hnn : 0 ≤ Real.sqrt (H₁.toFun x x).re * Real.sqrt (H₂.toFun φ φ).re :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (⟨x ⊗ₜ[ℂ] φ⟩ : PreHilbertTensor H₁ H₂)]

theorem norm_tmul_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) (x : E) (φ : E₂) :
    ‖(⟨x ⊗ₜ[ℂ] φ⟩ : PreHilbertTensor (posHermitianOfInner E) H₂)‖ =
      ‖x‖ * Real.sqrt (H₂.toFun φ φ).re := by
  rw [norm_tmul, posHermitianOfInner_apply]
  have hre : (@inner ℂ E _ x x).re = ‖x‖ ^ 2 := @inner_self_eq_norm_sq ℂ E _ _ _ x
  rw [hre, Real.sqrt_sq (norm_nonneg x)]

def embedRight {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) (φ : E₂) :
    E →L[ℂ] PreHilbertTensor (posHermitianOfInner E) H₂ :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨x ⊗ₜ[ℂ] φ⟩
      map_add' := fun x y => ext (TensorProduct.add_tmul x y φ)
      map_smul' := fun c x => ext (TensorProduct.smul_tmul' c x φ) }
    (Real.sqrt (H₂.toFun φ φ).re)
    fun x => by
      change ‖(⟨x ⊗ₜ[ℂ] φ⟩ : PreHilbertTensor (posHermitianOfInner E) H₂)‖ ≤ _
      rw [norm_tmul_inner, mul_comm]

def liftLeftAct {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) (ρ : GL (Fin n) ℝ → E →ₗ[ℂ] E) (g : GL (Fin n) ℝ) :
    PreHilbertTensor (posHermitianOfInner E) H₂ →ₗ[ℂ]
      PreHilbertTensor (posHermitianOfInner E) H₂ where
  toFun u := ⟨TensorProduct.map (ρ g) LinearMap.id u.val⟩
  map_add' u v := ext (map_add _ u.val v.val)
  map_smul' c u := ext (map_smul _ c u.val)

theorem liftLeftAct_tmul {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) (ρ : GL (Fin n) ℝ → E →ₗ[ℂ] E) (g : GL (Fin n) ℝ) (x : E) (φ : E₂) :
    liftLeftAct H₂ ρ g ⟨x ⊗ₜ[ℂ] φ⟩ = ⟨ρ g x ⊗ₜ[ℂ] φ⟩ := rfl

theorem liftLeftAct_one {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) {ρ : GL (Fin n) ℝ → E →ₗ[ℂ] E}
    (h1 : ∀ x : E, ρ 1 x = x) (u : PreHilbertTensor (posHermitianOfInner E) H₂) :
    liftLeftAct H₂ ρ 1 u = u := by
  cases u with | mk t =>
  apply ext
  change TensorProduct.map (ρ 1) LinearMap.id t = t
  induction t using TensorProduct.inductionOn with
  | tmul x φ => simp [h1 x]
  | add a b ha hb => rw [map_add, ha, hb]

theorem liftLeftAct_mul {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) {ρ : GL (Fin n) ℝ → E →ₗ[ℂ] E}
    (hmul : ∀ (g₁ g₂ : GL (Fin n) ℝ) (x : E), ρ (g₁ * g₂) x = ρ g₁ (ρ g₂ x))
    (g₁ g₂ : GL (Fin n) ℝ) (u : PreHilbertTensor (posHermitianOfInner E) H₂) :
    liftLeftAct H₂ ρ (g₁ * g₂) u = liftLeftAct H₂ ρ g₁ (liftLeftAct H₂ ρ g₂ u) := by
  cases u with | mk t =>
  apply ext
  change TensorProduct.map (ρ (g₁ * g₂)) LinearMap.id t =
    TensorProduct.map (ρ g₁) LinearMap.id (TensorProduct.map (ρ g₂) LinearMap.id t)
  induction t using TensorProduct.inductionOn with
  | tmul x φ => simp [hmul g₁ g₂ x]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem liftLeftAct_inner {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) {ρ : GL (Fin n) ℝ → E →ₗ[ℂ] E}
    (hnorm : ∀ (g : GL (Fin n) ℝ) (x : E), ‖ρ g x‖ = ‖x‖)
    (g : GL (Fin n) ℝ) (u v : PreHilbertTensor (posHermitianOfInner E) H₂) :
    @inner ℂ (PreHilbertTensor (posHermitianOfInner E) H₂) _
      (liftLeftAct H₂ ρ g u) (liftLeftAct H₂ ρ g v) =
      @inner ℂ (PreHilbertTensor (posHermitianOfInner E) H₂) _ u v := by
  let ug : E →ₗᵢ[ℂ] E := ⟨ρ g, hnorm g⟩
  cases u with | mk t₂ =>
  cases v with | mk t₁ =>
  change (tensorProductHermitian (posHermitianOfInner E) H₂).toFun
    (TensorProduct.map (ρ g) LinearMap.id t₁)
    (TensorProduct.map (ρ g) LinearMap.id t₂) =
    (tensorProductHermitian (posHermitianOfInner E) H₂).toFun t₁ t₂
  induction t₁ using TensorProduct.inductionOn with
  | tmul x₁ φ₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul x₂ φ₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, tensorProductHermitian_tmul,
        posHermitianOfInner_apply]
      congr 1
      exact ug.inner_map_map x₂ x₁
    | add a b ha hb =>
      simp only [map_add, (tensorProductHermitian (posHermitianOfInner E) H₂).add_right, ha, hb]
  | add a b ha hb =>
    simp only [map_add, (tensorProductHermitian (posHermitianOfInner E) H₂).add_left, ha, hb]

theorem liftLeftAct_norm {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) {ρ : GL (Fin n) ℝ → E →ₗ[ℂ] E}
    (hnorm : ∀ (g : GL (Fin n) ℝ) (x : E), ‖ρ g x‖ = ‖x‖)
    (g : GL (Fin n) ℝ) (u : PreHilbertTensor (posHermitianOfInner E) H₂) :
    ‖liftLeftAct H₂ ρ g u‖ = ‖u‖ := by
  have hsq : ‖liftLeftAct H₂ ρ g u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ (PreHilbertTensor (posHermitianOfInner E) H₂) _ _ _,
      ← @inner_self_eq_norm_sq ℂ (PreHilbertTensor (posHermitianOfInner E) H₂) _ _ _,
      liftLeftAct_inner H₂ hnorm g u u]
  nlinarith [norm_nonneg (liftLeftAct H₂ ρ g u), norm_nonneg u]

theorem liftLeftAct_continuous {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) {ρ : GL (Fin n) ℝ → E →ₗ[ℂ] E}
    (hcont : ∀ x : E, Continuous fun g : GL (Fin n) ℝ => ρ g x)
    (u : PreHilbertTensor (posHermitianOfInner E) H₂) :
    Continuous fun g : GL (Fin n) ℝ => liftLeftAct H₂ ρ g u := by
  cases u with | mk t =>
  induction t using TensorProduct.inductionOn with
  | tmul x φ =>
    exact (embedRight H₂ φ).continuous.comp (hcont x)
  | add a b ha hb =>
    have heq : (fun g : GL (Fin n) ℝ =>
        liftLeftAct H₂ ρ g (⟨a + b⟩ : PreHilbertTensor (posHermitianOfInner E) H₂)) =
        fun g => liftLeftAct H₂ ρ g ⟨a⟩ + liftLeftAct H₂ ρ g ⟨b⟩ := by
      funext g
      exact ext (map_add _ a b)
    rw [heq]
    exact ha.add hb

theorem liftLeftAct_smul {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H₂ : PosHermitian E₂) {ρ : GL (Fin n) ℝ → E →ₗ[ℂ] E}
    {g : GL (Fin n) ℝ} {χ : ℂ} (hχ : ∀ x : E, ρ g x = χ • x)
    (u : PreHilbertTensor (posHermitianOfInner E) H₂) :
    liftLeftAct H₂ ρ g u = χ • u := by
  cases u with | mk t =>
  apply ext
  change TensorProduct.map (ρ g) LinearMap.id t = χ • t
  induction t using TensorProduct.inductionOn with
  | tmul x φ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hχ x, TensorProduct.smul_tmul']
  | add a b ha hb =>
    rw [map_add, ha, hb, smul_add]

end PreHilbertTensor

theorem tensorProduct_map_injective_left {M₁ M₂ N : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup N] [Module ℂ N]
    {f : M₁ →ₗ[ℂ] M₂} (hf : Function.Injective f) :
    Function.Injective (TensorProduct.map f (LinearMap.id : N →ₗ[ℂ] N)) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  have hcomp : ∀ t : TensorProduct ℂ M₁ N,
      TensorProduct.map L (LinearMap.id : N →ₗ[ℂ] N)
        (TensorProduct.map f (LinearMap.id : N →ₗ[ℂ] N) t) = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      have hLx : L (f x) = x := LinearMap.congr_fun hL x
      rw [hLx]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
  intro t₁ t₂ ht
  have h := congrArg (TensorProduct.map L (LinearMap.id : N →ₗ[ℂ] N)) ht
  rw [hcomp t₁, hcomp t₂] at h
  exact h

end PreHilbertTensorSpace

section ArchTemperedBridge

variable {n : ℕ}

structure ArchTemperedData
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)) (hMstab : ArchModStable M₀)
    (Einf : Type) [NormedAddCommGroup Einf] [InnerProductSpace ℂ Einf] where
  ι : M₀ →ₗ[ℂ] Einf
  ι_inj : Function.Injective ι
  ρ : GL (Fin n) ℝ → Einf →ₗ[ℂ] Einf
  ρ_one : ∀ x : Einf, ρ 1 x = x
  ρ_mul : ∀ (g₁ g₂ : GL (Fin n) ℝ) (x : Einf), ρ (g₁ * g₂) x = ρ g₁ (ρ g₂ x)
  ρ_norm : ∀ (g : GL (Fin n) ℝ) (x : Einf), ‖ρ g x‖ = ‖x‖
  ρ_cont : ∀ x : Einf, Continuous fun g : GL (Fin n) ℝ => ρ g x
  ρ_K : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (f : M₀),
    ρ k (ι f) = ι ⟨rTr k f.1, hMstab.1 f.1 f.2 k hk⟩
  ρ_lie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (f : M₀),
    HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) (ι f))
      (ι ⟨Arch.R X f.1, hMstab.2 f.1 f.2 X⟩) 0
  ρ_center : ∀ z : GL (Fin n) ℝ, z ∈ ArchModel.centerGL n →
    ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ x : Einf, ρ z x = χ • x
  matrixCoeff_bound : ∀ x y : Einf, ∃ C : ℝ, 0 ≤ C ∧
    ∀ g : GL (Fin n) ℝ, ‖@inner ℂ Einf _ y (ρ g x)‖ ≤ C * ArchModel.XiR n g

def tensorPreHilbertEmbed
    {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)} {hMstab : ArchModStable M₀}
    {Einf : Type} [NormedAddCommGroup Einf] [InnerProductSpace ℂ Einf]
    (D : ArchTemperedData M₀ hMstab Einf)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) :
    tensorSubmodule M₀ (PadicModel.PiFin α) →ₗ[ℂ]
      PreHilbertTensor (posHermitianOfInner Einf) (PiFin_posHermitian hα) where
  toFun Φ := ⟨TensorProduct.map D.ι LinearMap.id ((tensorEquiv M₀ (PadicModel.PiFin α)).symm Φ)⟩
  map_add' Φ₁ Φ₂ := by
    apply PreHilbertTensor.ext
    change TensorProduct.map D.ι LinearMap.id ((tensorEquiv M₀ (PadicModel.PiFin α)).symm (Φ₁ + Φ₂)) =
      TensorProduct.map D.ι LinearMap.id ((tensorEquiv M₀ (PadicModel.PiFin α)).symm Φ₁) +
      TensorProduct.map D.ι LinearMap.id ((tensorEquiv M₀ (PadicModel.PiFin α)).symm Φ₂)
    rw [map_add, map_add]
  map_smul' c Φ := by
    apply PreHilbertTensor.ext
    change TensorProduct.map D.ι LinearMap.id ((tensorEquiv M₀ (PadicModel.PiFin α)).symm (c • Φ)) =
      c • TensorProduct.map D.ι LinearMap.id ((tensorEquiv M₀ (PadicModel.PiFin α)).symm Φ)
    rw [map_smul, map_smul]

theorem tensorPreHilbertEmbed_pure
    {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)} {hMstab : ArchModStable M₀}
    {Einf : Type} [NormedAddCommGroup Einf] [InnerProductSpace ℂ Einf]
    (D : ArchTemperedData M₀ hMstab Einf)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    (f : M₀) (φ : PadicModel.PiFin α) :
    tensorPreHilbertEmbed D hα ⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ =
      ⟨D.ι f ⊗ₜ[ℂ] φ⟩ := by
  apply PreHilbertTensor.ext
  change TensorProduct.map D.ι LinearMap.id
    ((tensorEquiv M₀ (PadicModel.PiFin α)).symm
      ⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩) = D.ι f ⊗ₜ[ℂ] φ
  rw [tensorEquiv_symm_pureTensorFn, TensorProduct.map_tmul, LinearMap.id_apply]

theorem tensorPreHilbertEmbed_injective
    {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)} {hMstab : ArchModStable M₀}
    {Einf : Type} [NormedAddCommGroup Einf] [InnerProductSpace ℂ Einf]
    (D : ArchTemperedData M₀ hMstab Einf)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) :
    Function.Injective (tensorPreHilbertEmbed D hα) := by
  intro Φ₁ Φ₂ h
  have hval : TensorProduct.map D.ι LinearMap.id ((tensorEquiv M₀ (PadicModel.PiFin α)).symm Φ₁) =
      TensorProduct.map D.ι LinearMap.id ((tensorEquiv M₀ (PadicModel.PiFin α)).symm Φ₂) :=
    congrArg PreHilbertTensor.val h
  exact (tensorEquiv M₀ (PadicModel.PiFin α)).symm.injective
    (tensorProduct_map_injective_left D.ι_inj hval)

theorem mkAdmissibleRepPiFin_genuineEverywhereTempered
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    {Einf : Type} [NormedAddCommGroup Einf] [InnerProductSpace ℂ Einf]
    (D : ArchTemperedData M₀ hMstab Einf) :
    GenuineEverywhereTempered
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα) := by
  let π := mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα
  let Hfin := PiFin_posHermitian hα
  let E₀ := PreHilbertTensor (posHermitianOfInner Einf) Hfin
  let eV : TensorProduct ℂ M₀ (PadicModel.PiFin α) ≃ₗ[ℂ] π.V :=
    tensorEquiv M₀ (PadicModel.PiFin α)
  let ι₀ : π.V →ₗ[ℂ] E₀ := tensorPreHilbertEmbed D hα
  let ρ₀ : GL (Fin n) ℝ → E₀ →ₗ[ℂ] E₀ := PreHilbertTensor.liftLeftAct Hfin D.ρ
  have hι₀_pure : ∀ (f : M₀) (φ : PadicModel.PiFin α),
      ι₀ (⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ : π.V) = ⟨D.ι f ⊗ₜ[ℂ] φ⟩ :=
    fun f φ => tensorPreHilbertEmbed_pure D hα f φ
  have htmul_eq : ∀ (f : M₀) (φ : PadicModel.PiFin α),
      eV (f ⊗ₜ[ℂ] φ) = (⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ : π.V) :=
    fun f φ => Subtype.ext (tensorEquiv_tmul M₀ (PadicModel.PiFin α) f φ)
  refine genuineEverywhereTempered_of_inner_preHilbert π E₀ ι₀ ρ₀
    ?_ (PreHilbertTensor.liftLeftAct_one Hfin D.ρ_one)
    (PreHilbertTensor.liftLeftAct_mul Hfin D.ρ_mul)
    (PreHilbertTensor.liftLeftAct_norm Hfin D.ρ_norm)
    (PreHilbertTensor.liftLeftAct_continuous Hfin D.ρ_cont)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Φ
    constructor
    · intro h0
      have hΦ0 : (⟨Φ.1, Φ.2⟩ : tensorSubmodule M₀ (PadicModel.PiFin α)) = 0 :=
        tensorPreHilbertEmbed_injective D hα (h0.trans (map_zero _).symm)
      have hval : Φ.1 = 0 := congrArg Subtype.val hΦ0
      rw [hval]
      exact π.W.zero_mem
    · intro hW
      have h0 : Φ = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hW)
      rw [h0, map_zero]
  · intro k hk Φ
    suffices htp : ∀ t : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        ρ₀ k (ι₀ (eV t)) = ι₀ (vReal π k hk (eV t)) by
      have h := htp (eV.symm Φ)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul f φ =>
      have hv : vReal π k hk (⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ : π.V) =
          (⟨pureTensorFn (rTr k f.1) φ.1, pureTensorFn_mem (hMstab.1 f.1 f.2 k hk) φ.2⟩ : π.V) :=
        Subtype.ext (rightReal_pureTensorFn k f.1 φ.1)
      rw [htmul_eq f φ, hv, hι₀_pure f φ, hι₀_pure ⟨rTr k f.1, hMstab.1 f.1 f.2 k hk⟩ φ,
        PreHilbertTensor.liftLeftAct_tmul, D.ρ_K k hk f]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
  · intro X Φ
    suffices htp : ∀ t : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        HasDerivAt (fun s : ℝ => ρ₀ (expGL (s • X)) (ι₀ (eV t)))
          (ι₀ (vLie π X (eV t))) 0 by
      have h := htp (eV.symm Φ)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul f φ =>
      have hv : vLie π X (⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ : π.V) =
          (⟨pureTensorFn (Arch.R X f.1) φ.1, pureTensorFn_mem (hMstab.2 f.1 f.2 X) φ.2⟩ : π.V) :=
        Subtype.ext (lieDeriv_pureTensorFn X f.1 φ.1)
      rw [htmul_eq f φ, hv, hι₀_pure f φ, hι₀_pure ⟨Arch.R X f.1, hMstab.2 f.1 f.2 X⟩ φ]
      have hfun : (fun s : ℝ => ρ₀ (expGL (s • X)) ⟨D.ι f ⊗ₜ[ℂ] φ⟩) =
          ((PreHilbertTensor.embedRight Hfin φ).restrictScalars ℝ) ∘
            fun s : ℝ => D.ρ (expGL (s • X)) (D.ι f) := by
        funext s
        rfl
      rw [hfun]
      exact ((PreHilbertTensor.embedRight Hfin φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (D.ρ_lie X f)
    | add a b ha hb =>
      have hfun : (fun s : ℝ => ρ₀ (expGL (s • X)) (ι₀ (eV (a + b)))) =
          fun s : ℝ =>
            ρ₀ (expGL (s • X)) (ι₀ (eV a)) +
            ρ₀ (expGL (s • X)) (ι₀ (eV b)) := by
        funext s
        simp only [map_add]
      rw [hfun, map_add, map_add, map_add]
      exact ha.add hb
  · intro h g Φ Ψ
    suffices htp : ∀ t₁ t₂ : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        @inner ℂ E₀ _ (ι₀ (vFinite π h (eV t₂))) (ρ₀ g (ι₀ (vFinite π h (eV t₁)))) =
        @inner ℂ E₀ _ (ι₀ (eV t₂)) (ρ₀ g (ι₀ (eV t₁))) by
      have hres := htp (eV.symm Φ) (eV.symm Ψ)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hres
      exact hres
    intro t₁ t₂
    induction t₁ using TensorProduct.inductionOn with
    | tmul f₁ φ₁ =>
      induction t₂ using TensorProduct.inductionOn with
      | tmul f₂ φ₂ =>
        have hv1 : vFinite π h (⟨pureTensorFn f₁.1 φ₁.1, pureTensorFn_mem f₁.2 φ₁.2⟩ : π.V) =
            (⟨pureTensorFn f₁.1 (finRight h φ₁.1),
              pureTensorFn_mem f₁.2 (PiFin_finModStable α φ₁.1 φ₁.2 h)⟩ : π.V) :=
          Subtype.ext (rightFinite_pureTensorFn h f₁.1 φ₁.1)
        have hv2 : vFinite π h (⟨pureTensorFn f₂.1 φ₂.1, pureTensorFn_mem f₂.2 φ₂.2⟩ : π.V) =
            (⟨pureTensorFn f₂.1 (finRight h φ₂.1),
              pureTensorFn_mem f₂.2 (PiFin_finModStable α φ₂.1 φ₂.2 h)⟩ : π.V) :=
          Subtype.ext (rightFinite_pureTensorFn h f₂.1 φ₂.1)
        rw [htmul_eq f₁ φ₁, htmul_eq f₂ φ₂, hv1, hv2,
          hι₀_pure f₁ ⟨finRight h φ₁.1, PiFin_finModStable α φ₁.1 φ₁.2 h⟩,
          hι₀_pure f₂ ⟨finRight h φ₂.1, PiFin_finModStable α φ₂.1 φ₂.2 h⟩,
          hι₀_pure f₁ φ₁, hι₀_pure f₂ φ₂,
          PreHilbertTensor.liftLeftAct_tmul, PreHilbertTensor.liftLeftAct_tmul,
          PreHilbertTensor.inner_tmul, PreHilbertTensor.inner_tmul]
        congr 1
        exact PiFin_posHermitian_rightFinite hα h φ₁ φ₂
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add,
          @inner_add_left ℂ E₀ _ _ _, @inner_add_left ℂ E₀ _ _ _, ha, hb]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add,
        @inner_add_right ℂ E₀ _ _ _, @inner_add_right ℂ E₀ _ _ _, ha, hb]
  · intro v Φ₁ Φ₂ z hz g
    obtain ⟨c, rfl⟩ := hz
    have hact : vFinite π (iota v (PadicModel.scalarGL c * g)) Φ₁ =
        finChar α (iota v (PadicModel.scalarGL c)) •
          vFinite π (iota v g) Φ₁ := by
      suffices htp : ∀ t : TensorProduct ℂ M₀ (PadicModel.PiFin α),
          vFinite π (iota v (PadicModel.scalarGL c * g)) (eV t) =
          finChar α (iota v (PadicModel.scalarGL c)) •
            vFinite π (iota v g) (eV t) by
        have h := htp (eV.symm Φ₁)
        rw [LinearEquiv.apply_symm_apply] at h
        exact h
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul f φ =>
        rw [htmul_eq f φ]
        apply Subtype.ext
        change rightFinite (iota v (PadicModel.scalarGL c * g)) (pureTensorFn f.1 φ.1) =
          finChar α (iota v (PadicModel.scalarGL c)) •
            rightFinite (iota v g) (pureTensorFn f.1 φ.1)
        rw [rightFinite_pureTensorFn, rightFinite_pureTensorFn, ← pureTensorFn_smul_right]
        congr 1
        change PadicModel.Rf (iota v (PadicModel.scalarGL c * g)) φ.1 =
          finChar α (iota v (PadicModel.scalarGL c)) •
            PadicModel.Rf (iota v g) φ.1
        rw [map_mul, PadicModel.Rf_mul,
          PadicModel.PiFin_Rf_iota_scalarGL hα v c (PadicModel.PiFin_Rf α (iota v g) φ.2)]
      | add a b ha hb =>
        simp only [map_add, ha, hb, smul_add]
    rw [hact, map_smul, inner_smul_right, norm_mul,
      PadicModel.norm_finChar_iota_scalarGL hα v c, one_mul]
  · intro v Φ₁ Φ₂
    suffices htp : ∀ t₁ t₂ : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ g : PadicModel.G (pr v) n,
          ‖@inner ℂ E₀ _ (ι₀ (eV t₂)) (ι₀ (vFinite π (iota v g) (eV t₁)))‖ ≤
            C * PadicModel.XiPadic (pr v) n g by
      obtain ⟨C, hC0, hC⟩ := htp (eV.symm Φ₁) (eV.symm Φ₂)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hC
      exact ⟨C, hC0, hC⟩
    intro t₁ t₂
    induction t₁ using TensorProduct.inductionOn with
    | tmul f₁ φ₁ =>
      induction t₂ using TensorProduct.inductionOn with
      | tmul f₂ φ₂ =>
        obtain ⟨C₀, hC₀, hbd⟩ := PadicModel.global_matrix_coeff_tempered_bound hα v φ₁ φ₂
        refine ⟨‖@inner ℂ Einf _ (D.ι f₂) (D.ι f₁)‖ * C₀,
          mul_nonneg (norm_nonneg _) hC₀, fun g => ?_⟩
        have hv1 : vFinite π (iota v g) (⟨pureTensorFn f₁.1 φ₁.1, pureTensorFn_mem f₁.2 φ₁.2⟩ : π.V) =
            (⟨pureTensorFn f₁.1 (finRight (iota v g) φ₁.1),
              pureTensorFn_mem f₁.2 (PiFin_finModStable α φ₁.1 φ₁.2 (iota v g))⟩ : π.V) :=
          Subtype.ext (rightFinite_pureTensorFn (iota v g) f₁.1 φ₁.1)
        rw [htmul_eq f₁ φ₁, htmul_eq f₂ φ₂, hv1,
          hι₀_pure f₁ ⟨finRight (iota v g) φ₁.1, PiFin_finModStable α φ₁.1 φ₁.2 (iota v g)⟩,
          hι₀_pure f₂ φ₂, PreHilbertTensor.inner_tmul,
          posHermitianOfInner_apply, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hbd g) (norm_nonneg _)
      | add a b ha hb =>
        obtain ⟨C₁, hC₁, h₁⟩ := ha
        obtain ⟨C₂, hC₂, h₂⟩ := hb
        refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g => ?_⟩
        rw [map_add, map_add, @inner_add_left ℂ E₀ _ _ _]
        calc ‖@inner ℂ E₀ _ (ι₀ (eV a)) (ι₀ (vFinite π (iota v g) (eV (f₁ ⊗ₜ[ℂ] φ₁)))) +
              @inner ℂ E₀ _ (ι₀ (eV b)) (ι₀ (vFinite π (iota v g) (eV (f₁ ⊗ₜ[ℂ] φ₁))))‖
            ≤ ‖@inner ℂ E₀ _ (ι₀ (eV a)) (ι₀ (vFinite π (iota v g) (eV (f₁ ⊗ₜ[ℂ] φ₁))))‖ +
              ‖@inner ℂ E₀ _ (ι₀ (eV b)) (ι₀ (vFinite π (iota v g) (eV (f₁ ⊗ₜ[ℂ] φ₁))))‖ :=
              norm_add_le _ _
          _ ≤ C₁ * PadicModel.XiPadic (pr v) n g + C₂ * PadicModel.XiPadic (pr v) n g :=
              add_le_add (h₁ g) (h₂ g)
          _ = (C₁ + C₂) * PadicModel.XiPadic (pr v) n g := by ring
    | add a b ha hb =>
      obtain ⟨C₁, hC₁, h₁⟩ := ha
      obtain ⟨C₂, hC₂, h₂⟩ := hb
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g => ?_⟩
      rw [map_add, map_add, map_add, @inner_add_right ℂ E₀ _ _ _]
      calc ‖@inner ℂ E₀ _ (ι₀ (eV t₂)) (ι₀ (vFinite π (iota v g) (eV a))) +
            @inner ℂ E₀ _ (ι₀ (eV t₂)) (ι₀ (vFinite π (iota v g) (eV b)))‖
          ≤ ‖@inner ℂ E₀ _ (ι₀ (eV t₂)) (ι₀ (vFinite π (iota v g) (eV a)))‖ +
            ‖@inner ℂ E₀ _ (ι₀ (eV t₂)) (ι₀ (vFinite π (iota v g) (eV b)))‖ :=
            norm_add_le _ _
        _ ≤ C₁ * PadicModel.XiPadic (pr v) n g + C₂ * PadicModel.XiPadic (pr v) n g :=
            add_le_add (h₁ g) (h₂ g)
        _ = (C₁ + C₂) * PadicModel.XiPadic (pr v) n g := by ring
  · intro Φ₁ Φ₂ z hz g
    obtain ⟨χ, hχ, hact⟩ := D.ρ_center z hz
    rw [PreHilbertTensor.liftLeftAct_mul Hfin D.ρ_mul z g,
      PreHilbertTensor.liftLeftAct_smul Hfin hact, inner_smul_right, norm_mul, hχ, one_mul]
  · intro Φ₁ Φ₂
    suffices htp : ∀ t₁ t₂ : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ g : GL (Fin n) ℝ,
          ‖@inner ℂ E₀ _ (ι₀ (eV t₂)) (ρ₀ g (ι₀ (eV t₁)))‖ ≤
            C * ArchModel.XiR n g by
      obtain ⟨C, hC0, hC⟩ := htp (eV.symm Φ₁) (eV.symm Φ₂)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hC
      exact ⟨C, hC0, hC⟩
    intro t₁ t₂
    induction t₁ using TensorProduct.inductionOn with
    | tmul f₁ φ₁ =>
      induction t₂ using TensorProduct.inductionOn with
      | tmul f₂ φ₂ =>
        obtain ⟨C₀, hC₀, hbd⟩ := D.matrixCoeff_bound (D.ι f₁) (D.ι f₂)
        refine ⟨C₀ * ‖PadicModel.innerF hα φ₁ φ₂‖,
          mul_nonneg hC₀ (norm_nonneg _), fun g => ?_⟩
        rw [htmul_eq f₁ φ₁, htmul_eq f₂ φ₂, hι₀_pure f₁ φ₁, hι₀_pure f₂ φ₂,
          PreHilbertTensor.liftLeftAct_tmul, PreHilbertTensor.inner_tmul,
          posHermitianOfInner_apply, norm_mul]
        calc ‖@inner ℂ Einf _ (D.ι f₂) (D.ρ g (D.ι f₁))‖ * ‖PadicModel.innerF hα φ₁ φ₂‖
            ≤ (C₀ * ArchModel.XiR n g) * ‖PadicModel.innerF hα φ₁ φ₂‖ :=
              mul_le_mul_of_nonneg_right (hbd g) (norm_nonneg _)
          _ = (C₀ * ‖PadicModel.innerF hα φ₁ φ₂‖) * ArchModel.XiR n g := by ring
      | add a b ha hb =>
        obtain ⟨C₁, hC₁, h₁⟩ := ha
        obtain ⟨C₂, hC₂, h₂⟩ := hb
        refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g => ?_⟩
        rw [map_add, map_add, @inner_add_left ℂ E₀ _ _ _]
        calc ‖@inner ℂ E₀ _ (ι₀ (eV a)) (ρ₀ g (ι₀ (eV (f₁ ⊗ₜ[ℂ] φ₁)))) +
              @inner ℂ E₀ _ (ι₀ (eV b)) (ρ₀ g (ι₀ (eV (f₁ ⊗ₜ[ℂ] φ₁))))‖
            ≤ ‖@inner ℂ E₀ _ (ι₀ (eV a)) (ρ₀ g (ι₀ (eV (f₁ ⊗ₜ[ℂ] φ₁))))‖ +
              ‖@inner ℂ E₀ _ (ι₀ (eV b)) (ρ₀ g (ι₀ (eV (f₁ ⊗ₜ[ℂ] φ₁))))‖ :=
              norm_add_le _ _
          _ ≤ C₁ * ArchModel.XiR n g + C₂ * ArchModel.XiR n g :=
              add_le_add (h₁ g) (h₂ g)
          _ = (C₁ + C₂) * ArchModel.XiR n g := by ring
    | add a b ha hb =>
      obtain ⟨C₁, hC₁, h₁⟩ := ha
      obtain ⟨C₂, hC₂, h₂⟩ := hb
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g => ?_⟩
      rw [map_add, map_add, map_add, @inner_add_right ℂ E₀ _ _ _]
      calc ‖@inner ℂ E₀ _ (ι₀ (eV t₂)) (ρ₀ g (ι₀ (eV a))) +
            @inner ℂ E₀ _ (ι₀ (eV t₂)) (ρ₀ g (ι₀ (eV b)))‖
          ≤ ‖@inner ℂ E₀ _ (ι₀ (eV t₂)) (ρ₀ g (ι₀ (eV a)))‖ +
            ‖@inner ℂ E₀ _ (ι₀ (eV t₂)) (ρ₀ g (ι₀ (eV b)))‖ :=
            norm_add_le _ _
        _ ≤ C₁ * ArchModel.XiR n g + C₂ * ArchModel.XiR n g :=
            add_le_add (h₁ g) (h₂ g)
        _ = (C₁ + C₂) * ArchModel.XiR n g := by ring

end ArchTemperedBridge

section ArchGenericBridge

variable {n : ℕ}

structure ArchWhittakerData
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)) (hMstab : ArchModStable M₀) where
  Winf : M₀ →ₗ[ℂ] (GL (Fin n) ℝ → ℂ)
  ne_zero_one : ∃ f : M₀, Winf f 1 ≠ 0
  smooth : ∀ f : M₀, Arch.Smooth (Winf f)
  whittaker : ∀ f : M₀, Selberg.IsArchWhittakerFn Selberg.archWhitChar (Winf f)
  equiv_K : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (f : M₀) (g : GL (Fin n) ℝ),
    Winf ⟨rTr k f.1, hMstab.1 f.1 f.2 k hk⟩ g = Winf f (g * k)
  equiv_lie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (f : M₀) (g : GL (Fin n) ℝ),
    Winf ⟨Arch.R X f.1, hMstab.2 f.1 f.2 X⟩ g = Arch.R X (Winf f) g

theorem isArchWhittakerFn_smul {ε : ℂ} (c : ℂ) {f : GL (Fin n) ℝ → ℂ}
    (hf : Selberg.IsArchWhittakerFn ε f) :
    Selberg.IsArchWhittakerFn ε (c • f) := by
  intro u g hu
  simp only [Pi.smul_apply, smul_eq_mul, hf u g hu]
  ring

theorem isArchWhittakerFn_add {ε : ℂ} {f₁ f₂ : GL (Fin n) ℝ → ℂ}
    (h₁ : Selberg.IsArchWhittakerFn ε f₁) (h₂ : Selberg.IsArchWhittakerFn ε f₂) :
    Selberg.IsArchWhittakerFn ε (f₁ + f₂) := by
  intro u g hu
  simp only [Pi.add_apply, h₁ u g hu, h₂ u g hu, mul_add]

def evalOnePiFin (α : ℕ → Fin n → ℂ) : PadicModel.PiFin α →ₗ[ℂ] ℂ where
  toFun φ := φ.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def liftArchWhittaker
    {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)} {hMstab : ArchModStable M₀}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (W : ArchWhittakerData M₀ hMstab) (Λfin : Pf →ₗ[ℂ] ℂ) :
    tensorSubmodule M₀ Pf →ₗ[ℂ] (GL (Fin n) ℝ → ℂ) :=
  (TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun φ => (Λfin φ) • W.Winf f
          map_add' := fun φ₁ φ₂ => by rw [map_add, add_smul]
          map_smul' := fun c φ => by
            rw [map_smul, smul_eq_mul, mul_smul]
            rfl }
      map_add' := fun f₁ f₂ => by
        ext φ g
        simp [map_add]
      map_smul' := fun c f => by
        ext φ g
        simp [map_smul, mul_left_comm] }).comp (tensorEquiv M₀ Pf).symm.toLinearMap

theorem liftArchWhittaker_pure
    {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)} {hMstab : ArchModStable M₀}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (W : ArchWhittakerData M₀ hMstab) (Λfin : Pf →ₗ[ℂ] ℂ)
    (f : M₀) (φ : Pf) :
    liftArchWhittaker W Λfin ⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ =
      (Λfin φ) • W.Winf f := by
  unfold liftArchWhittaker
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorEquiv_symm_pureTensorFn]
  exact TensorProduct.lift.tmul f φ

theorem mkAdmissibleRepPiFin_isPadicGenericAt
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) (v : Place) :
    Selberg.IsPadicGenericAt
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα) v := by
  let π := mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα
  obtain ⟨W, hWne, hWeq⟩ :=
    mkAdmissibleRepPiFin_exists_upper_whittaker_place M₀ hMsmooth hMstab hMirr.1 hα v
  refine ⟨W, ?_, ?_, ?_⟩
  · intro Φ hWmem
    have h0 : (⟨Φ.1, Φ.2⟩ : tensorSubmodule M₀ (PadicModel.PiFin α)) = 0 :=
      Subtype.ext ((Submodule.mem_bot ℂ).mp hWmem)
    change W ⟨Φ.1, Φ.2⟩ = 0
    rw [h0, map_zero]
  · have hex : ∃ Φ : π.V, W Φ ≠ 0 := by
      by_contra h
      push Not at h
      exact hWne (LinearMap.ext h)
    obtain ⟨Φ, hΦne⟩ := hex
    refine ⟨Φ, ?_, hΦne⟩
    intro hmem
    have h0 : (⟨Φ.1, Φ.2⟩ : tensorSubmodule M₀ (PadicModel.PiFin α)) = 0 :=
      Subtype.ext ((Submodule.mem_bot ℂ).mp hmem)
    have hW0 : W Φ = 0 := by
      change W ⟨Φ.1, Φ.2⟩ = 0
      rw [h0, map_zero]
    exact hΦne hW0
  · intro u hu Φ
    exact hWeq u hu Φ

theorem mkAdmissibleRepPiFin_isArchGeneric
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    (W : ArchWhittakerData M₀ hMstab) :
    Selberg.IsArchGeneric
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα) := by
  let π := mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα
  let eV : TensorProduct ℂ M₀ (PadicModel.PiFin α) ≃ₗ[ℂ] π.V :=
    tensorEquiv M₀ (PadicModel.PiFin α)
  let Wglob : π.V →ₗ[ℂ] (GL (Fin n) ℝ → ℂ) := liftArchWhittaker W (evalOnePiFin α)
  have hWglob_pure : ∀ (f : M₀) (φ : PadicModel.PiFin α),
      Wglob (⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ : π.V) =
        (φ.1 1) • W.Winf f :=
    fun f φ => liftArchWhittaker_pure W (evalOnePiFin α) f φ
  have htmul_eq : ∀ (f : M₀) (φ : PadicModel.PiFin α),
      eV (f ⊗ₜ[ℂ] φ) = (⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ : π.V) :=
    fun f φ => Subtype.ext (tensorEquiv_tmul M₀ (PadicModel.PiFin α) f φ)
  have hSm : ∀ Φ : π.V, Arch.Smooth (Wglob Φ) := by
    intro Φ
    suffices htp : ∀ t : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        Arch.Smooth (Wglob (eV t)) by
      have h := htp (eV.symm Φ)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul f φ =>
      rw [htmul_eq f φ, hWglob_pure]
      exact Arch.smooth_smul _ (W.smooth f)
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Arch.smooth_add ha hb
  refine Selberg.isArchGeneric_of_whittakerModel π Wglob ?_ ?_ hSm ?_ ?_ ?_
  · intro Φ hWmem
    have h0 : Φ = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hWmem)
    rw [h0, map_zero]
  · obtain ⟨f₀, hf₀⟩ := W.ne_zero_one
    let φ₀ := PadicModel.sphericalVec α
    let Φ₀ : π.V := ⟨pureTensorFn f₀.1 φ₀.1, pureTensorFn_mem f₀.2 φ₀.2⟩
    have hval1 : Wglob Φ₀ 1 ≠ 0 := by
      rw [hWglob_pure]
      simp only [Pi.smul_apply, smul_eq_mul]
      change spherical α 1 * W.Winf f₀ 1 ≠ 0
      rw [spherical_one hα.unitsAt, one_mul]
      exact hf₀
    refine ⟨Φ₀, ?_, hval1⟩
    intro hmem
    have h0 : Φ₀ = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hmem)
    have hW0 : Wglob Φ₀ 1 = 0 := by
      rw [h0, map_zero]
      rfl
    exact hval1 hW0
  · intro Φ
    suffices htp : ∀ t : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        Selberg.IsArchWhittakerFn Selberg.archWhitChar (Wglob (eV t)) by
      have h := htp (eV.symm Φ)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul f φ =>
      rw [htmul_eq f φ, hWglob_pure]
      exact isArchWhittakerFn_smul _ (W.whittaker f)
    | add a b ha hb =>
      rw [map_add, map_add]
      exact isArchWhittakerFn_add ha hb
  · intro k hk Φ g
    suffices htp : ∀ t : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        Wglob (vReal π k hk (eV t)) g = Wglob (eV t) (g * k) by
      have h := htp (eV.symm Φ)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul f φ =>
      have hv : vReal π k hk (⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ : π.V) =
          (⟨pureTensorFn (rTr k f.1) φ.1, pureTensorFn_mem (hMstab.1 f.1 f.2 k hk) φ.2⟩ : π.V) :=
        Subtype.ext (rightReal_pureTensorFn k f.1 φ.1)
      rw [htmul_eq f φ, hv, hWglob_pure ⟨rTr k f.1, hMstab.1 f.1 f.2 k hk⟩ φ, hWglob_pure f φ]
      simp only [Pi.smul_apply, smul_eq_mul, W.equiv_K k hk f g]
    | add a b ha hb =>
      simp only [map_add, Pi.add_apply, ha, hb]
  · intro X Φ g
    suffices htp : ∀ t : TensorProduct ℂ M₀ (PadicModel.PiFin α),
        Wglob (vLie π X (eV t)) g = Arch.R X (Wglob (eV t)) g by
      have h := htp (eV.symm Φ)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul f φ =>
      have hv : vLie π X (⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ : π.V) =
          (⟨pureTensorFn (Arch.R X f.1) φ.1, pureTensorFn_mem (hMstab.2 f.1 f.2 X) φ.2⟩ : π.V) :=
        Subtype.ext (lieDeriv_pureTensorFn X f.1 φ.1)
      rw [htmul_eq f φ, hv, hWglob_pure ⟨Arch.R X f.1, hMstab.2 f.1 f.2 X⟩ φ,
        hWglob_pure f φ, Arch.R_smul_fun]
      simp only [Pi.smul_apply, smul_eq_mul, W.equiv_lie X f g]
    | add a b ha hb =>
      have hSa : Arch.Smooth (Wglob (eV a)) := hSm (eV a)
      have hSb : Arch.Smooth (Wglob (eV b)) := hSm (eV b)
      simp only [map_add, Arch.R_add_fun hSa hSb, Pi.add_apply, ha, hb]

theorem mkAdmissibleRepPiFin_genuineLocallyGeneric
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    (W : ArchWhittakerData M₀ hMstab) :
    GenuineLocallyGeneric
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα) :=
  ⟨fun v => mkAdmissibleRepPiFin_isPadicGenericAt M₀ hMsmooth hMkfin hMadm hMstab hMirr hα v,
    mkAdmissibleRepPiFin_isArchGeneric M₀ hMsmooth hMkfin hMadm hMstab hMirr hα W⟩

end ArchGenericBridge

section GlobalInvariantsAndAssembly

variable {n : ℕ}

structure ArchSelfDualData
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)) (hMstab : ArchModStable M₀) where
  Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ
  nondeg_left : ∀ f : M₀, f ≠ 0 → ∃ f' : M₀, Binf f f' ≠ 0
  equiv_K : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (f₁ f₂ : M₀),
    Binf ⟨rTr k f₁.1, hMstab.1 f₁.1 f₁.2 k hk⟩ ⟨rTr k f₂.1, hMstab.1 f₂.1 f₂.2 k hk⟩ =
      Binf f₁ f₂
  equiv_lie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (f₁ f₂ : M₀),
    Binf ⟨Arch.R X f₁.1, hMstab.2 f₁.1 f₁.2 X⟩ f₂ +
      Binf f₁ ⟨Arch.R X f₂.1, hMstab.2 f₂.1 f₂.2 X⟩ = 0

theorem mkAdmissibleRepPiFin_genuineSelfDual_of_data
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalPaired α)
    (B : ArchSelfDualData M₀ hMstab) :
    GenuineSelfDual
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit) :=
  mkAdmissibleRepPiFin_genuineSelfDual M₀ hMsmooth hMkfin hMadm hMstab hMirr hα
    B.Binf B.nondeg_left B.equiv_K B.equiv_lie

theorem mkAdmissibleRepPiFin_unramifiedAt
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) (p : ℕ) :
    UnramifiedAt
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα).V
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα).W p :=
  (mkAdmissibleRepPiFin_satakeAt M₀ hMsmooth hMkfin hMadm hMstab hMirr hα p).1

theorem mkAdmissibleRepPiFin_casimir_eigen
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    (k : ℕ) (c : ℂ) (heig : ∀ f ∈ M₀, Arch.casR k f = c • f) :
    ∀ φ ∈ (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα).V,
      casimir k φ - c • φ ∈
        (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα).W := by
  intro φ hφ
  have heq := tensorSubmodule_casimir_eigen hMsmooth k c heig φ hφ
  rw [heq, sub_self]
  exact Submodule.zero_mem _

theorem mkAdmissibleRepPiFin_hasInfinitesimalChar
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    {μ : Multiset ℂ} (hcard : Multiset.card μ = n)
    (hcas : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ f ∈ M₀,
      Arch.casR k f = ArchModel.hcScalar n k μ • f) :
    HasInfinitesimalChar
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα) μ :=
  ⟨hcard, fun k hk1 hkn =>
    mkAdmissibleRepPiFin_casimir_eigen M₀ hMsmooth hMkfin hMadm hMstab hMirr hα
      k (ArchModel.hcScalar n k μ) (hcas k hk1 hkn)⟩

theorem mkAdmissibleRepPiFin_genuineRegularAlgebraic
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    {μ : Multiset ℂ} (hcard : Multiset.card μ = n) (hnodup : μ.Nodup)
    (hint : ∀ w ∈ μ, ∃ m : ℤ, w = ((n : ℂ) - 1) / 2 + m)
    (hcas : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ f ∈ M₀,
      Arch.casR k f = ArchModel.hcScalar n k μ • f) :
    GenuineRegularAlgebraic
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα) :=
  ⟨μ, hcard, hnodup, hint, fun k hk1 hkn =>
    mkAdmissibleRepPiFin_casimir_eigen M₀ hMsmooth hMkfin hMadm hMstab hMirr hα
      k (ArchModel.hcScalar n k μ) (hcas k hk1 hkn)⟩

theorem mkAdmissibleRepPiFin_trivialCentralCharacter
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    (hM_cent : ∀ (z : ℝˣ) (x : GL (Fin n) ℝ),
      (x : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar _ (z : ℝ) →
      ∀ f ∈ M₀, rTr x f = f)
    (hdet : ∀ p : ℕ, p.Prime → ∏ i : Fin n, α p i = 1) :
    (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα).TrivialCentralCharacter :=
  mkAdmissibleRep_trivialCentralCharacter M₀ (PadicModel.PiFin α)
    hMsmooth hMkfin hMadm hMstab hMirr
    (PiFin_finSmooth hα) (PiFin_finAdmissible hα) (PiFin_finModStable α) (PiFin_finIrred hα)
    hM_cent (PiFin_trivialCentralCharacter hα hdet)

theorem mkAdmissibleRepPiFin_genuineRepProps
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalPaired α)
    (hdet : ∀ p : ℕ, p.Prime → ∏ i : Fin n, α p i = 1)
    (hM_cent : ∀ (z : ℝˣ) (x : GL (Fin n) ℝ),
      (x : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar _ (z : ℝ) →
      ∀ f ∈ M₀, rTr x f = f)
    (B : ArchSelfDualData M₀ hMstab)
    {Einf : Type} [NormedAddCommGroup Einf] [InnerProductSpace ℂ Einf]
    (D : ArchTemperedData M₀ hMstab Einf)
    (W : ArchWhittakerData M₀ hMstab)
    {μ : Multiset ℂ} (hcard : Multiset.card μ = n) (hnodup : μ.Nodup)
    (hint : ∀ w ∈ μ, ∃ m : ℤ, w = ((n : ℂ) - 1) / 2 + m)
    (hcas : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ f ∈ M₀,
      Arch.casR k f = ArchModel.hcScalar n k μ • f) :
    GenuineRepProps
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit) :=
  ⟨mkAdmissibleRepPiFin_genuineSelfDual_of_data M₀ hMsmooth hMkfin hMadm hMstab hMirr hα B,
    mkAdmissibleRepPiFin_trivialCentralCharacter M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit
      hM_cent hdet,
    mkAdmissibleRepPiFin_genuineEverywhereTempered M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit D,
    mkAdmissibleRepPiFin_genuineLocallyGeneric M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit W,
    mkAdmissibleRepPiFin_genuineRegularAlgebraic M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit
      hcard hnodup hint hcas⟩

theorem mkAdmissibleRepPiFin_globalAssemble
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalPaired α)
    (hdet : ∀ p : ℕ, p.Prime → ∏ i : Fin n, α p i = 1)
    (hM_cent : ∀ (z : ℝˣ) (x : GL (Fin n) ℝ),
      (x : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar _ (z : ℝ) →
      ∀ f ∈ M₀, rTr x f = f)
    (B : ArchSelfDualData M₀ hMstab)
    {Einf : Type} [NormedAddCommGroup Einf] [InnerProductSpace ℂ Einf]
    (D : ArchTemperedData M₀ hMstab Einf)
    (W : ArchWhittakerData M₀ hMstab)
    {μ : Multiset ℂ} (hcard : Multiset.card μ = n) (hnodup : μ.Nodup)
    (hint : ∀ w ∈ μ, ∃ m : ℤ, w = ((n : ℂ) - 1) / 2 + m)
    (hcas : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ f ∈ M₀,
      Arch.casR k f = ArchModel.hcScalar n k μ • f) :
    let π := mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit
    GenuineRepProps π ∧
    (∀ p : ℕ, UnramifiedAt π.V π.W p) ∧
    (∀ p : ℕ, SatakeAt π.V π.W p (α p)) ∧
    HasInfinitesimalChar π μ :=
  ⟨mkAdmissibleRepPiFin_genuineRepProps M₀ hMsmooth hMkfin hMadm hMstab hMirr hα hdet hM_cent
      B D W hcard hnodup hint hcas,
    fun p => mkAdmissibleRepPiFin_unramifiedAt M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit p,
    fun p => mkAdmissibleRepPiFin_satakeAt M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit p,
    mkAdmissibleRepPiFin_hasInfinitesimalChar M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit
      hcard hcas⟩

end GlobalInvariantsAndAssembly

end Selberg.Induction
