module

public import Lib.WittVector.UniversalProperty
public import New.ModP.SpectralMeasure.Orbit.Diagonal

@[expose] public section

open ValuedModule Matrix Matrix.Module WittVector MeasureTheory
open scoped NNReal Pointwise

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile} {σ : Type} [Fintype σ]
  {x y : (S.characters n δ).Sub σ}

local notation "K" => 𝔽̄_[p]

local notation "R" => ZMod (p ^ n)
local notation "X" => ValuedModule.Sub (S.characters n δ)
local notation "𝒳" => ValuedModule.Carrier (S.characters n δ)
local notation "𝕎" => WittVector p K
local notation "N" => orbitMap
local notation "π" => (p : R) ^ (n - 1)
local notation "τ" t:max => teichmuller p (t : K)

variable (S n δ) in

structure IsTeichmullerAction [Module 𝕎 𝒳] : Prop where
  coe_orbitMap {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (t : Kˣ) (x : X σ) :
    N (p ^ n • w) t x = diagonal (τ t ^ w ·) • (x : Set (σ → 𝒳))

section Existence

local notation "Δ" => S.line δ (1 : R)
local notation "γ" t:max => N ![0, p ^ n] t Δ

theorem mem_orbitMap_iff_exists_related (orbit : HasOrbit Δ ![0, p ^ n]) {w : σ → ℕ} {t : Kˣ} {b} :
    b ∈ N (p ^ n • w) t x ↔ ∃ a ∈ x, ∀ i, ![a i, b i] ∈ γ (t ^ w i) := by
  let P (Γ : σ → X (Fin 2)) : X (σ ⊕ σ) := x.comap (selectionMatrix R .inl) ⊓
    Finset.univ.inf fun i => (Γ i).comap (selectionMatrix R ![.inl i, .inr i])
  let D (Γ) := (P Γ).map (selectionMatrix R .inr)
  have mem (Γ b) : b ∈ D Γ ↔ ∃ a ∈ x, ∀ i, ![a i, b i] ∈ Γ i := by
    have row (a i) : Sum.elim a b ∘ ![.inl i, .inr i] = ![a i, b i] := by simp [funext_iff]
    simp [D, P, Sub.mem_map_selectionMatrix, Sum.exists_fun_iff_exists_elim, Sub.mem_finset_inf,
      row]
  have row (i) : IsTranslate ![0, p ^ n * w i] t Δ (γ (t ^ w i)) := by
    simpa [mul_comm (w i)] using orbit.isTranslate (w i)
  have pairs : IsTranslate (Sum.elim 0 (p ^ n • w)) t (P fun _ => Δ) (P fun i => γ (t ^ w i)) :=
    .inf (.comap .zero (isGraded_selectionMatrix _ fun _ => rfl))
      (.finset_inf fun i _ => (row i).comap (isGraded_selectionMatrix _ (by simp)))
  have moved : IsTranslate (p ^ n • w) t (D fun _ => Δ) (D fun i => γ (t ^ w i)) :=
    pairs.map (isGraded_selectionMatrix _ fun _ => rfl)
  have same : D (fun _ => Δ) = x := Sub.ext (by simp [mem, ← funext_iff])
  rw [← mem, ← moved.forth, same]

theorem exists_monoidHom_graph (orbit : HasOrbit Δ ![0, p ^ n]) :
    ∃ f : Kˣ →* Module.End R 𝒳, ∀ t a b, ![a, b] ∈ γ t ↔ f t • a = b := by
  have unit (a b : 𝒳) : ![a, b] ∈ γ 1 ↔ a = b := by simp [orbit.forth]
  have comp (s t) (a c : 𝒳) : ![a, c] ∈ γ (s * t) ↔ ∃ b, ![a, b] ∈ γ t ∧ ![b, c] ∈ γ s := by
    have law : N (p ^ n • ![0, 1]) s (γ t) = γ (s * t) := by
      simpa [mul_comm s] using orbit.orbitMap_orbitMap 1
    rw [← law, mem_orbitMap_iff_exists_related orbit]
    simp [Fin.exists_fin_succ_pi, unit]
  choose g forth back using fun t a => (comp t⁻¹ t a a).1 (by simp [unit])
  have graph (t a b) : ![a, b] ∈ γ t ↔ g t a = b := by
    refine ⟨fun mem => ?_, fun eq => by simpa only [eq] using forth t a⟩
    simpa [unit] using (comp t t⁻¹ ..).2 ⟨a, back t a, mem⟩
  have add (t a b) : g t (a + b) = g t a + g t b := by
    simpa [graph] using add_mem (forth t a) (forth t b)
  let f (t) : Module.End R 𝒳 := (AddMonoidHom.mk' (g t) (add t)).toZModLinearMap _
  have one : f 1 = 1 := LinearMap.ext fun a => (graph ..).1 ((unit a a).2 rfl)
  have mul (s t) : f (s * t) = f s * f t :=
    LinearMap.ext fun a => (graph ..).1 ((comp ..).2 ⟨_, forth t a, forth s _⟩)
  exact ⟨⟨⟨f, one⟩, mul⟩, graph⟩

variable [NeZero n]

theorem pow_eq_zero_of_add_eq_one (base : HasOrbit (S.line δ π) ![0, 1])
    {f : Kˣ →* Module.End R 𝒳} (graph : ∀ t a b, ![a, b] ∈ γ t ↔ f t • a = b)
    (s t : Kˣ) (sum : (s + t : K) = 1) : (f s + f t - 1) ^ n = 0 := by
  have point (t b) : b ∈ N ![0, 1] (t ^ p ^ n) (S.line δ π) ↔ f t • π • b 0 = b 1 := by
    rw [← (base.isTranslate _).forth, mem_orbitMap_iff_exists_related (hasOrbit_diagonal base)]
    simp [graph, Fin.exists_fin_succ_pi]
  set g := f s + f t - 1
  have killed (a : 𝒳) : g • π • a = 0 := by
    have powers : ((s ^ p ^ n : Kˣ) + (t ^ p ^ n : Kˣ) : K) = 1 := by
      simp [← add_pow_char_pow, sum]
    have reflected : f s • π • a = π • a - f t • π • a := by
      simpa [point, onTuples_apply, sub_eq_add_neg] using
        Sub.mem_hom.1 (reflection_mem_hom powers) _ ((point t ![a, f t • π • a]).2 rfl)
    simp [g, sub_smul, add_smul, reflected]
  have power (k) (a : 𝒳) (zero : (p : R) ^ k • a = 0) : g ^ k • a = 0 := by
    induction k generalizing a with
    | zero => simpa using zero
    | succ k ih =>
      obtain ⟨b, eq⟩ := smul_eq_zero_iff_exists.1 (by rwa [pow_succ', mul_smul] at zero)
      rw [pow_succ, mul_smul, ih _ (by simpa [eq, smul_comm g] using killed b)]
  exact eq_of_smul_eq_smul fun a : 𝒳 => by simp [power n a, ZMod.natCast_pow_eq_zero_of_le]

variable (S n) in

theorem exists_isTeichmullerAction {k : ℕ} {m : Profile} (multiple : p ^ k • δ = m)
    (full : ∀ μ, m μ = 0 ∨ (m μ : ℝ) = 𝔥 * μ) :
    ∃ _ : Module 𝕎 𝒳, S.IsTeichmullerAction n δ := by
  let V := S.filtration n (.onAllDigits δ)
  let q := (p : ℝ≥0) ^ k
  have scaled : S.filtration n (.onAllDigits m) = q • V := by
    rw [← multiple, ← filtration_smul, ← Nat.cast_smul_eq_nsmul ℝ≥0, Nat.cast_pow]
    rfl
  have rounded : (q • V.leastSaturating).LeAlong (AddMonoidHom.mulLeft π) (q • V) := by
    rw [← leastSaturating_pow_smul, ← scaled]
    exact S.leastSaturating_filtration_leAlong full
  have base : HasOrbit (S.line δ π) ![0, 1] :=
    hasOrbit_line (by simpa [q, NeZero.ne p] using rounded.smul q⁻¹)
  have orbit := hasOrbit_diagonal base
  obtain ⟨f, graph⟩ := exists_monoidHom_graph orbit
  have torsion : (p : Module.End R 𝒳) ^ n = 0 := by
    simpa using congr(algebraMap R (Module.End R 𝒳) $(ZMod.natCast_pow_eq_zero_of_le p le_rfl))
  obtain ⟨φ, value⟩ := exists_ringHom_teichmuller torsion f (pow_eq_zero_of_add_eq_one base graph)
  let action := Module.compHom 𝒳 φ
  have scalar (χ : 𝕎) (a : 𝒳) : χ • a = φ χ • a := rfl
  refine ⟨action, ⟨fun w t x => Set.ext fun b => ?_⟩⟩
  simp [mem_orbitMap_iff_exists_related orbit, graph, Set.mem_smul_set, diagonal_apply, funext_iff,
    scalar (τ t ^ _), value, -nsmul_eq_mul]

end Existence

variable [Module (WittVector p 𝔽̄_[p]) (S.characters n δ).Carrier]

theorem pow_smul_eq_zero (a : 𝒳) : (p : 𝕎) ^ n • a = 0 := mod_cast ZModModule.char_nsmul_eq_zero _ a

namespace IsTeichmullerAction

variable [DecidableEq σ] (h : S.IsTeichmullerAction n δ)
include h

theorem hasOrbit (w : σ → ℕ) : HasOrbit x (p ^ n • w) := by
  constructor <;> simp [← SetLike.coe_set_eq, h.coe_orbitMap, -nsmul_eq_mul]

theorem smul_mem {B} (hy : y.family = S.piFiltration n B) (χ : 𝕎) {b} (mem : b ∈ y) :
    χ • b ∈ y := by
  refine induction_on_teichmuller (n := n) (fun χ => ?multiple) (fun t => ?unit)
    (fun χ ψ hχ hψ => ?add) χ
  case multiple => simp [mul_smul, Pi.smul_def, pow_smul_eq_zero, ← Pi.zero_def]
  case unit =>
    rw [← orbitMap_of_family_eq hy, ← SetLike.mem_coe, h.coe_orbitMap 1 t]
    exact ⟨b, mem, by simp⟩
  case add => simpa [add_smul] using add_mem hχ hψ

theorem smul_subset {A B}
    (hx : x.family = S.piFiltration n A) (hy : y.family = S.piFiltration n B) {G : Matrix σ σ 𝕎}
    (entries : ∀ j i, G j i ≠ 0 → ∃ k : ℕ, (p : 𝕎) ^ k ∣ G j i ∧ ∀ l, A i (l + k) ≤ B j l) :
    G • (x : Set (σ → 𝒳)) ⊆ y := by
  rintro _ ⟨a, ha, rfl⟩
  rw [matrix_eq_sum_single G]
  simp only [Finset.sum_smul, single_smul]
  refine sum_mem fun j _ => sum_mem fun i _ => ?_
  obtain zero | ⟨k, ⟨χ, eq⟩, le⟩ := or_iff_not_imp_left.2 (entries j i)
  · simp [zero]
  have shear : single j i ((p : R) ^ k) ∈ x.hom y := by
    rw [mem_hom_iff_leAlong, hx, hy]
    exact (S.filtration_leAlong_pow_mul fun l _ => le l).piFiltration.single_piFiltration.congr
      (by simp [← mulVec_transpose, single_mulVec_eq, ← Pi.single_smul])
  have value : Pi.single j (G j i • a i) = χ • single j i ((p : R) ^ k) • a := by
    rw_mod_cast [eq, mul_comm, mul_smul, single_smul, Pi.single_smul]
  exact value ▸ h.smul_mem hy χ (Sub.mem_hom.1 shear a ha)

end IsTeichmullerAction

end ModP.SpectralMeasure
