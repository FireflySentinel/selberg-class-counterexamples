module

public import SelbergOrthogonality.Automorphic.RS.ConvClass
public import SelbergOrthogonality.Automorphic.RS.WhitPadic
public import SelbergOrthogonality.Automorphic.Local.Block
public import SelbergOrthogonality.Automorphic.Measure.One

@[expose] public section

noncomputable section

open Finset Matrix Filter Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

theorem ExactAt.add {φ ψ : AdelicGL n → ℂ} {p : ℕ} {β : Fin n → ℂ} (h₁ : ExactAt φ p β)
    (h₂ : ExactAt ψ p β) : ExactAt (φ + ψ) p β := by
  intro v hv
  obtain ⟨k₁, e₁⟩ := h₁ v hv
  obtain ⟨k₂, e₂⟩ := h₂ v hv
  refine ⟨fun c hc => funext fun g => ?_, fun k a b R hR => ?_⟩
  · exact congrArg₂ (· + ·) (congrFun (k₁ c hc) g) (congrFun (k₂ c hc) g)
  · rw [map_add, e₁ k a b R hR, e₂ k a b R hR, smul_add]

theorem ExactAt.smul {φ : AdelicGL n → ℂ} {p : ℕ} {β : Fin n → ℂ} (h : ExactAt φ p β) (c : ℂ) :
    ExactAt (c • φ) p β := by
  intro v hv
  obtain ⟨k, e⟩ := h v hv
  refine ⟨fun κ hκ => funext fun g => ?_, fun j a b R hR => ?_⟩
  · exact congrArg (c * ·) (congrFun (k κ hκ) g)
  · rw [map_smul, e j a b R hR, smul_comm]

theorem ExactAt.zero {p : ℕ} {β : Fin n → ℂ} : ExactAt (0 : AdelicGL n → ℂ) p β :=
  fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ _ => by rw [map_zero, smul_zero]⟩

def convF (t : Finset (GL (Fin n) FiniteAdeles)) (c : GL (Fin n) FiniteAdeles → ℂ)
    (φ : AdelicGL n → ℂ) : AdelicGL n → ℂ :=
  ∑ x ∈ t, c x • Selberg.rightFinite x φ

theorem whit_convF {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (t : Finset (GL (Fin n) FiniteAdeles))
    (c : GL (Fin n) FiniteAdeles → ℂ) (g : AdelicGL n) :
    whit (convF t c φ) g = ∑ x ∈ t, c x * whit φ (g.1, g.2 * x) := by
  rw [convF, whit_sum _ (fun x _ => (hφ.rightFinite x).smul (c x))]
  refine sum_congr rfl fun x _ => ?_
  rw [whit_smul (hφ.rightFinite x), whit_rightFinite]

theorem scal_mul_right (c : ℝ) (g h : GL (Fin n) ℝ) :
    Selberg.Automorphic.Measure.scal c (g * h) = Selberg.Automorphic.Measure.scal c g * h := by
  by_cases hc : c = 0
  · simp [Selberg.Automorphic.Measure.scal, hc]
  · ext1
    rw [Selberg.Automorphic.Measure.val_scal hc, Units.val_mul, Units.val_mul,
      Selberg.Automorphic.Measure.val_scal hc, Matrix.smul_mul]

def UnitCentral (τ : ℝ) (φ : AdelicGL n → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x : AdelicGL n,
    φ (Selberg.Automorphic.Measure.scal c x.1, x.2) = (c : ℂ) ^ ((τ : ℂ) * Complex.I) * φ x

theorem UnitCentral.add {τ : ℝ} {φ ψ : AdelicGL n → ℂ} (h₁ : UnitCentral τ φ)
    (h₂ : UnitCentral τ ψ) : UnitCentral τ (φ + ψ) := fun c hc x => by
  simp only [Pi.add_apply, h₁ c hc x, h₂ c hc x]
  ring

theorem UnitCentral.smul {τ : ℝ} {φ : AdelicGL n → ℂ} (h : UnitCentral τ φ) (a : ℂ) :
    UnitCentral τ (a • φ) := fun c hc x => by
  simp only [Pi.smul_apply, smul_eq_mul, h c hc x]
  ring

theorem UnitCentral.zero (τ : ℝ) : UnitCentral τ (0 : AdelicGL n → ℂ) := fun _ _ _ => by simp

theorem UnitCentral.sum {τ : ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {φ : ι → AdelicGL n → ℂ} (h : ∀ i ∈ s, UnitCentral τ (φ i)) :
    UnitCentral τ (∑ i ∈ s, c i • φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UnitCentral.zero τ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).smul (c a)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem UnitCentral.rightFinite {τ : ℝ} {φ : AdelicGL n → ℂ} (h : UnitCentral τ φ)
    (h₀ : GL (Fin n) FiniteAdeles) : UnitCentral τ (Selberg.rightFinite h₀ φ) :=
  fun c hc x => h c hc (x.1, x.2 * h₀)

theorem UnitCentral.rightReal {τ : ℝ} {φ : AdelicGL n → ℂ} (h : UnitCentral τ φ)
    (g₀ : GL (Fin n) ℝ) : UnitCentral τ (Selberg.rightReal g₀ φ) := fun c hc x => by
  show φ (Selberg.Automorphic.Measure.scal c x.1 * g₀, x.2) = _ * φ (x.1 * g₀, x.2)
  rw [← scal_mul_right]
  exact h c hc (x.1 * g₀, x.2)

theorem UnitCentral.convF {τ : ℝ} {φ : AdelicGL n → ℂ} (h : UnitCentral τ φ)
    (t : Finset (GL (Fin n) FiniteAdeles)) (c : GL (Fin n) FiniteAdeles → ℂ) :
    UnitCentral τ (RS.convF t c φ) :=
  UnitCentral.sum t c fun x _ => h.rightFinite x

end Selberg.Automorphic.RS
