module

public import SelbergOrthogonality.Automorphic.RS.KirillovP

@[expose] public section

noncomputable section

open Matrix Filter Topology ComplexConjugate IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.RS

def Fspan {n : ℕ} (φ : AdelicGL n → ℂ) : Submodule ℂ (AdelicGL n → ℂ) :=
  Submodule.span ℂ (Set.range fun x : GL (Fin n) FiniteAdeles => Selberg.rightFinite x φ)

theorem rightFinite_mem_Fspan {n : ℕ} {φ ψ : AdelicGL n → ℂ} (hψ : ψ ∈ Fspan φ)
    (x : GL (Fin n) FiniteAdeles) : Selberg.rightFinite x ψ ∈ Fspan φ := by
  induction hψ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨y, rfl⟩ := hf
    exact Submodule.subset_span ⟨x * y, by funext g; simp [Selberg.rightFinite, mul_assoc]⟩
  | zero => exact (show Selberg.rightFinite x (0 : AdelicGL n → ℂ) = 0 from rfl) ▸ Submodule.zero_mem _
  | add f f' _ _ hf hf' => exact Submodule.add_mem _ hf hf'
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

theorem convF_mem_Fspan {n : ℕ} {φ ψ : AdelicGL n → ℂ} (hψ : ψ ∈ Fspan φ)
    (t : Finset (GL (Fin n) FiniteAdeles)) (c : GL (Fin n) FiniteAdeles → ℂ) :
    convF t c ψ ∈ Fspan φ :=
  Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (rightFinite_mem_Fspan hψ x)

theorem self_mem_Fspan {n : ℕ} (φ : AdelicGL n → ℂ) : φ ∈ Fspan φ :=
  Submodule.subset_span ⟨1, by funext g; simp [Selberg.rightFinite]⟩

theorem Fspan_le_of_stable {n : ℕ} {V : Submodule ℂ (AdelicGL n → ℂ)}
    (hV : ∀ φ ∈ V, ∀ h, Selberg.rightFinite h φ ∈ V) {φ : AdelicGL n → ℂ} (hφ : φ ∈ V) :
    Fspan φ ≤ V :=
  Submodule.span_le.mpr fun _ ⟨x, hx⟩ => hx ▸ hV φ hφ x

theorem Reach.mem_Fspan {n : ℕ} {S : Set Place} {φ Ψ : AdelicGL n → ℂ} (h : Reach S φ Ψ) :
    Ψ ∈ Fspan φ := by
  induction h with
  | refl => exact self_mem_Fspan φ
  | step v hv t c _ _ ih => exact convF_mem_Fspan ih t c

variable {m : ℕ}

def CutAt (v : Place) (J : ℕ) (ψ : AdelicGL (m + 1) → ℂ) : Prop :=
  (∀ g : AdelicGL (m + 1), localComponent v g.2 = 1 → ∀ h : GL (Fin m) ℚ_[pr v],
    whit ψ (g.1, g.2 * liftGL v (ofP v (emb h))) ≠ 0 → h ∈ NK m J) ∧
  ∀ g : AdelicGL (m + 1), localComponent v g.2 = 1 → ∀ h : GL (Fin m) ℚ_[pr v],
    ∀ k ∈ congr (p := pr v) m J,
      whit ψ (g.1, g.2 * liftGL v (ofP v (emb (h * k)))) =
        whit ψ (g.1, g.2 * liftGL v (ofP v (emb h)))

theorem CutAt.convF {v : Place} {J : ℕ} {Φ : AdelicGL (m + 1) → ℂ} (hΦ : WhitOK Φ)
    (hC : CutAt v J Φ) {t : Finset (GL (Fin (m + 1)) FiniteAdeles)}
    (c : GL (Fin (m + 1)) FiniteAdeles → ℂ) (ht : ∀ x ∈ t, localComponent v x = 1) :
    CutAt v J (convF t c Φ) := by
  have hgx : ∀ (g : AdelicGL (m + 1)), localComponent v g.2 = 1 → ∀ x ∈ t,
      localComponent v (g.2 * x) = 1 := fun g hg x hx => by
    rw [localComponent_mul', hg, ht x hx, one_mul]
  refine ⟨fun g hg h hne => ?_, fun g hg h k hk => ?_⟩
  · rw [whit_convF_comm hΦ c ht] at hne
    obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hC.1 (g.1, g.2 * x) (hgx g hg x hx) h (right_ne_zero_of_mul hx0)
  · rw [whit_convF_comm hΦ c ht, whit_convF_comm hΦ c ht]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hC.2 (g.1, g.2 * x) (hgx g hg x hx) h k hk]

theorem CutAt.smul {v : Place} {J : ℕ} {Φ : AdelicGL (m + 1) → ℂ} (hΦ : WhitOK Φ)
    (hC : CutAt v J Φ) (a : ℂ) : CutAt v J (a • Φ) := by
  refine ⟨fun g hg h hne => ?_, fun g hg h k hk => ?_⟩
  · rw [whit_smul hΦ] at hne
    exact hC.1 g hg h (right_ne_zero_of_mul hne)
  · rw [whit_smul hΦ, whit_smul hΦ, hC.2 g hg h k hk]

theorem cut_place {φ : AdelicGL (m + 1) → ℂ} (hφ : WhitOK φ) (v : Place)
    {g₀ : AdelicGL (m + 1)} (hg₀ : localComponent v g₀.2 = 1) (hne : whit φ g₀ ≠ 0) :
    ∃ t : Finset (GL (Fin (m + 1)) FiniteAdeles), ∃ c : GL (Fin (m + 1)) FiniteAdeles → ℂ,
      (∀ x ∈ t, ∃ k : GL (Fin (m + 1)) ℚ_[pr v], x = liftGL v (ofP v k)) ∧
      ∃ M : ℕ, M ≠ 0 ∧ ∃ J : ℕ, 1 ≤ J ∧
        (∀ g : AdelicGL (m + 1), localComponent v g.2 = 1 → whit (convF t c φ) g = M * whit φ g) ∧
        CutAt v J (convF t c φ) := by
  have hk₀ : vecW φ v 1 ≠ 0 := fun H => hne (by
    have := congrFun H ⟨g₀, hg₀⟩
    rw [whit_vec v g₀]
    exact this)
  obtain ⟨W, hW, J, hJ, -, hinv, hsupp, M, hM0, hM⟩ := vec_shape hφ v hk₀ 0
  obtain ⟨t, c, ht, hWt⟩ := vec_convF hφ v hW
  refine ⟨t, c, ht, M, hM0, J, hJ, fun g hg => ?_, fun g hg h hne' => ?_, fun g hg h k hk => ?_⟩
  · rw [whit_vec v g, ← hWt 1 ⟨g, hg⟩, hM, whit_vec v g]
    show (M • vecW φ v 1) ⟨g, hg⟩ = _
    rw [Pi.smul_apply, nsmul_eq_mul]
    rfl
  · refine hsupp h fun H => hne' ?_
    have := congrFun H ⟨g, hg⟩
    rw [hWt] at this
    exact this
  · have := congrFun (hinv h k hk) ⟨g, hg⟩
    rw [hWt, hWt] at this
    exact this

theorem cut_S {φ : AdelicGL (m + 1) → ℂ} (hφ : WhitOK φ) (S : Finset Place)
    {g₀ : AdelicGL (m + 1)} (hg₀ : ∀ v ∈ S, localComponent v g₀.2 = 1) (hne : whit φ g₀ ≠ 0) :
    ∃ Φ, Reach (S : Set Place) φ Φ ∧ WhitOK Φ ∧ ∃ M : ℕ, M ≠ 0 ∧
      (∀ g : AdelicGL (m + 1), (∀ v ∈ S, localComponent v g.2 = 1) → whit Φ g = M * whit φ g) ∧
      ∀ v ∈ S, ∃ J : ℕ, 1 ≤ J ∧ CutAt v J Φ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨φ, Reach.refl, hφ, 1, one_ne_zero, fun g _ => by rw [Nat.cast_one, one_mul],
      fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert v S hvS ih =>
    obtain ⟨Φ₁, hF₁, hΦ₁, M₁, hM₁0, hM₁, hC₁⟩ :=
      ih fun w hw => hg₀ w (Finset.mem_insert_of_mem hw)
    have hv₀ := hg₀ v (Finset.mem_insert_self v S)
    have hne₁ : whit Φ₁ g₀ ≠ 0 := by
      rw [hM₁ g₀ fun w hw => hg₀ w (Finset.mem_insert_of_mem hw)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hM₁0) hne
    obtain ⟨t, c, ht, M₂, hM₂0, J, hJ, hval, hC⟩ := cut_place hΦ₁ v hv₀ hne₁
    refine ⟨convF t c Φ₁, Reach.step v (by simp) t c (hF₁.mono (by intro w hw; simp [hw])) ht,
      hΦ₁.convF t c, M₂ * M₁,
      mul_ne_zero hM₂0 hM₁0, fun g hg => ?_, fun w hw => ?_⟩
    · rw [hval g (hg v (Finset.mem_insert_self v S)),
        hM₁ g fun w hw => hg w (Finset.mem_insert_of_mem hw)]
      push_cast
      ring
    · rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact ⟨J, hJ, hC⟩
      · obtain ⟨J', hJ', hC'⟩ := hC₁ w hwS
        exact ⟨J', hJ', hC'.convF hΦ₁ c (liftGL_ne_one (fun e : w = v => hvS (e ▸ hwS)) ht)⟩

end Selberg.Automorphic.RS
