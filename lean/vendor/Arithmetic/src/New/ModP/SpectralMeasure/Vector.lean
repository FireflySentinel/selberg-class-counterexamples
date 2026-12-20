module

public import New.ModP.SpectralMeasure.Laws
public import Lib.Polynomial.ProjectiveLine.JetFamily
public import Lib.Probability.Independent

@[expose] public section

open Function Discrete CatZeroCone Matrix
open scoped NNReal RealInnerProductSpace

noncomputable section

open Classical in

@[simp] def DependsOnHeavier {R σ τ ω : Type} [CommRing R] [Fintype σ] [LE ω]
    (g : (σ → R) →ₗ[R] τ → R) (d : τ → ω) (a : σ → ω) : Prop :=
  ∀ i j, g.toMatrix' i j ≠ 0 → d i ≤ a j

namespace ModP.SpectralMeasure

open DigitProfile CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  (S : SpectralMeasure W 𝔥) {n : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {A A' : σ → DigitProfile}
  {E : SampleSpace → σ → ZMod (p ^ n)} {ϱ : ℝ≥0}

theorem inner_piFiltration (A A' : σ → DigitProfile) : ⟪S.piFiltration n A, S.piFiltration n A'⟫ =
    ∑ α, ⟪S.filtration n (A α), S.filtration n (A' α)⟫ := by
  have hE := uniform_uniformVariable (σ → ZMod (p ^ n))
  rw [← inner_coneSum_apply hE, ← S.piFiltration_eq_coneSum _ _ hE,
    ← S.piFiltration_eq_coneSum _ _ hE, inner_apply]

theorem inner_piFiltration_add (B A A' : σ → DigitProfile) :
    ⟪S.piFiltration n B, S.piFiltration n (A + A')⟫ =
      ⟪S.piFiltration n B, S.piFiltration n A⟫ + ⟪S.piFiltration n B, S.piFiltration n A'⟫ := by
  simp [inner_piFiltration, inner_filtration_add, Finset.sum_add_distrib]

theorem piFiltration_add (A A' : σ → DigitProfile) :
    S.piFiltration n (A + A') = S.piFiltration n A ∔ S.piFiltration n A' := by
  apply eq_coneAdd_of_inner_eq_add <;> apply inner_piFiltration_add

theorem piFiltration_smul (t : ℝ≥0) (A : σ → DigitProfile) :
    S.piFiltration n (t • A) = t • S.piFiltration n A := by
  simp [piFiltration, filtration_smul, map_coneSum _ (smul_coneAdd t)]

theorem piFiltration_zero : S.piFiltration (σ := σ) n 0 = 0 := by
  simpa using S.piFiltration_smul (σ := σ) 0 0

variable (E) in

theorem isFlat_range_piFiltration : IsFlat (Set.range (S.piFiltration n · E)) :=
  isFlat_range ⟨0, by simp [piFiltration_zero]⟩ (· + ·) fun _ _ _ => by
    simp only [inner_apply, inner_piFiltration_add]

theorem piFiltration_one_eq : S.piFiltration (σ := σ) n 1 = 1 := CenteredFamily.ext fun E hE => by
  simp [S.piFiltration_eq_coneSum _ _ hE, filtration_one, hE, hE.apply, info_tuple hE]

section Join

variable {S} {Θ : Type} [Finite Θ] [Nonempty Θ] {y : CenteredFamily W.M.Filtration Θ}

theorem _root_.ModP.CenteredFamily.LeAlong.piFiltration {Γ : Type} [Finite Γ] [AddCommGroup Γ]
    {z : CenteredFamily W.M.Filtration Γ} {f : ZMod (p ^ n) → Γ} {α : σ}
    (h : LeAlong f z (S.filtration n (A α))) :
    LeAlong (fun v => f (v α)) z (S.piFiltration n A) := by
  classical
  rw [← coneSum_single α z]
  refine .coneSum_coneSum _ fun β => ?_
  obtain rfl | ne := eq_or_ne β α
  · simpa using! h.comap_right (isBalanced_eval β)
  · simpa [ne] using .zero_left

theorem _root_.ModP.CenteredFamily.LeAlong.single_piFiltration [DecidableEq σ]
    {g : Θ → ZMod (p ^ n)} {α : σ} (h : LeAlong g (S.filtration n (A α)) y) :
    LeAlong (fun d => Pi.single α (g d)) (S.piFiltration n A) y := by
  rw [← coneSum_single α y]
  refine .coneSum_coneSum _ fun β => ?_
  refine .comap_left ?_ (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) β) _ rfl
  obtain rfl | ne := eq_or_ne β α
  · simpa [comp_def] using h
  · exact LeAlong.zero.congr (by simp [ne])

theorem piFiltration_leAlong_iff {f : Θ → σ → ZMod (p ^ n)} :
    LeAlong f (S.piFiltration n A) y ↔ ∀ α, LeAlong (f · α) (S.filtration n (A α)) y := by
  refine ⟨fun h α => (LeAlong.trans (g := Pi.evalAddMonoidHom _ α) le_self.piFiltration h :),
    fun h => ?_⟩
  classical
  exact .congr (.sum fun α => (h α).single_piFiltration) (by simp [Finset.univ_sum_single])

theorem _root_.ModP.CenteredFamily.LeAlong.piFiltration_of_forall_eq {f : Θ → σ → ZMod (p ^ n)}
    {g : Θ → τ → ZMod (p ^ n)} {B : τ → DigitProfile} (h : LeAlong f (S.piFiltration n A) y)
    (among : ∀ t, B t ≠ 0 → ∃ s, B t = A s ∧ ∀ d, f d s = g d t) :
    LeAlong g (S.piFiltration n B) y := by
  refine piFiltration_leAlong_iff.2 fun t => ?_
  by_cases zero : B t = 0
  · simpa [zero, filtration_zero] using .zero_left
  · obtain ⟨s, weight, entry⟩ := among t zero
    exact weight ▸ (piFiltration_leAlong_iff.1 h s).congr entry

end Join

theorem piFiltration_mono (h : A ≤ A') : S.piFiltration n A ≤ S.piFiltration n A' :=
  piFiltration_leAlong_iff.2 fun α =>
    LeAlong.piFiltration (f := id) (S.filtration_mono fun i _ => h α i)

theorem piFiltration_le_smul_one (h : A ≤ ϱ • 1) : S.piFiltration n A ≤ ϱ • 1 := by
  simpa only [piFiltration_smul, piFiltration_one_eq] using S.piFiltration_mono (n := n) h

instance isSelfAbsorbing_piFiltration (A : σ → DigitProfile) :
    (S.piFiltration n A).IsSelfAbsorbing :=
  ⟨S.piFiltration_mono le_rfl, (exists_le_smul_one A).imp fun _ => S.piFiltration_le_smul_one⟩

variable {S} in

theorem piFiltration_leAlong {A' : τ → DigitProfile}
    (T : (σ → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] τ → ZMod (p ^ n))
    (le : DependsOnHeavier T A' A) :
    (S.piFiltration n A').LeAlong T (S.piFiltration n A) := by
  classical
  refine piFiltration_leAlong_iff.2 fun t =>
    .congr (.sum (f := fun s v => T.toMatrix' t s * v s) fun s => ?_) fun v => ?_
  · by_cases zero : T.toMatrix' t s = 0
    · simpa only [zero, zero_mul] using! LeAlong.zero
    · exact (leAlong_const_mul_of_le (S.filtration_mono fun i _ => le t s zero i) _).piFiltration
  · rw [← LinearMap.toMatrix'_mulVec, Finset.sum_apply, mulVec, dotProduct]

theorem piFiltration_comp_comap (i : τ ↪ σ) (zero : ∀ s ∉ Set.range i, A s = 0) :
    (S.piFiltration n (A ∘ i)).comap (· ∘ i) (isBalanced_restrict i.injective) =
      S.piFiltration n A := by
  refine eq_of_le_of_ge ?_ ?_
  · have terms : LeAlong (· ∘ i) (S.piFiltration n (A ∘ i)) (S.piFiltration n A) :=
      le_self.piFiltration_of_forall_eq fun t _ => ⟨i t, rfl, fun _ => rfl⟩
    exact terms.comap_left (LinearMap.funLeft ℕ _ i).toAddMonoidHom _ rfl
  · refine (le_self.comap_right (π := (· ∘ i)) _).piFiltration_of_forall_eq fun s ne => ?_
    obtain ⟨t, rfl⟩ := not_imp_comm.1 (zero s) ne
    exact ⟨t, rfl, fun _ => rfl⟩

end ModP.SpectralMeasure
