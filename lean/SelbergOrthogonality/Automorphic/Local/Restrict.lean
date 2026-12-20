module

public import SelbergOrthogonality.Automorphic.Local.Space

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime] {ψ : AddChar ℚ_[p] ℂ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {n : ℕ}

def resSpace (M : Submodule ℂ (GL (Fin (n + 1)) ℚ_[p] → E)) (L : Set (GL (Fin (n + 1)) ℚ_[p])) :
    Submodule ℂ (GL (Fin n) ℚ_[p] → E) where
  carrier := {g | ∃ f ∈ M, (∀ h, f h ≠ 0 → h ∈ L) ∧ g = fun h' => f (emb h')}
  zero_mem' := ⟨0, M.zero_mem, fun _ hh => absurd rfl hh, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f₁, hf₁, hs₁, rfl⟩ ⟨f₂, hf₂, hs₂, rfl⟩
    refine ⟨f₁ + f₂, M.add_mem hf₁ hf₂, fun h hh => ?_, rfl⟩
    by_contra hL
    have h1 : f₁ h = 0 := by by_contra hc; exact hL (hs₁ h hc)
    have h2 : f₂ h = 0 := by by_contra hc; exact hL (hs₂ h hc)
    exact hh (by simp [h1, h2])
  smul_mem' := by
    rintro c _ ⟨f, hf, hs, rfl⟩
    refine ⟨c • f, M.smul_mem c hf, fun h hh => hs h fun hc => hh (by simp [hc]), rfl⟩

theorem unip_embM {u : Matrix (Fin n) (Fin n) ℚ_[p]} (hu : Unip u) : Unip (embM u) := hu.blk 0

theorem unip_colM (b : Fin n → ℚ_[p]) : Unip (colM b) := unip_one.blk b

open scoped Classical in
theorem resSpace_kspace (hψ : StdChar ψ) {M : Submodule ℂ (GL (Fin (n + 1)) ℚ_[p] → E)}
    (hM : WSpace ψ (n + 1) M) {L : Set (GL (Fin (n + 1)) ℚ_[p])}
    (hL : ∀ h : GL (Fin (n + 1)) ℚ_[p],
      lastRow (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = eLast (n + 1) → h ∈ L)
    (hloc : ∀ f ∈ M, (fun h => if h ∈ L then f h else 0) ∈ M) : KSpace ψ n (resSpace M L) := by
  classical
  have hembL : ∀ h' : GL (Fin n) ℚ_[p], emb h' ∈ L := fun h' => hL _ (by rw [coe_emb, lastRow_embM])
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨f, hf, hs, rfl⟩ u h hu
    simp only [map_mul]
    rw [hM.equiv f hf (emb u) (emb h) (by rw [coe_emb]; exact unip_embM hu), coe_emb, embM,
      psiN_blk]
    simp [lastEntry]
  · rintro _ ⟨f, hf, hs, rfl⟩
    obtain ⟨m, hm⟩ := hM.smooth f hf
    exact ⟨m, fun h k hk => by simp only [map_mul]; exact hm _ _ (emb_mem_congr hk)⟩
  · rintro _ ⟨f, hf, hs, rfl⟩ g
    refine ⟨fun h => if h ∈ L then f (h * emb g) else 0, hloc _ (hM.translate f hf (emb g)),
      fun h hh => by by_contra hc; exact hh (by simp [hc]), ?_⟩
    funext h'
    simp [hembL h', map_mul]
  · rintro _ ⟨f, hf, hs, rfl⟩ x
    refine ⟨fun h => if h ∈ L then f (h * colU x) else 0, hloc _ (hM.translate f hf (colU x)),
      fun h hh => by by_contra hc; exact hh (by simp [hc]), ?_⟩
    funext h'
    simp only [hembL h', ↓reduceIte]
    rw [emb_mul_colU, hM.equiv f hf _ _ (by rw [coe_colU]; exact unip_colM _), coe_colU,
      psiN_colM, lastEntry_mulVec]
  · rintro _ ⟨f, hf, hs, rfl⟩
    obtain ⟨m, hm⟩ := hM.smooth f hf
    refine ⟨m, fun h' hne i => ?_⟩
    set b : Fin n → ℚ_[p] := Pi.single i ((p : ℚ_[p]) ^ (m : ℤ))
    have hb : ∀ l, ‖b l‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := fun l => by
      by_cases hl : l = i
      · subst hl; simp [b]
      · simp [b, hl]
    have h1 := hm (emb h') (colU b) (colU_mem_congr hb)
    rw [emb_mul_colU, hM.equiv f hf _ _ (by rw [coe_colU]; exact unip_colM _), coe_colU,
      psiN_colM, lastEntry_mulVec] at h1
    have h2 : ψ (lastRow ((h' : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ b) = 1 := by
      by_contra hc
      have : (ψ (lastRow ((h' : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ b) - 1) •
          f (emb h') = 0 := by rw [sub_smul, one_smul, h1, sub_self]
      exact hne ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc))
    rw [hψ] at h2
    have e : lastRow ((h' : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ b =
        lastRow ((h' : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i *
          (p : ℚ_[p]) ^ (m : ℤ) := by
      simp [b, dotProduct_single]
    rw [e, norm_mul, norm_zpow_p] at h2
    have hpos := bnd_pos (p := p) (-(m : ℤ))
    calc ‖lastRow ((h' : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i‖
        = ‖lastRow ((h' : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i‖ *
            (p : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (m : ℤ) := by
          rw [mul_assoc, ← zpow_add₀ (ne_of_gt (by linarith [one_lt_p (p := p)])),
            neg_add_cancel, zpow_zero, mul_one]
      _ ≤ 1 * (p : ℝ) ^ (m : ℤ) := mul_le_mul_of_nonneg_right h2 (bnd_pos _).le
      _ = _ := one_mul _

end Selberg.Automorphic.Local
