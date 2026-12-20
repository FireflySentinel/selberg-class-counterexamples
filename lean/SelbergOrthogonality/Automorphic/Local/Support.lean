module

public import SelbergOrthogonality.Automorphic.Local.Kirillov

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime]

def NK (n J : ℕ) : Set (GL (Fin n) ℚ_[p]) :=
  {h | ∃ u k : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) ∧ k ∈ congr n J ∧ h = u * k}

theorem unip_topM {n : ℕ} {u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]} (hu : Unip u) :
    Unip (topM u) :=
  ⟨fun i => hu.1 i.castSucc, fun _ _ hij => hu.2 _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩

theorem topM_embM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ_[p]) : topM (embM A) = A := by
  funext _ _; simp [topM, embM]

theorem mem_NK_of_emb {n J : ℕ} {h : GL (Fin n) ℚ_[p]} (hh : emb h ∈ NK (n + 1) J) : h ∈ NK n J := by
  obtain ⟨u, k, hu, hk, he⟩ := hh
  have hk' : lastRow ((k : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) =
      eLast (n + 1) := by
    rw [← lastRow_unip_mul hu, ← Units.val_mul, ← he, coe_emb, lastRow_embM]
  have hki := lastRow_inv hk'
  refine ⟨h * (topGL k)⁻¹, topGL k, ?_, topGL_mem_congr hk' hk, (inv_mul_cancel_right _ _).symm⟩
  have hue : u = emb h * k⁻¹ := by rw [he, mul_inv_cancel_right]
  have : ((h * (topGL k)⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) =
      topM (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) := by
    rw [Units.val_mul, coe_topGL_inv hk', hue, Units.val_mul,
      topM_mul_of_lastRow (by rw [coe_emb, lastRow_embM]) hki, coe_emb, topM_embM]
  rw [this]
  exact unip_topM hu

theorem emb_mem_NK {n J : ℕ} {h : GL (Fin n) ℚ_[p]} (hh : h ∈ NK n J) : emb h ∈ NK (n + 1) J := by
  obtain ⟨u, k, hu, hk, rfl⟩ := hh
  exact ⟨emb u, emb k, by rw [coe_emb]; exact hu.blk 0, emb_mem_congr hk, map_mul _ _ _⟩

def embIter {n : ℕ} : (r : ℕ) → GL (Fin n) ℚ_[p] →* GL (Fin (n + r)) ℚ_[p]
  | 0 => MonoidHom.id _
  | r + 1 => (emb (n := n + r)).comp (embIter r)

theorem embIter_mem_NK_iff {n J : ℕ} (r : ℕ) {h : GL (Fin n) ℚ_[p]} :
    embIter r h ∈ NK (n + r) J ↔ h ∈ NK n J := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact ⟨fun hh => ih.mp (mem_NK_of_emb hh), fun hh => emb_mem_NK (ih.mpr hh)⟩

theorem embIter_mem_congr {n J : ℕ} (r : ℕ) {k : GL (Fin n) ℚ_[p]} (hk : k ∈ congr n J) :
    embIter r k ∈ congr (n + r) J := by
  induction r with
  | zero => exact hk
  | succ r ih => exact emb_mem_congr ih

theorem unip_embIter {n : ℕ} (r : ℕ) {u : GL (Fin n) ℚ_[p]}
    (hu : Unip (u : Matrix (Fin n) (Fin n) ℚ_[p])) :
    Unip ((embIter r u : GL (Fin (n + r)) ℚ_[p]) : Matrix (Fin (n + r)) (Fin (n + r)) ℚ_[p]) := by
  induction r with
  | zero => exact hu
  | succ r ih =>
    change Unip ((emb (embIter r u) : GL (Fin (n + r + 1)) ℚ_[p]) :
      Matrix (Fin (n + r + 1)) (Fin (n + r + 1)) ℚ_[p])
    rw [coe_emb]; exact ih.blk 0

theorem psiN_embIter (ψ : AddChar ℚ_[p] ℂ) {n : ℕ} (r : ℕ) (u : GL (Fin n) ℚ_[p]) :
    psiN ψ ((embIter r u : GL (Fin (n + r)) ℚ_[p]) : Matrix (Fin (n + r)) (Fin (n + r)) ℚ_[p]) =
      psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change psiN ψ ((emb (embIter r u) : GL (Fin (n + r + 1)) ℚ_[p]) :
      Matrix (Fin (n + r + 1)) (Fin (n + r + 1)) ℚ_[p]) = _
    rw [coe_emb, psiN_embM, ih]

variable {ψ ψ' : AddChar ℚ_[p] ℂ} {E E' F : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F] [Module ℂ F]

theorem pair_psiN (hψψ' : ∀ x, ψ x * ψ' x = 1) (B : E →ₗ[ℂ] E' →ₗ[ℂ] F) {n : ℕ}
    (u : Matrix (Fin n) (Fin n) ℚ_[p]) (a : E) (b : E') :
    B (psiN ψ u • a) (psiN ψ' u • b) = B a b := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, psiN, psiN, mul_comm, hψψ', one_smul]

theorem pair_embIter (hψψ' : ∀ x, ψ x * ψ' x = 1) (B : E →ₗ[ℂ] E' →ₗ[ℂ] F) {n r J : ℕ}
    {f : GL (Fin (n + r)) ℚ_[p] → E} {f' : GL (Fin n) ℚ_[p] → E'}
    (hf : ∀ u h : GL (Fin (n + r)) ℚ_[p], Unip (u : Matrix (Fin (n + r)) (Fin (n + r)) ℚ_[p]) →
      f (u * h) = psiN ψ (u : Matrix (Fin (n + r)) (Fin (n + r)) ℚ_[p]) • f h)
    (hfinv : ∀ h, ∀ k ∈ congr (n + r) J, f (h * k) = f h)
    (hfsupp : ∀ h, f h ≠ 0 → h ∈ NK (n + r) J)
    (hf' : ∀ u h : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) →
      f' (u * h) = psiN ψ' (u : Matrix (Fin n) (Fin n) ℚ_[p]) • f' h)
    (hf'inv : ∀ h, ∀ k ∈ congr n J, f' (h * k) = f' h) (h : GL (Fin n) ℚ_[p]) :
    B (f (embIter r h)) (f' h) = Set.indicator (NK n J) (fun _ => B (f 1) (f' 1)) h := by
  classical
  by_cases hh : h ∈ NK n J
  · rw [Set.indicator_of_mem hh]
    obtain ⟨u, k, hu, hk, rfl⟩ := hh
    have e1 : f (embIter r (u * k)) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[p]) • f 1 := by
      rw [map_mul, hf _ _ (unip_embIter r hu), psiN_embIter, ← one_mul (embIter r k),
        hfinv 1 _ (embIter_mem_congr r hk)]
    have e2 : f' (u * k) = psiN ψ' (u : Matrix (Fin n) (Fin n) ℚ_[p]) • f' 1 := by
      rw [hf' _ _ hu, ← one_mul k, hf'inv 1 _ hk]
    rw [e1, e2, pair_psiN hψψ']
  · rw [Set.indicator_of_notMem hh]
    have : f (embIter r h) = 0 := by
      by_contra hc; exact hh ((embIter_mem_NK_iff r).mp (hfsupp _ hc))
    rw [this, map_zero, LinearMap.zero_apply]

end Selberg.Automorphic.Local
