module

public import New.ModP.SpectralMeasure.Orbit.Lines

@[expose] public section

open Matrix ValuedModule MeasureTheory

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : NNReal}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile}

local notation "R" => ZMod (p ^ n)
local notation "X" => ValuedModule.Sub (S.characters n δ)
local notation "𝒳" => ValuedModule.Carrier (S.characters n δ)
local notation "π" => (p : R) ^ (n - 1)

def torsionDiagonal (d : ℕ) : X (Fin 2) := .comap !![1, -1; p ^ d, 0] ⊥

local notation "Λ" d:max => (torsionDiagonal d : X (Fin 2))

@[simp] theorem mem_torsionDiagonal {d} {a : Fin 2 → 𝒳} :
    a ∈ Λ d ↔ a 0 = a 1 ∧ (p : R) ^ d • a 0 = 0 := by
  simp [torsionDiagonal, funext_iff, onTuples_apply, add_neg_eq_zero]

theorem HasOrbit.ker {d q : ℕ} (h : HasOrbit (Λ d) ![0, q]) {σ τ : Type} [Fintype σ] [Fintype τ]
    [DecidableEq σ] {C : Matrix τ σ R} {T : Finset σ}
    (killed : ∀ a ∈ (.comap C ⊥ : X σ), ∀ r, (p : R) ^ d • ∑ k ∈ T, C r k • a k = 0) :
    HasOrbit (.comap C ⊥ : X σ) (if · ∈ T then 0 else q) := by
  let sides (r) : Matrix (Fin 2) σ R :=
    of ![fun k => if k ∈ T then C r k else 0, fun k => if k ∈ Tᶜ then -C r k else 0]
  have same : .comap C ⊥ = Finset.univ.inf fun r => (Λ d).comap (sides r) := Sub.ext fun a =>
    calc _ ↔ ∀ r, ∑ k, C r k • a k = 0 ∧ (p : R) ^ d • ∑ k ∈ T, C r k • a k = 0 := by
          simpa [onTuples_apply, funext_iff, forall_and] using killed a
      _ ↔ _ := by
          simp [sides, Sub.mem_finset_inf, onTuples_apply, -Finset.mem_compl,
            eq_neg_iff_add_eq_zero, Finset.sum_add_sum_compl]
  exact same ▸ .finset_inf fun r _ => h.comap (by simp +contextual [IsGraded, sides])

theorem HasOrbit.torsionDiagonal_succ {d q : ℕ} (h : HasOrbit (Λ (d + 1)) ![0, q]) :
    HasOrbit (Λ (d + 2)) ![0, p * q] := by
  let C : Matrix (Fin 2 ⊕ Fin (p + 1)) (Option (Fin (p + 1))) R := of <| Sum.elim
    ![(·.elim (p ^ (d + 1) * p) 0), (·.elim (p + 1) (-1))]
    fun j => (·.elim p (-Pi.single j p))
  let y : X _ := .comap C ⊥
  have mem (a) : a ∈ y ↔ (p : R) ^ (d + 1) • (p : R) • a none = 0 ∧
      (p : R) • a none + a none = ∑ j, a (some j) ∧
      ∀ j, (p : R) • a none = (p : R) • a (some j) := by
    simp [y, C, funext_iff, onTuples_apply, Pi.single_apply, add_smul, mul_smul, add_neg_eq_zero,
      and_assoc]
  let w (i : Fin (p + 1)) (k) := if k ∈ ({none, some i} : Finset _) then 0 else q
  have orbit (i) : HasOrbit y (w i) := h.ker fun a ha r => by
    obtain ⟨torsion, -, multiple⟩ := (mem a).1 ha
    have close : (p : R) ^ (d + 1) • a i = (p : R) ^ (d + 1) • a none := by
      simp only [pow_succ, mul_smul, multiple i]
    obtain ⟨c, hc⟩ : (p : R) ∣ C r none + C r i := by
      obtain r | j := r
      · fin_cases r <;> simp [C]
      · simp [C, Pi.single_apply, apply_ite]
    calc _ = (C r none + C r i) • (p : R) ^ (d + 1) • a none := by
          simp [smul_comm ((p : R) ^ (d + 1)), add_smul, close]
      _ = 0 := by rw [hc, mul_comm, mul_smul, smul_comm (p : R), torsion, smul_zero]
  have total : HasOrbit y (∑ i, w i) :=
    Finset.sum_induction w _ (fun _ _ => HasOrbit.add) .zero fun i _ => orbit i
  have weights (k) : (∑ i, w i) k = ![0, p * q] (k.elim 0 1) := by
    cases k <;> simp [w, Finset.sum_ite, Finset.filter_ne]
  have preimage : y.comap (selectionMatrix R (·.elim 0 1)) = Λ (d + 2) := Sub.ext fun a =>
    calc _ ↔ (p : R) ^ (d + 2) • a 0 = 0 ∧
          (p : R) • a 0 + a 0 = (p : R) • a 1 + a 1 ∧ (p : R) • a 0 = (p : R) • a 1 := by
          simp [mem, add_smul, ← Nat.cast_smul_eq_nsmul R, pow_succ, mul_smul]
      _ ↔ _ := by grind [mem_torsionDiagonal]
  exact preimage ▸ total.comap (isGraded_selectionMatrix _ weights)

variable [NeZero n]

local notation "P" k:max => nsmulAddMonoidHom (p ^ k)

theorem smul_eq_zero_iff_exists {a : 𝒳} : (p : R) • a = 0 ↔ ∃ u, π • u = a := by
  refine ⟨fun zero => ?_, fun ⟨u, eq⟩ => by
    simp [← eq, smul_smul, mul_pow_sub_one (NeZero.ne n), ZMod.natCast_pow_eq_zero_of_le]⟩
  let V := S.filtration n (.onAllDigits δ)
  have free : V.kernel (P 1) = V.restrict (P (n - 1)) := by
    have digits : n - 1 + 1 = n := Nat.sub_add_cancel NeZero.one_le
    rw [S.kernel_pow fun _ _ => rfl, ← S.restrict_filtration_onLowDigits digits.le, digits,
      filtration_onLowDigits_self]
  let kernel : X Unit := .comap ((p : R) • 1 : Matrix Unit Unit R) ⊥
  let image : X Unit := .map (π • 1 : Matrix Unit Unit R) ⊤
  let tuple := Pi.constAddMonoidHom Unit R
  let scale (c : R) := DistribSMul.toAddMonoidHom (Unit → R) c
  have along {c : R} {x y : X Unit} (maps : c • 1 ∈ x.hom y) :
      x.family.LeAlong (scale c) y.family :=
    (mem_hom_iff_leAlong.1 maps).congr (by simp [scale])
  have below : kernel.family.LeAlong tuple (V.kernel (P 1)) := by
    have inside : kernel.family.LeAlong tuple V :=
      .of_le_left family_le (piFiltration_leAlong_iff.2 fun _ => le_self)
    have killed : kernel.family.LeAlong (scale p ∘ tuple) 0 :=
      (along (Sub.mem_hom_infComap ⊤ _ ⊥)).trans (by simp [family_bot, LeAlong.zero_left])
    have commute : scale p ∘ tuple = tuple ∘ P 1 := by simp [scale, tuple, funext_iff]
    exact leAlong_meetAlong inside (commute ▸ killed)
  have above : (V.restrict (P (n - 1))).LeAlong (· ()) image.family := by
    have whole : (⊤ : X Unit).family.LeAlong (scale π) image.family :=
      along (Sub.mem_hom_mapSup ⊤ _ ⊥)
    have entry : V.LeAlong (fun u => scale π u ()) image.family :=
      piFiltration_leAlong_iff.1 (by rwa [family_top] at whole) ()
    exact restrict_leAlong_iff.2 (entry.congr (by simp [scale]))
  have le : kernel ≤ image := le_iff_family_le.2 (below.trans (free ▸ above))
  have mem : (fun _ => a) ∈ kernel := by simpa [kernel, funext_iff]
  obtain ⟨u, -, eq⟩ := Sub.mem_map.1 (le mem)
  exact ⟨u (), by simpa using congrFun eq ()⟩

theorem hasOrbit_diagonal (base : HasOrbit (S.line δ π) ![0, 1]) :
    HasOrbit (S.line δ (1 : R)) ![0, p ^ n] := by
  have image : Λ 1 = (S.line δ π).map !![π, 0; 0, 1] := Sub.ext fun a =>
    calc _ ↔ ∃ u, π • u = a 0 ∧ π • u = a 1 := by
          grind [mem_torsionDiagonal, pow_one, smul_eq_zero_iff_exists]
      _ ↔ _ := by simp [Sub.mem_map, Fin.exists_fin_succ_pi, funext_iff, onTuples_apply]
  have all (d) : HasOrbit (Λ (d + 1)) ![0, p ^ d] := by
    induction d with
    | zero => exact image ▸ base.map (by simp [IsGraded])
    | succ d ih => exact pow_succ' p d ▸ ih.torsionDiagonal_succ
  have diagonal : S.line δ 1 = Λ (n + 1) := by simp [Sub.ext_iff, ZMod.natCast_pow_eq_zero_of_le]
  exact diagonal ▸ all n

end ModP.SpectralMeasure
