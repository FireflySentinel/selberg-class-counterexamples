module

public import New.Lift.FiltrationCone.LocalPairing
public import New.Lift.Residue.BoxPair

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP Filter Module LatticeBox
open scoped RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {R δ α β : Type} {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

section Common

variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {U : SampleSpace → α} {E : SampleSpace → β}
    {w : A.LimitFibre v} {m : ℝ}
  (cap : -m ≤ ⟪w, v.red (oppositeInfo A (pair U E))⟫) (joint : Uniform (pair U E))
include cap joint

theorem _root_.IsDedekindDomain.HeightOneSpectrum.inner_coneAdd_add_le {u : A} [IsCentered u]
    (hu : DependsOnVar u E) :
    ⟪w, v.red (u ∔ info A U)⟫ + ⟪w, v.red (info A E)⟫ ≤ ⟪w, v.red u⟫ + m := by
  set o := oppositeInfo A (pair U E)
  have dropped := calc ⟪w, v.red (u ∔ info A U)⟫ + (⟪w, v.red (info A E)⟫ + ⟪w, v.red o⟫)
    _ ≤ ⟪w, v.red (u ∔ info A U) ∔ (v.red (info A E) ∔ v.red o)⟫ := by
        grw [inner_add_inner_le, inner_add_inner_le]
    _ = ⟪w, v.red u⟫ := by
        rw [← v.red_info_coneAdd joint, v.red_coneAdd_info_coneAdd joint hu]
  linarith

theorem _root_.IsDedekindDomain.HeightOneSpectrum.inner_red_info_add_le :
    ⟪w, v.red (info A U)⟫ + ⟪w, v.red (info A E)⟫ ≤ m := by
  simpa using v.inner_coneAdd_add_le (u := 0) cap joint (.zero _)

end Common

open QuotientAddGroup in

theorem _root_.IsDedekindDomain.HeightOneSpectrum.inner_mk_add_inner_mk_le
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {w : A.LimitFibre v} {m : ℝ}
    (cap : ∀ {γ} (Z : SampleSpace → γ), -m ≤ ⟪w, v.red (oppositeInfo A Z)⟫) [AddCommGroup α]
    {W : SampleSpace → α} {Λ Λ' : AddSubgroup α} (flat : Uniform (mk' (Λ ⊓ Λ') ∘ W)) :
    letI φ (Λ) := ⟪w, v.red (info A (mk' Λ ∘ W))⟫
    φ Λ + φ Λ' ≤ φ (Λ ⊔ Λ') + m := by
  obtain ⟨_, U, joint, eq⟩ := flat.exists_mk_eq
  set k := mk' (Λ ⊔ Λ') ∘ W
  have known : k.FactorsThrough (mk' Λ' ∘ W) := .comp_left .rfl (map Λ' _ (.id α) le_sup_right)
  have given : Independent k U := joint.swap.independent.mono known .rfl
  simp only [← info_congr eq, info_pair given]
  exact v.inner_coneAdd_add_le (cap _) joint (dependsOnVar_info.mono known)

open Ideal

variable [CommRing R] [Fintype δ] {ω : Basis δ ℤ R} {q n n' : ℕ}
  {ρ : R →+* ZMod n} {π : R →+* ZMod n'} {K K' : Ideal R} {ϖ s : R}

local notation "I" => RingHom.ker π

variable (π K s) in

def shearedClass : R × R →+ (R ⧸ K) × ZMod n' :=
  ((Ideal.Quotient.mk K : R →+ R ⧸ K).comp (.coprod (.id R) (.mulLeft s))).prod
    ((π : R →+ ZMod n').comp (.snd R R))

local notation "Λ" K:max s:max => AddMonoidHom.ker (shearedClass π K s)

@[simp] theorem shearedClass_eq_zero {x y : R} :
    shearedClass π K s (x, y) = 0 ↔ x + s * y ∈ K ∧ y ∈ I := by
  simp [shearedClass, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, -map_add]

theorem shearedClass_surjective : Surjective (shearedClass π K s) := fun (z, d) => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, rfl⟩ := ZMod.ringHom_surjective π d
  exact ⟨(x - s * y, y), by simp [shearedClass]⟩

theorem sup_ker_shearedClass (le : K ≤ K') : Λ K s ⊔ Λ K' 0 = Λ (K' ⊔ span {s} * I) 0 := by
  refine (sup_le ?_ ?_).antisymm ?_ <;> intro (x, y) hxy <;>
    obtain ⟨hx, hy⟩ := shearedClass_eq_zero.1 hxy
  ·
    simpa [hy] using
      Submodule.sub_mem_sup (le hx) (mul_mem_mul (mem_span_singleton_self s) hy)
  · exact shearedClass_eq_zero.2 ⟨mem_sup_left hx, hy⟩
  ·
    obtain ⟨k, hk, _, multiple, eq⟩ := Submodule.mem_sup.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_span_singleton_mul.1 multiple
    have split : (x, y) = (s * v, -v) + (k, v + y) := by simp [add_comm _ k, eq]
    refine split ▸ AddSubgroup.add_mem_sup ?_ ?_
    all_goals simp [add_mem, hk, hv, hy]

theorem _root_.LatticeBox.info_coordMod_pow (j : ℕ) (V : SampleSpace → R) :
    info A (coordMod ω (q ^ j) ∘ V) = info A (Ideal.Quotient.mk (span {(q : R)} ^ j) ∘ V) := by
  have same (x y : R) :
      coordMod ω (q ^ j) x = coordMod ω (q ^ j) y ↔ x - y ∈ span {(q : R)} ^ j := by
    rw [← sub_eq_zero, ← map_sub]
    simp [coordMod_eq_zero_iff, ← dvd_def, span_singleton_pow, mem_span_singleton, -map_sub]
  exact info_congr (Setoid.ext fun _ _ => (same ..).trans Ideal.Quotient.eq.symm)

theorem _root_.LatticeBox.UniformMod.uniform_zmod {m} {V : SampleSpace → R} {Z : SampleSpace → β}
    (h : UniformMod m V Z) (dvd : n ∣ m) : Uniform (ρ ∘ V) :=
  (h.uniform_comp (ρ : R →+ ZMod n) (ZMod.ringHom_surjective ρ) fun x => by
    simp [(ZMod.natCast_eq_zero_iff ..).2 dvd]).1

namespace IsBoxPair

open QuotientAddGroup

variable {X Y : SampleSpace → R} (box : IsBoxPair ω q X Y)
include box

theorem uniform_pair (left : n ∣ q) (right : n' ∣ q) : Uniform (pair (ρ ∘ X) (π ∘ Y)) :=
  (box.independent.comp _ _).uniform_pair (box.uniformMod_left.uniform_zmod (left.pow (by simp)))
    (box.uniformMod_right.uniform_zmod (right.pow (by simp)))

local notation "Q" i:max => span {(q : R)} ^ i

theorem uniform_mk_inf_far (mem : ↑q ∈ I) :
    Uniform (mk' (Λ (Q 7) (q ^ 3) ⊓ Λ (Q 6) 0) ∘ pair X Y) := by
  refine box.uniformMod_left.uniform_comp_pair box.uniformMod_right (mk'_surjective _)
    (fun x => ⟨-(q ^ 3 * x), ?_⟩) fun y => ?_
  all_goals
    simp [mul_mem_right, (I).pow_mem_of_mem mem, ← mul_assoc, ← pow_add, span_singleton_pow]

theorem uniform_mk_inf_near (mem : ↑q ∈ I) (mem' : (q ^ 4 : R) ∈ K) :
    Uniform (mk' (Λ (Q 6) ϖ ⊓ Λ K 0) ∘ pair X Y) := by
  refine box.uniformMod_right.uniform_comp_pair box.uniformMod_left
    (π := (mk' _).comp (.prod (.snd R R) (.fst R R)))
    ((mk'_surjective _).comp Prod.swap_surjective) (fun y => ⟨-(q ^ 4 * (ϖ * y)), ?_⟩) fun x => ?_
  ·
    simp [mul_mem_right, (I).pow_mem_of_mem mem, mem', mul_left_comm ϖ]
  ·
    simp [mul_mem_right, K.pow_mem_of_pow_mem mem', span_singleton_pow]

variable {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {w : A.LimitFibre v} {m : ℝ}
  (cap : ∀ {γ} (Z : SampleSpace → γ), -m ≤ ⟪w, v.red (oppositeInfo A Z)⟫)
include cap

local notation "φ" Z:max => ⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A Z)⟫

theorem sub_inner_red_info_le (eq : span {(q ^ 3 : R), ϖ} * I = RingHom.ker ρ) (dvd : n' ∣ q) :
    letI e (i) (s : R) := m - φ (coordMod ω (q ^ i) ∘ (X + s • Y)) - φ (π ∘ Y)
    m - φ (pair (ρ ∘ X) (π ∘ Y)) ≤ e 7 (q ^ 3) + e 6 0 + e 6 ϖ := by
  let W := pair X Y
  let ψ (L : AddSubgroup (R × R)) := φ (mk' L ∘ W)
  let M (K s) := ψ (Λ K s)
  have classes (K s) : φ (pair (Ideal.Quotient.mk K ∘ (X + s • Y)) (π ∘ Y)) = M K s := by
    change φ (kerLift (shearedClass π K s) ∘ mk' (Λ K s) ∘ W) = _
    rw [info_comp_of_injective (kerLift_injective _)]
  have split {L i s} (h : Uniform (mk' L ∘ W)) (le : L ≤ Λ (Q i) s) :
      φ (coordMod ω (q ^ i) ∘ (X + s • Y)) + φ (π ∘ Y) ≤ M (Q i) s := by
    let U := Ideal.Quotient.mk (Q i) ∘ (X + s • Y)
    have flat : Uniform (pair U (π ∘ Y)) := h.comp <|
      .of_surjective_addMonoidHom (lift L _ le) (.of_comp (g := mk' L) shearedClass_surjective)
    grw [info_coordMod_pow, ← classes, v.red_info_pair flat, inner_add_inner_le]
  have deficit_le {K K' K'' s} (le : K ≤ K') (sum : K' ⊔ span {s} * I = K'')
      (h : Uniform (mk' (Λ K s ⊓ Λ K' 0) ∘ W)) : m - M K'' 0 ≤ m - M K s + (m - M K' 0) := by
    have supermodular := calc M K s + M K' 0
      _ ≤ ψ (Λ K s ⊔ Λ K' 0) + m := v.inner_mk_add_inner_mk_le cap h
      _ = M K'' 0 + m := by rw [sup_ker_shearedClass le, sum]
    linarith
  set J := RingHom.ker ρ
  have mem : ↑q ∈ I := by simpa [RingHom.mem_ker, ZMod.natCast_eq_zero_iff]
  let K := span {(q ^ 3 : R)} * I
  have mem_K : (q ^ 4 : R) ∈ K := pow_succ (q : R) 3 ▸ mul_mem_mul (mem_span_singleton_self _) mem
  have le : Q 6 ≤ K := by simp [span_singleton_pow, span_le, K.pow_mem_of_pow_mem mem_K]
  have sum : K ⊔ span {ϖ} * I = J := by rw [← eq, span_insert, Ideal.sup_mul]
  have far := box.uniform_mk_inf_far mem
  have near := box.uniform_mk_inf_near (ϖ := ϖ) mem mem_K
  have first : m - M K 0 ≤ m - M (Q 7) (q ^ 3) + (m - M (Q 6) 0) :=
    deficit_le (pow_le_pow_right (Nat.le_succ 6)) (sup_eq_right.2 le) far
  have second : m - M J 0 ≤ m - M (Q 6) ϖ + (m - M K 0) := deficit_le le sum near
  have residues : φ (pair (ρ ∘ X) (π ∘ Y)) = M J 0 := by
    rw [← classes, zero_smul, add_zero,
      ← info_comp_of_injective (ρ.kerLift_injective.prodMap injective_id)]
    rfl
  linarith only [residues, first, second, split far inf_le_left, split far inf_le_right,
    split near inf_le_left]

end IsBoxPair

end FiltrationCone
