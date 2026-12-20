module

public import Lib.Polynomial.ProjectiveLine.RationalMap
public import New.Foundations.RankModule.Filtration

@[expose] public section

open Polynomial RankModule ValuedModule

namespace ParabolicBundle

variable {K : Type} [Field K] {M N : RankModule K}

section Counts

variable {e : ℕ}

noncomputable abbrev _root_.ValuedModule.Sub.valuesAt (A : M.Sub (Fin e)) (s : OnePoint K) :
    M.Sub Unit :=
  A.map (jetRow s e 0)

@[gcongr] theorem valuesAt_mono {A B : M.Sub (Fin e)} (le : A ≤ B) (s) :
    A.valuesAt s ≤ B.valuesAt s :=
  Sub.map_mono _ le

noncomputable abbrev mulLocalParameter (s : OnePoint K) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) K :=
  mulMatrix (localParameter s) e (e + 1)

theorem moduleJet_mul_localParameter (s : OnePoint K) (x : Fin e → M.Carrier) :
    letI y := (mulLocalParameter s e).onTuples x
    moduleJet s y 0 = 0 ∧ ∀ j, moduleJet s y (j + 1) = moduleJet s x j := by
  have shift (j) : jetRow s (e + 1) j * mulLocalParameter s e =
      if 1 ≤ j then jetRow s e (j - 1) else 0 := by
    simpa using jetRow_mul_mulMatrix s (n := 1) rfl j
  simp [moduleJet, ← Matrix.onTuples_mul, shift]

open scoped Matrix.Module in

theorem bijective_moduleJet (s : OnePoint K) :
    Function.Bijective fun (x : Fin e → M.Carrier) (j : Fin e) => moduleJet s x j :=
  (isUnit_jetMatrix s e).smul_bijective (β := Fin e → M.Carrier)

theorem eq_zero_of_moduleJet_eq_zero (s : OnePoint K) {x : Fin e → M.Carrier}
    (zero : ∀ j < e, moduleJet s x j = 0) : x = 0 :=
  (bijective_moduleJet s).1 (funext fun j => by simpa [moduleJet] using zero j j.2)

theorem dim_map_localParameter (s : OnePoint K) (A : M.Sub (Fin e)) :
    dim (A.map (mulLocalParameter s e)) = dim A := by
  have injective : A.infKer (mulLocalParameter s e) = ⊥ := by
    refine bot_unique fun x hx => Sub.mem_bot.2 (eq_zero_of_moduleJet_eq_zero s fun j _ => ?_)
    simp [← (moduleJet_mul_localParameter s x).2, (Sub.mem_infKer.1 hx).2, moduleJet]
  rw [← dim_map_add_dim_infKer (mulLocalParameter s e) A, injective, dim_bot, add_zero]

theorem infKer_jetRow_zero_eq_map_comap (s : OnePoint K) (S : M.Sub (Fin (e + 1))) :
    S.infKer (jetRow s _ 0) = (S.comap (mulLocalParameter s e)).map (mulLocalParameter s e) := by
  ext x
  rw [Sub.mem_infKer, Sub.mem_map]
  refine ⟨fun ⟨hx, zero⟩ => ?_, ?_⟩
  ·
    obtain ⟨y, jets⟩ := (bijective_moduleJet s).2 fun j : Fin e => moduleJet s x (j + 1)
    obtain rfl : (mulLocalParameter s e).onTuples y = x := by
      apply (bijective_moduleJet s).1
      simpa [funext_iff, Fin.forall_fin_succ, moduleJet_mul_localParameter] using!
        ⟨(congrFun zero ()).symm, congrFun jets⟩
    exact ⟨y, Sub.mem_comap.2 hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Sub.mem_comap.1 hy, funext fun _ => (moduleJet_mul_localParameter s y).1⟩

theorem dim_eq_dim_comap_add_dim_valuesAt (s : OnePoint K) (A : M.Sub (Fin (e + 1))) :
    dim A = dim (A.comap (mulLocalParameter s e)) + dim (A.valuesAt s) := by
  rw [← dim_map_add_dim_infKer (jetRow s _ 0) A, infKer_jetRow_zero_eq_map_comap, add_comm,
    dim_map_localParameter]

end Counts

theorem valuesAt_map_localParameter {s t : OnePoint K} (ne : t ≠ s) {e : ℕ} (A : M.Sub (Fin e)) :
    (A.map (mulLocalParameter s e)).valuesAt t = A.valuesAt t := by
  rw [Sub.valuesAt, Sub.map_map, jetRow_mul_mulMatrix_eq_sum (isHomogeneous_localParameter s),
    Finset.sum_range_one, Sub.map_smul_of_isUnit (by simpa)]

theorem valuesAt_map_substitutionMatrix (φ : RationalMap K) (s : OnePoint K) {m : ℕ}
    (A : M.Sub (Fin m)) :
    (A.map (φ.substitutionMatrix m)).valuesAt s = A.valuesAt (φ s) := by
  obtain ⟨c, hc, mul_eq⟩ := φ.jetRow_zero_mul_substitutionMatrix s m
  rw [Sub.valuesAt, Sub.map_map, mul_eq, Sub.map_smul_of_isUnit hc.isUnit]

theorem valuesAt_pow_one (S : M.Sub Unit) (s : OnePoint K) : (S.pow (Fin 1)).valuesAt s = S :=
  MetricLattice.eq_of_le_of_val_le ((Sub.map_pow_le ..).trans_eq S.pow_unit) <| by
    simpa [dim_of_isEmpty, dim_pow] using
      (dim_eq_dim_comap_add_dim_valuesAt s (S.pow (Fin 1))).le

def IsSaturatedAt (c : ∀ e, M.Sub (Fin e)) (s : OnePoint K) : Prop :=
  ∀ e, (c (e + 1)).comap (mulLocalParameter s e) = c e

variable {c c' : ∀ e, M.Sub (Fin e)}

namespace IsSaturatedAt

variable {s t : OnePoint K}

theorem iInf {I : Sort*} {c : I → ∀ e, M.Sub (Fin e)} (hc : ∀ v, IsSaturatedAt (c v) s) :
    IsSaturatedAt (fun e => ⨅ v, c v e) s := fun e =>
  (GaloisConnection.u_iInf fun _ _ => Sub.map_le_iff_le_comap).trans (iInf_congr (hc · e))

variable (hc : IsSaturatedAt c s)
include hc

theorem inf (hc' : IsSaturatedAt c' s) : IsSaturatedAt (c ⊓ c') s :=
  fun e => (Sub.comap_inf ..).trans (congrArg₂ (· ⊓ ·) (hc e) (hc' e))

theorem dim_valuesAt (e : ℕ) : dim ((c e).valuesAt s) = dim (c e) - dim (c (e - 1)) := by
  cases e with
  | zero => simp [Subsingleton.elim (c 0) ⊥, dim_bot]
  | succ e => simp [dim_eq_dim_comap_add_dim_valuesAt s (c _), hc e]

theorem exists_moduleJet_add_eq {e j : ℕ} {x} (hx : x ∈ c (e + j + 1))
    (vanish : ∀ i < j, moduleJet s x i = 0) :
    ∃ y ∈ c (e + 1), ∀ k, moduleJet s x (k + j) = moduleJet s y k := by
  induction j with
  | zero => exact ⟨x, hx, fun _ => rfl⟩
  | succ j ih =>
    have zero : x ∈ (c _).infKer (jetRow s _ 0) :=
      Sub.mem_infKer.2 ⟨hx, funext fun _ => vanish 0 j.succ_pos⟩
    rw [infKer_jetRow_zero_eq_map_comap, hc] at zero
    obtain ⟨y, hy, rfl⟩ := Sub.mem_map.1 zero
    simp only [Nat.forall_lt_succ_left, ← add_assoc, moduleJet_mul_localParameter s y] at vanish ⊢
    exact ih hy vanish.2

theorem monotone_valuesAt (ne : t ≠ s) : Monotone fun e => (c e).valuesAt t :=
  monotone_nat_of_le_succ fun e => (valuesAt_map_localParameter ne _).ge.trans
    (valuesAt_mono (Sub.map_le_iff_le_comap.2 (hc e).ge) t)

end IsSaturatedAt

end ParabolicBundle
