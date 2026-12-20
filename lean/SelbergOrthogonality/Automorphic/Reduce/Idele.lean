module

public import SelbergOrthogonality.Automorphic.Reduce.Local

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Set WithZero
open scoped RestrictedProduct Topology

namespace Selberg.Automorphic.Reduce

open Selberg

theorem valuation_int_le_of_dvd (v : Place) {r b : ℤ} (h : r ∣ b) :
    v.valuation ℚ (b : ℚ) ≤ v.valuation ℚ (r : ℚ) := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, Valuation.map_mul]
  have hk : v.valuation ℚ (k : ℚ) ≤ 1 := by
    simpa using v.valuation_le_one (K := ℚ) k
  calc v.valuation ℚ (r : ℚ) * v.valuation ℚ (k : ℚ) ≤ v.valuation ℚ (r : ℚ) * 1 := by gcongr
    _ = _ := mul_one _

theorem valuation_int_le_one (v : Place) (b : ℤ) : v.valuation ℚ (b : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) b

theorem valuation_gcd (v : Place) (b c : ℤ) :
    v.valuation ℚ ((Int.gcd b c : ℤ) : ℚ) = max (v.valuation ℚ (b : ℚ)) (v.valuation ℚ (c : ℚ)) := by
  refine le_antisymm ?_ (max_le (valuation_int_le_of_dvd v (Int.gcd_dvd_left b c))
    (valuation_int_le_of_dvd v (Int.gcd_dvd_right b c)))
  rw [Int.gcd_eq_gcd_ab b c]
  push_cast
  refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
  · rw [Valuation.map_mul]
    calc v.valuation ℚ (b : ℚ) * v.valuation ℚ ((b.gcdA c : ℤ) : ℚ)
        ≤ v.valuation ℚ (b : ℚ) * 1 := by gcongr; exact valuation_int_le_one v _
      _ = _ := mul_one _
  · rw [Valuation.map_mul]
    calc v.valuation ℚ (c : ℚ) * v.valuation ℚ ((b.gcdB c : ℤ) : ℚ)
        ≤ v.valuation ℚ (c : ℚ) * 1 := by gcongr; exact valuation_int_le_one v _
      _ = _ := mul_one _

theorem exists_rat_mul_intUnit {d : FiniteAdeles} (hd : IsUnit d) :
    ∃ q : ℚ, q ≠ 0 ∧ ∃ u : FiniteAdeles, (∀ v : Place, Valued.v (u v) = 1) ∧
      d = algebraMap ℚ FiniteAdeles q * u := by
  set d' : FiniteAdeles := ↑(hd.unit⁻¹)
  have hdd' : d * d' = 1 := hd.mul_val_inv
  obtain ⟨D, hD, hDK⟩ := exists_natCast_mul_mem_of_isCompact (K := {d, d'})
    (Set.toFinite _).isCompact (isOpen_intAdeles.mem_nhds (zero_mem intAdeles))
  set a : FiniteAdeles := (D : FiniteAdeles) * d
  set a' : FiniteAdeles := (D : FiniteAdeles) * d'
  have ha : a ∈ intAdeles := hDK d (by simp)
  have ha' : a' ∈ intAdeles := hDK d' (by simp)
  have hDD : D * D ≠ 0 := Nat.mul_ne_zero hD hD
  obtain ⟨b, hb⟩ := exists_int_valued_sub_le (D * D) hDD ha
  set r : ℕ := Int.gcd b ((D * D : ℕ) : ℤ)
  have hr0 : r ≠ 0 := by
    simp only [r, ne_eq, Int.gcd_eq_zero_iff, not_and]
    intro _; exact_mod_cast hDD
  have hval : ∀ v : Place, Valued.v (a v) = v.valuation ℚ (r : ℚ) := by
    intro v
    have hr : v.valuation ℚ (r : ℚ) =
        max (v.valuation ℚ (b : ℚ)) (v.valuation ℚ (((D * D : ℕ) : ℤ) : ℚ)) := by
      rw [← valuation_gcd]; simp [r]
    have hDDv : v.valuation ℚ (((D * D : ℕ) : ℤ) : ℚ) = v.valuation ℚ ((D * D : ℕ) : ℚ) := by
      simp
    rw [hr, hDDv]
    have hlow : v.valuation ℚ ((D * D : ℕ) : ℚ) ≤ Valued.v (a v) := by
      have hprod : a v * a' v = algebraMap ℚ (v.adicCompletion ℚ) ((D * D : ℕ) : ℚ) := by
        have : a * a' = algebraMap ℚ FiniteAdeles ((D * D : ℕ) : ℚ) := by
          rw [map_natCast]
          simp only [a, a', Nat.cast_mul]
          calc (D : FiniteAdeles) * d * ((D : FiniteAdeles) * d')
              = (D : FiniteAdeles) * D * (d * d') := by ring
            _ = _ := by rw [hdd', mul_one]
        exact congrArg (fun x : FiniteAdeles => x v) this
      have h1 := congrArg Valued.v hprod
      rw [Valuation.map_mul, valued_algebraMap] at h1
      rw [← h1]
      calc Valued.v (a v) * Valued.v (a' v) ≤ Valued.v (a v) * 1 := by gcongr; exact ha' v
        _ = _ := mul_one _
    have hbv := hb v
    rcases le_or_gt (v.valuation ℚ (b : ℚ)) (v.valuation ℚ ((D * D : ℕ) : ℚ)) with hle | hlt
    · rw [max_eq_right hle]
      refine le_antisymm ?_ hlow
      have hsplit : a v = (a v - algebraMap ℚ (v.adicCompletion ℚ) b) +
          algebraMap ℚ (v.adicCompletion ℚ) b := by ring
      rw [hsplit]
      refine (Valuation.map_add _ _ _).trans (max_le hbv ?_)
      rw [valued_algebraMap]; exact hle
    · rw [max_eq_left hlt.le]
      have hsplit : a v = (a v - algebraMap ℚ (v.adicCompletion ℚ) b) +
          algebraMap ℚ (v.adicCompletion ℚ) b := by ring
      rw [hsplit, Valuation.map_add_eq_of_lt_right, valued_algebraMap]
      rw [valued_algebraMap]
      exact hbv.trans_lt hlt
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr0
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  refine ⟨(r : ℚ) / D, div_ne_zero hrq hDq, algebraMap ℚ FiniteAdeles (r : ℚ)⁻¹ * a, ?_, ?_⟩
  · intro v
    have : (algebraMap ℚ FiniteAdeles (r : ℚ)⁻¹ * a) v =
        algebraMap ℚ (v.adicCompletion ℚ) (r : ℚ)⁻¹ * a v := rfl
    rw [this, Valuation.map_mul, valued_algebraMap, hval v, map_inv₀]
    refine inv_mul_cancel₀ ?_
    simp [hr0]
  · simp only [a]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_natCast (algebraMap ℚ FiniteAdeles),
      ← map_mul]
    rw [show (r : ℚ) / D * (r : ℚ)⁻¹ * D = 1 by field_simp, map_one, one_mul]

end Selberg.Automorphic.Reduce
