module

public import SelbergOrthogonality.Artin.LocalData

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Selberg.Artin

theorem ψ_cube {a : O} (h : ¬ lam ∣ a) : ψ a ^ 3 = 1 := by
  rw [ψ, ite_eq_right h, ← AddChar.map_nsmul_eq_pow]
  have : (3 : ℕ) • (-T a) = 0 := by
    rw [nsmul_eq_mul]
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
    rw [h3, zero_mul]
  rw [this, AddChar.map_zero_eq_one]

theorem not_lam_dvd_piOf {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) : ¬ lam ∣ piOf p := by
  rw [lam_dvd_iff_three_dvd_nf, nf_piOf hp h1]
  intro h
  have : (3 : ℕ) ∣ p := by exact_mod_cast h
  omega

def artinZ (p : ℕ) : List ℂ :=
  if p % 3 = 1 then (if ψ (piOf p) = 1 then z11 else zww) else if p % 3 = 2 then zpm else []

theorem psum_nil (k : ℕ) : psum [] k = 0 := by simp [psum]

theorem psum_pair (a b : ℂ) (k : ℕ) : (({a, b} : Multiset ℂ).map fun x => x ^ k).sum = a ^ k + b ^ k := by
  simp

theorem artin_psum {p : ℕ} (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    psum (artinZ p) k = ((artinSatake p).map fun b => b ^ k).sum := by
  unfold artinZ artinSatake
  split_ifs with h1 hψ h2
  · rw [psum_pair, hψ, map_one, one_pow, psum_z11 hk1 hk3]; norm_num
  · have hl := not_lam_dvd_piOf hp h1
    set a := ψ (piOf p)
    have h3 : a ^ 3 = 1 := ψ_cube hl
    have hn : ‖a‖ = 1 := norm_ψ_of_not_dvd hl
    have hc : conj a = a ^ 2 := by
      have hinv : conj a = a⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
      rw [hinv]
      have ha0 : a ≠ 0 := by intro h0; rw [h0] at h3; norm_num at h3
      field_simp
      linear_combination -h3
    have hs : 1 + a + a ^ 2 = 0 := by
      have : (a - 1) * (1 + a + a ^ 2) = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hψ)
    rw [psum_pair, hc]
    interval_cases k
    · rw [psum_zww_one]; linear_combination -hs
    · rw [psum_zww_two]; linear_combination -hs - a * h3
    · rw [psum_zww_three]; linear_combination -(a ^ 3 + 2) * h3
  · rw [psum_pair]
    interval_cases k
    · rw [psum_zpm_one]; norm_num
    · rw [psum_zpm_two]; norm_num
    · rw [psum_zpm_three]; norm_num
  · rw [psum_nil]; simp

def artinTypes (d : ℕ) (hd : 11 ≤ d) : Types d where
  Zs := [z11, zww, zpm, []]
  Zf := artinZ
  B := artinSatake
  mem p := by
    unfold artinZ
    split_ifs <;> simp
  norm_lt Z hZ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl
    · exact z11_norm
    · exact zww_norm
    · exact zpm_norm
    · simp
  len Z hZ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> simp [z11, zww, zpm, pr] <;> omega
  conj_perm Z hZ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl
    · exact z11_conj
    · exact zww_conj
    · exact zpm_conj
    · simp
  B_card p := by
    unfold artinSatake
    split_ifs <;> simp
  B_norm p b hb := by
    unfold artinSatake at hb
    split_ifs at hb
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact norm_ψ_le _
      · rw [Complex.norm_conj]; exact norm_ψ_le _
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp
    · simp at hb
  B_conj p := by
    unfold artinSatake
    split_ifs
    · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Complex.conj_conj]
      exact Multiset.cons_swap _ _ _
    · simp
    · simp
  psum_eq p hp k hk1 hk3 := artin_psum hp hk1 hk3

def rhTypes (d : ℕ) (hd : 5 ≤ d) : Types d where
  Zs := [[]]
  Zf _ := []
  B _ := 0
  mem _ := by simp
  norm_lt Z hZ := by simp at hZ; subst hZ; simp
  len Z hZ := by simp at hZ; subst hZ; simp; omega
  conj_perm Z hZ := by simp at hZ; subst hZ; simp
  B_card _ := by simp
  B_norm _ b hb := by simp at hb
  B_conj _ := by simp
  psum_eq _ _ k _ _ := by simp [psum]

end Selberg.Artin
