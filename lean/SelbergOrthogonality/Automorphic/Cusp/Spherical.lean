module

public import SelbergOrthogonality.Automorphic.Cusp.Cartan

@[expose] public section

noncomputable section

open Matrix Finset Selberg.Automorphic.Local Selberg.Automorphic.RS

namespace Selberg.Automorphic.Cusp

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def toZp (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, (PadicInt.mem_subring_iff _).mpr h⟩

def redEntry (k : ℕ) (x : ℚ_[p]) : ZMod (p ^ k) :=
  if h : ‖x‖ ≤ 1 then PadicInt.toZModPow k (toZp x h) else 0

theorem redEntry_eq {k : ℕ} {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : redEntry k x = redEntry k y) : ‖y - x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  simp only [redEntry, hx, hy, dite_true] at h
  have hm : toZp y hy - toZp x hx ∈
      RingHom.ker (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hm
  exact hm

theorem norm_mul_apply_le {A D : Matrix (Fin m) (Fin m) ℚ_[p]} {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hD : ∀ i j, ‖D i j‖ ≤ d) (i j : Fin m) :
    ‖(A * D) i j‖ ≤ a * d := by
  rw [mul_apply]
  refine norm_sum_le' _ _ (mul_nonneg ha hd) fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i l) (hD l j) (norm_nonneg _) ha

theorem near_of_sub {k : ℕ} {κ κ' : GL (Fin m) ℚ_[p]}
    (hi : Integral ((κ⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]))
    (hd : ∀ i j, ‖(κ' : Matrix (Fin m) (Fin m) ℚ_[p]) i j - (κ : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ ≤
      (p : ℝ) ^ (-(k : ℤ))) :
    Near k ((κ⁻¹ * κ' : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) := by
  intro i j
  have e : ((κ⁻¹ * κ' : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) - 1 =
      ((κ⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) *
        ((κ' : Matrix (Fin m) (Fin m) ℚ_[p]) - κ) := by
    rw [Matrix.mul_sub, Units.val_mul, Units.inv_mul]
  have := norm_mul_apply_le (D := (κ' : Matrix (Fin m) (Fin m) ℚ_[p]) -
    (κ : Matrix (Fin m) (Fin m) ℚ_[p])) zero_le_one
    (bnd_pos _).le hi (fun a b => by rw [Matrix.sub_apply]; exact hd a b) i j
  rw [one_mul, ← e] at this
  simpa using this

def red (k : ℕ) (M : Matrix (Fin m) (Fin m) ℚ_[p]) : Fin m → Fin m → ZMod (p ^ k) :=
  fun i j => redEntry k (M i j)

theorem mem_congr_of_red {k : ℕ} {κ κ' : GL (Fin m) ℚ_[p]} (hκ : κ ∈ congr (p := p) m 0)
    (hκ' : κ' ∈ congr (p := p) m 0)
    (h : red k (κ : Matrix (Fin m) (Fin m) ℚ_[p]) = red k (κ' : Matrix (Fin m) (Fin m) ℚ_[p])) :
    κ⁻¹ * κ' ∈ congr (p := p) m k := by
  obtain ⟨i1, i2⟩ := mem_K_iff.mp hκ
  obtain ⟨j1, j2⟩ := mem_K_iff.mp hκ'
  have hd : ∀ i j, ‖(κ' : Matrix (Fin m) (Fin m) ℚ_[p]) i j - (κ : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ ≤
      (p : ℝ) ^ (-(k : ℤ)) := fun i j =>
    redEntry_eq (i1 i j) (j1 i j) (congrFun (congrFun h i) j)
  refine ⟨near_of_sub i2 hd, ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]
  exact near_of_sub j2 fun i j => by rw [norm_sub_rev]; exact hd i j

theorem exists_reps_congr (k : ℕ) :
    ∃ Q : Finset (GL (Fin m) ℚ_[p]), IsReps (congr m k) (congr (p := p) m 0 : Set _) Q := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let P : (Fin m → Fin m → ZMod (p ^ k)) → Prop := fun c =>
    ∃ κ ∈ congr (p := p) m 0, red k (κ : Matrix (Fin m) (Fin m) ℚ_[p]) = c
  let ch : (Fin m → Fin m → ZMod (p ^ k)) → GL (Fin m) ℚ_[p] := fun c =>
    if h : P c then h.choose else 1
  have hch : ∀ c, P c → ch c ∈ congr (p := p) m 0 ∧
      red k ((ch c : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) = c := fun c h => by
    simp only [ch, h, dite_true]
    exact h.choose_spec
  refine exists_reps_of_cover ((univ.filter P).image ch) (fun t ht => ?_) (fun a ha => ?_)
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    exact (hch c (Finset.mem_filter.mp hc).2).1
  · have hP : P (red k (a : Matrix (Fin m) (Fin m) ℚ_[p])) := ⟨a, ha, rfl⟩
    refine ⟨ch _, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_univ _, hP⟩, rfl⟩, ?_⟩
    exact mem_congr_of_red (hch _ hP).1 ha (hch _ hP).2

theorem exists_entry_bound (g : GL (Fin m) ℚ_[p]) : ∃ C : ℕ,
    (∀ i j, ‖(g : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (C : ℤ)) ∧
      ∀ i j, ‖((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (C : ℤ) := by
  set B : ℝ := ∑ i, ∑ j, (‖(g : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ +
    ‖((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖)
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt B (one_lt_p (p := p))
  have hle : ∀ i j, ‖(g : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ +
      ‖((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ ≤ B := fun i j => by
    refine (Finset.single_le_sum (f := fun j => ‖(g : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ +
      ‖((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖)
      (fun _ _ => by positivity) (mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, (‖(g : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ +
      ‖((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖))
      (fun _ _ => by positivity) (mem_univ i)
  refine ⟨C, fun i j => ?_, fun i j => ?_⟩
  · rw [zpow_natCast]
    linarith [hle i j, norm_nonneg (((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) i j)]
  · rw [zpow_natCast]
    linarith [hle i j, norm_nonneg ((g : Matrix (Fin m) (Fin m) ℚ_[p]) i j)]

theorem integral_conjGL {g : GL (Fin m) ℚ_[p]} {C : ℕ}
    (hg : ∀ i j, ‖(g : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (C : ℤ))
    (hg' : ∀ i j, ‖((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (C : ℤ))
    {k : ℕ} (hk : 2 * C ≤ k) {u : Matrix (Fin m) (Fin m) ℚ_[p]} (hu : Near k u) :
    Integral (((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) * u *
      (g : Matrix (Fin m) (Fin m) ℚ_[p])) := by
  intro i j
  have e : ((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) * u *
      (g : Matrix (Fin m) (Fin m) ℚ_[p]) = 1 + ((g⁻¹ : GL (Fin m) ℚ_[p]) :
        Matrix (Fin m) (Fin m) ℚ_[p]) * (u - 1) * (g : Matrix (Fin m) (Fin m) ℚ_[p]) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul, add_sub_cancel]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (C : ℤ) := (bnd_pos _).le
  have h1 := norm_mul_apply_le hp0 (bnd_pos _).le hg' hu
  have h2 := norm_mul_apply_le (mul_nonneg hp0 (bnd_pos _).le) hp0 h1 hg i j
  have hb : (p : ℝ) ^ (C : ℤ) * (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ (C : ℤ) ≤ 1 := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [← zpow_add₀ hp, ← zpow_add₀ hp]
    exact zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega)
  rw [e, Matrix.add_apply]
  calc _ ≤ max ‖(1 : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖
        ‖(((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) * (u - 1) *
          (g : Matrix (Fin m) (Fin m) ℚ_[p])) i j‖ :=
        Padic.nonarchimedean _ _
    _ ≤ 1 := max_le (norm_one_apply_le i j) (h2.trans hb)

theorem exists_conj_congr (g : GL (Fin m) ℚ_[p]) :
    ∃ m₀ : ℕ, ∀ k, m₀ ≤ k → ∀ u ∈ congr (p := p) m k, g⁻¹ * u * g ∈ congr (p := p) m 0 := by
  obtain ⟨C, hg, hg'⟩ := exists_entry_bound g
  refine ⟨2 * C, fun k hk u hu => mem_K_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Units.val_mul, Units.val_mul]
    exact integral_conjGL hg hg' hk hu.1
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc, Units.val_mul, Units.val_mul]
    exact integral_conjGL hg hg' hk hu.2

theorem exists_reps_dcoset (g : GL (Fin m) ℚ_[p]) :
    ∃ S, IsReps (congr (p := p) m 0) (dcoset (congr m 0) g) S := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_conj_congr (p := p) g
  obtain ⟨Q, hQ⟩ := exists_reps_congr (p := p) (m := m) m₀
  refine exists_reps_of_cover (Q.image (· * g)) (fun t ht => ?_) (fun a ha => ?_)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨q, hQ.1 q hq, 1, one_mem _, by rw [mul_one]⟩
  · obtain ⟨κ, hκ, κ', hκ', rfl⟩ := ha
    obtain ⟨q, ⟨hq, hqκ⟩, -⟩ := hQ.2 κ hκ
    refine ⟨q * g, Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
    have e : (q * g)⁻¹ * (κ * g * κ') = (g⁻¹ * (q⁻¹ * κ) * g) * κ' := by group
    rw [e]
    exact mul_mem (hm₀ m₀ le_rfl _ hqκ) hκ'

end Selberg.Automorphic.Cusp
