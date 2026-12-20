module

public import SelbergOrthogonality.Radial.Bounds

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial
open Selberg.Interpolation

variable {D : Levels} {Ps d Q : ℝ}

def Nf (D : Levels) (Ps d Q ξ K Co Ci : ℝ) (o : Option (ℕ × ℕ × ℕ)) (s : ℝ) : ℝ :=
  match o with
  | none => Ci * (1 + K) * s ^ (-ξ)
  | some _ => (1 + K) * Co * (2 ^ ξ * (rad d Q (gcell D Ps o).b - rad d Q (gcell D Ps o).a) ^ (-ξ) *
      ((rad d Q (gcell D Ps o).b - rad d Q (gcell D Ps o).a) / rad d Q (gcell D Ps o).a) ^ ((d-1)/2))

theorem rad_zero {d Q : ℝ} (hd : 0 < d) : rad d Q 0 = 0 := by
  unfold rad; rw [zero_div, zero_rpow (by positivity)]

theorem ord_facts {Ps : ℝ} (hPs : 1 ≤ Ps) {m i j : ℕ} (ho : D.Retained (Ps * 2 ^ m) i j) :
    1 ≤ Ps * 2 ^ m ∧ Ps * 2 ^ m ≤ D.left (Ps * 2 ^ m) i j ∧
      (Ps * 2 ^ m) ^ (1 - D.u i) ≤ D.len (Ps * 2 ^ m) i ∧
      D.len (Ps * 2 ^ m) i ≤ 2 * (Ps * 2 ^ m) ^ (1 - D.u i) ∧
      D.left (Ps * 2 ^ m) i j + D.len (Ps * 2 ^ m) i ≤ 2 * (Ps * 2 ^ m) ∧
      D.u 0 ≤ D.u i ∧ D.u i ≤ 1 ∧ i ≤ D.M := by
  have hP := scale_pos hPs m
  have hP0 : 0 < Ps * 2 ^ m := by linarith
  exact ⟨hP, D.left_ge hP0 i j, len_ge hP i, len_le hP i, D.right_le hP0 (retained_lt ho),
    D.mono.monotone (Nat.zero_le i), (u_le_last D ho.1).trans D.last.le, ho.1⟩

theorem init_rad {d Q Ps : ℝ} (hd1 : 1 ≤ d) (hQ : 0 < Q) (hPs : 2 ≤ Ps) (hPQ : Ps ≤ Q) {p : ℕ}
    (hp1 : Ps / 2 < p) (hp2 : (p:ℝ) < Ps) {s : ℝ} (hs : s ≤ rad d Q Ps) :
    s / 2 ≤ rad d Q p ∧ rad d Q p ≤ 1 := by
  have hd : 0 < d := by linarith
  have hPs0 : 0 < Ps := by linarith
  have h1 : rad d Q (Ps / 2) ≤ rad d Q p := Cell.rad_mono hd hQ (by linarith) hp1.le
  have h2 : rad d Q p ≤ rad d Q Ps := Cell.rad_mono hd hQ (by linarith) hp2.le
  have h3 : rad d Q Ps ≤ 1 := by
    unfold rad
    exact rpow_le_one (div_nonneg hPs0.le hQ.le) ((div_le_one hQ).mpr hPQ) (by positivity)
  have h4 : rad d Q Ps / 2 ≤ rad d Q (Ps / 2) := by
    unfold rad
    rw [show Ps / 2 / Q = (Ps / Q) * (1 / 2) by ring, mul_rpow (by positivity) (by norm_num)]
    have : (1 / 2 : ℝ) ≤ (1 / 2) ^ (1 / d) := by
      have h : 1 / d ≤ 1 := by rw [div_le_one hd]; exact hd1
      calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (1 / 2) ^ (1 / d) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h
    have hr : 0 ≤ (Ps / Q) ^ (1 / d) := by positivity
    nlinarith
  exact ⟨by linarith, h2.trans h3⟩

theorem gker {d ξ K Co Ci Q Ps : ℝ} (hd : 3 ≤ d) (_hξ : 0 ≤ ξ) (_hξα : ξ ≤ (d-1)/2)
    (_hαk : (d-1)/2 ≤ D.k) (hu0 : 1 / d ≤ D.u 0) (hQ : 1 ≤ Q) (hPs : 4 ≤ Ps) (hPQ : Ps ≤ Q)
    (hK0 : 0 ≤ K)
    (hCo : ∀ {Q : ℝ}, 0 < Q → ∀ {c : Cell} {lam K : ℝ}, c.Good d Q D.k lam →
      0 < rad d Q c.a → rad d Q c.b - rad d Q c.a ≤ 1 →
      (∀ s ∈ Icc (rad d Q c.a) (rad d Q c.b), ∑ p ∈ c.S, |c.wt d Q D.k p s| ≤ K) →
      ∀ s ∈ Icc (rad d Q c.a) (rad d Q c.b), ∀ t : ℝ,
        (1 + |t|) ^ ξ * |c.ker d Q D.k s t| ≤ (1 + K) * Co * (2 ^ ξ *
          (rad d Q c.b - rad d Q c.a) ^ (-ξ) *
          ((rad d Q c.b - rad d Q c.a) / rad d Q c.a) ^ ((d-1)/2)))
    (hCi : ∀ {Q : ℝ} {c : Cell} {K : ℝ}, 0 ≤ K →
      ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ p ∈ c.S, s / 2 ≤ rad d Q p ∧ rad d Q p ≤ 1) →
        ∑ p ∈ c.S, |c.wt d Q D.k p s| ≤ K → ∀ t : ℝ,
          (1 + |t|) ^ ξ * |c.ker d Q D.k s t| ≤ Ci * (1 + K) * s ^ (-ξ))
    (hinit : InitAdm D Ps) (hlev : LevelAdm D Ps)
    (hW : ∀ o : Idx D Ps, ∀ s ∈ Icc (rad d Q (gcell D Ps o.1).a) (rad d Q (gcell D Ps o.1).b),
        ∑ p ∈ (gcell D Ps o.1).S, |(gcell D Ps o.1).wt d Q D.k p s| ≤ K)
    (o : Idx D Ps) (s : ℝ) (hs : s ∈ rI d Q (gcell D Ps o.1)) (t : ℝ) :
    (1 + |t|) ^ ξ * |(gcell D Ps o.1).ker d Q D.k s t| ≤ Nf D Ps d Q ξ K Co Ci o.1 s := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hk : 0 < D.k := by have := D.two_le; omega
  have hgood := gcell_good (d := d) (by linarith) hQ0 hk (by linarith) hinit hlev o
  have hsI : s ∈ Icc (rad d Q (gcell D Ps o.1).a) (rad d Q (gcell D Ps o.1).b) := ⟨hs.1.le, hs.2⟩
  obtain ⟨o, ho⟩ := o
  match o, ho, hgood, hsI, hs with
  | none, _, _, hsI, hs =>
    have hs0 : 0 < s := by
      have := hs.1; simp only [gcell, pcell, rad_zero hd0] at this; exact this
    have hsR : s ≤ rad d Q Ps := by have := hs.2; simpa [gcell, pcell] using this
    have hR1 : rad d Q Ps ≤ 1 := by
      unfold rad
      exact rpow_le_one (div_nonneg (by linarith) hQ0.le) ((div_le_one hQ0).mpr hPQ) (by positivity)
    exact hCi hK0 s hs0 (hsR.trans hR1) (fun p hp => by
      obtain ⟨-, -, -, -, h1, h2⟩ := mem_pcell hk (show 0 < Ps / 2 by linarith) hp
      exact init_rad (by linarith) hQ0 (by linarith) hPQ (by linarith) (by linarith) hsR)
      (hW ⟨none, trivial⟩ s hsI) t
  | some (m, i, j), ho, hg, hsI, _ =>
    obtain ⟨hP, ha, hY1, hY2, hb, hu, hu1, -⟩ := ord_facts (D := D) (by linarith) ho
    obtain ⟨h1, -, h3, -, -⟩ := geom_ord (by linarith) hQ hP ha hY1 hY2 hb (hu0.trans hu) hu1
    exact hCo hQ0 hg h1 h3 (hW ⟨some (m, i, j), ho⟩) s hsI t

theorem atoms_card_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  rw [Nat.card_Ioc]
  have h1 := Nat.floor_le (ha.trans hab)
  have h2 := Nat.lt_floor_add_one a
  have h3 : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  rw [Nat.cast_sub h3]
  linarith

theorem atoms_sum_le {a b E η c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (hc : 0 ≤ c) {e : ℕ → ℝ} (he : ∀ n : ℕ, |e n| ≤ E * (n:ℝ) ^ η) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, |e n| * c ≤ c * (E * b ^ η * (b - a + 1)) := by
  have hb : 0 ≤ b := ha.trans hab
  calc ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, |e n| * c ≤ ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, E * b ^ η * c := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' : (n:ℝ) ≤ b := (Nat.le_floor_iff hb).mp (Finset.mem_Ioc.mp hn).2
        have : (n:ℝ) ^ η ≤ b ^ η := rpow_le_rpow (Nat.cast_nonneg _) hn' hη
        have := he n
        gcongr
        linarith [mul_le_mul_of_nonneg_left ‹(n:ℝ) ^ η ≤ b ^ η› hE]
    _ = E * b ^ η * c * (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ E * b ^ η * c * (b - a + 1) := by gcongr; exact atoms_card_le ha hab
    _ = c * (E * b ^ η * (b - a + 1)) := by ring

def Ucell (d Q : ℝ) (c : Cell) (N γ : ℝ → ℝ) (e : ℕ → ℝ) : ℝ :=
  (∫ s in rI d Q c, N s * γ s * (Ωc d * s ^ (d-1))) + ∑ n ∈ atoms c, |e n| * N (rad d Q n)

theorem Nf_some_nonneg {d Q ξ K Co Ci : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (hPs : 1 ≤ Ps)
    (hK : 0 ≤ K) (hCo : 0 ≤ Co) {m i j : ℕ} (ho : D.Retained (Ps * 2 ^ m) i j) (s : ℝ) :
    0 ≤ Nf D Ps d Q ξ K Co Ci (some (m, i, j)) s := by
  obtain ⟨hP, ha, -, -, hb, -, -, -⟩ := ord_facts (D := D) hPs ho
  have hd0 : 0 < d := by linarith
  have hlen := D.len_pos (by linarith : 0 < Ps * 2 ^ m) i
  have h1 := Cell.rad_strict hd0 hQ (by linarith) (show D.left (Ps * 2 ^ m) i j <
    D.left (Ps * 2 ^ m) i j + D.len (Ps * 2 ^ m) i by linarith)
  have h2 := rad_pos d hQ (show 0 < D.left (Ps * 2 ^ m) i j by linarith)
  unfold Nf
  simp only [gcell, pcell]
  have : 0 ≤ (rad d Q (D.left (Ps * 2 ^ m) i j + D.len (Ps * 2 ^ m) i) -
      rad d Q (D.left (Ps * 2 ^ m) i j)) := by linarith
  positivity

theorem gcell_U {d Q ξ η K Co Ci G E : ℝ} (hd : 3 ≤ d) (hQ : 1 ≤ Q) (hPs : 4 ≤ Ps)
    (hξ : 0 ≤ ξ) (hξd : ξ < d) (hη : 0 ≤ η) (hK : 0 ≤ K) (hCo : 0 ≤ Co) (hCi : 0 ≤ Ci)
    (hG : 0 ≤ G) (hE : 0 ≤ E) {g : ℝ → ℝ} {e : ℕ → ℝ} (hgm : Measurable g)
    (hg : ∀ s, 0 < s → |g s| ≤ gam d Q G η s) (he : ∀ n : ℕ, |e n| ≤ E * (n:ℝ) ^ η)
    (he0 : ∀ n : ℕ, (n:ℝ) ≤ Ps → e n = 0) (o : Option (ℕ × ℕ × ℕ)) (ho : valid D Ps o) :
    IntegrableOn (fun s => Nf D Ps d Q ξ K Co Ci o s * gam d Q G η s * (Ωc d * s ^ (d-1)))
        (rI d Q (gcell D Ps o)) ∧
      IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q (gcell D Ps o)) ∧
      Ucell d Q (gcell D Ps o) (Nf D Ps d Q ξ K Co Ci o) (gam d Q G η) e ≤
        match o with
        | none => Ci * (1 + K) * G * (1 + Ps) ^ η * Ωc d * (Ps / Q) ^ ((d - ξ) / d) / (d - ξ)
        | some _ => Nf D Ps d Q ξ K Co Ci o 0 *
            (G * (1 + (gcell D Ps o).b) ^ η * Ωc d * ((gcell D Ps o).b - (gcell D Ps o).a) /
              (d * Q) + E * (gcell D Ps o).b ^ η *
              ((gcell D Ps o).b - (gcell D Ps o).a + 1)) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 2 ≤ d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hΩ : 0 ≤ Ωc d := by
    unfold Ωc; have := Real.Gamma_pos_of_pos (show 0 < d / 2 by linarith); positivity
  have hgint : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (Ioc (rad d Q a) (rad d Q b)) := by
    intro a b ha hab
    obtain ⟨hi, -⟩ := int_ord hd2 hQ0 ha hab hG hη
    exact (intOn_of_le (f := fun s => g s * (Ωc d * s ^ (d-1))) measurableSet_Ioc hi (hgm.mul (measurable_const.mul
      (measurable_id.pow_const _))) (fun s hs => by
        have hs0 : 0 < s := lt_of_le_of_lt (rad_nonneg d hQ0 ha) hs.1
        rw [abs_mul, abs_of_nonneg (mul_nonneg hΩ (rpow_nonneg hs0.le _))]
        exact mul_le_mul_of_nonneg_right (hg s hs0) (mul_nonneg hΩ (rpow_nonneg hs0.le _)))).1
  match o, ho with
  | none, _ =>
    have hR : rI d Q (gcell D Ps none) = Ioc 0 (rad d Q Ps) := by
      simp only [rI, gcell, pcell, rad_zero hd0]
    have hRd : Q * rad d Q Ps ^ d = Ps := by rw [rad_pow hd0 hQ0 (by linarith)]; field_simp
    have hRx : rad d Q Ps ^ (d - ξ) = (Ps / Q) ^ ((d - ξ) / d) := by
      unfold rad; rw [← rpow_mul (div_nonneg (by linarith) hQ0.le)]; ring_nf
    obtain ⟨hi, hI⟩ := int_init (C := Ci * (1 + K)) hd2 hQ0 (rad_nonneg d hQ0 (by linarith : (0:ℝ) ≤ Ps))
      hG hη hξ hξd (by positivity)
    refine ⟨by rw [hR]; exact hi, by
      have := hgint 0 Ps le_rfl (by linarith)
      simpa [rI, gcell, pcell] using this, ?_⟩
    have hat : ∑ n ∈ atoms (gcell D Ps none), |e n| * Nf D Ps d Q ξ K Co Ci none (rad d Q n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn' := (mem_atoms (c := gcell D Ps none) le_rfl (by simp only [gcell, pcell]; linarith)).mp hn
      rw [he0 n (by simpa [gcell, pcell] using hn'.2), abs_zero, zero_mul]
    unfold Ucell
    rw [hat, add_zero, hR]
    refine hI.trans (le_of_eq ?_)
    rw [hRd, hRx]
  | some (m, i, j), ho =>
    obtain ⟨hP, ha, -, -, hb, -, -, -⟩ := ord_facts (D := D) (by linarith) ho
    have hlen := D.len_pos (by linarith : 0 < Ps * 2 ^ m) i
    set c := Nf D Ps d Q ξ K Co Ci (some (m, i, j)) 0
    have hc0 : 0 ≤ c := Nf_some_nonneg hd2 hQ0 (by linarith) hK hCo ho 0
    have hNc : ∀ s, Nf D Ps d Q ξ K Co Ci (some (m, i, j)) s = c := fun s => rfl
    have ha0 : 0 ≤ D.left (Ps * 2 ^ m) i j := by linarith
    obtain ⟨hi, hI⟩ := int_ord hd2 hQ0 ha0
      (show D.left (Ps * 2 ^ m) i j ≤ D.left (Ps * 2 ^ m) i j + D.len (Ps * 2 ^ m) i by linarith)
      hG hη
    refine ⟨?_, hgint (D.left (Ps * 2 ^ m) i j) (D.left (Ps * 2 ^ m) i j + D.len (Ps * 2 ^ m) i)
      ha0 (by linarith), ?_⟩
    · simp only [hNc]
      exact IntegrableOn.congr_fun (hi.const_mul c) (fun s _ => by ring) measurableSet_Ioc
    · unfold Ucell
      simp only [hNc]
      have e1 : ∫ s in rI d Q (gcell D Ps (some (m, i, j))), c * gam d Q G η s * (Ωc d * s ^ (d-1)) =
          c * ∫ s in rI d Q (gcell D Ps (some (m, i, j))), gam d Q G η s * (Ωc d * s ^ (d-1)) := by
        rw [← integral_const_mul]; congr 1; ext s; ring
      rw [e1]
      have e2 := atoms_sum_le (a := (gcell D Ps (some (m, i, j))).a)
        (b := (gcell D Ps (some (m, i, j))).b) ha0 (by simp only [gcell, pcell]; linarith) hE hη hc0 he
      have e3 : c * ∫ s in rI d Q (gcell D Ps (some (m, i, j))), gam d Q G η s * (Ωc d * s ^ (d-1)) ≤
          c * (G * (1 + (gcell D Ps (some (m, i, j))).b) ^ η * Ωc d *
            ((gcell D Ps (some (m, i, j))).b - (gcell D Ps (some (m, i, j))).a) / (d * Q)) :=
        mul_le_mul_of_nonneg_left hI hc0
      simp only [atoms] at e2 ⊢
      simp only [mul_add]
      linarith

theorem box_exists (S : Finset (ℕ × ℕ × ℕ)) : ∃ a b c : ℕ,
    S ⊆ Finset.range a ×ˢ (Finset.range b ×ˢ Finset.range c) := by
  refine ⟨S.sup Prod.fst + 1, S.sup (fun x => x.2.1) + 1, S.sup (fun x => x.2.2) + 1,
    fun x hx => ?_⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hx),
    Nat.lt_succ_of_le (Finset.le_sup (f := fun x => x.2.1) hx),
    Nat.lt_succ_of_le (Finset.le_sup (f := fun x => x.2.2) hx)⟩

def inone (D : Levels) (Ps : ℝ) : Idx D Ps := ⟨none, trivial⟩

open Classical in
theorem sum_idx_le {f : Idx D Ps → ℝ} (hf : ∀ o, 0 ≤ f o) {Vn : ℝ} {W : ℕ → ℕ → ℝ}
    (hW : ∀ m i, 0 ≤ W m i) {Z : ℕ → ℝ}
    (hnone : f (inone D Ps) ≤ Vn)
    (hsome : ∀ m i j (h : D.Retained (Ps * 2 ^ m) i j), f ⟨some (m, i, j), h⟩ ≤ W m i)
    (hlev : ∀ m, ∑ i ∈ Finset.range (D.M + 1),
      (((Finset.range (D.count (Ps * 2 ^ m) i)).filter (D.Retained (Ps * 2 ^ m) i)).card : ℝ) *
        W m i ≤ Z m)
    (hZ : Summable Z) (hZ0 : ∀ m, 0 ≤ Z m) (F : Finset (Idx D Ps)) :
    ∑ o ∈ F, f o ≤ Vn + ∑' m, Z m := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun o => o.1 = none)]
  have h1 : ∑ o ∈ F.filter (fun o => o.1 = none), f o ≤ Vn := by
    have hsub : F.filter (fun o => o.1 = none) ⊆ {inone D Ps} := fun o ho =>
      Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_filter.mp ho).2)
    calc ∑ o ∈ F.filter (fun o => o.1 = none), f o ≤ ∑ o ∈ {inone D Ps}, f o :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun o _ _ => hf o)
      _ = f (inone D Ps) := Finset.sum_singleton _ _
      _ ≤ Vn := hnone
  let φ : Idx D Ps → ℕ × ℕ × ℕ := fun o => o.1.getD (0, 0, 0)
  let g : ℕ × ℕ × ℕ → ℝ := fun x =>
    if h : D.Retained (Ps * 2 ^ x.1) x.2.1 x.2.2 then f ⟨some x, h⟩ else 0
  let V : ℕ × ℕ × ℕ → ℝ := fun x => if D.Retained (Ps * 2 ^ x.1) x.2.1 x.2.2 then W x.1 x.2.1 else 0
  have hV0 : ∀ x, 0 ≤ V x := fun x => by
    simp only [V]; split_ifs
    · exact hW _ _
    · exact le_rfl
  have hinj : Set.InjOn φ (F.filter (fun o => ¬ o.1 = none)) := by
    intro o ho o' ho' he
    obtain ⟨o, hov⟩ := o
    obtain ⟨o', hov'⟩ := o'
    have h1 := (Finset.mem_filter.mp ho).2
    have h2 := (Finset.mem_filter.mp ho').2
    apply Subtype.ext
    cases o with
    | none => exact absurd rfl h1
    | some x =>
      cases o' with
      | none => exact absurd rfl h2
      | some y =>
        have : x = y := he
        simp [this]
  have hφ : ∀ o ∈ F.filter (fun o => ¬ o.1 = none), f o = g (φ o) := by
    intro o ho
    obtain ⟨o, hov⟩ := o
    have h1 := (Finset.mem_filter.mp ho).2
    cases o with
    | none => exact absurd rfl h1
    | some x =>
      obtain ⟨m, i, j⟩ := x
      show f _ = (if h : D.Retained (Ps * 2 ^ m) i j then f ⟨some (m, i, j), h⟩ else 0)
      rw [dite_eq_left (show D.Retained (Ps * 2 ^ m) i j from hov)]
  have h2 : ∑ o ∈ F.filter (fun o => ¬ o.1 = none), f o =
      ∑ x ∈ (F.filter (fun o => ¬ o.1 = none)).image φ, g x := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl hφ
  have hgV : ∀ x, g x ≤ V x := fun x => by
    simp only [g, V]
    split_ifs with h
    · exact hsome x.1 x.2.1 x.2.2 h
    · exact le_rfl
  obtain ⟨A, B, C, hbox⟩ := box_exists ((F.filter (fun o => ¬ o.1 = none)).image φ)
  have hinner : ∀ m i, ∑ j ∈ Finset.range C, V (m, i, j) ≤
      (((Finset.range (D.count (Ps * 2 ^ m) i)).filter
        (D.Retained (Ps * 2 ^ m) i)).card : ℝ) * W m i := by
    intro m i
    have e : ∑ j ∈ Finset.range C, V (m, i, j) =
        ∑ j ∈ (Finset.range C).filter (D.Retained (Ps * 2 ^ m) i), W m i := by
      rw [Finset.sum_filter]
    rw [e, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hW m i)
    exact Nat.cast_le.mpr (Finset.card_le_card fun j hj => by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_range.mpr (retained_lt hj.2), hj.2⟩)
  have hzero : ∀ m i, D.M < i → (((Finset.range (D.count (Ps * 2 ^ m) i)).filter
        (D.Retained (Ps * 2 ^ m) i)).card : ℝ) * W m i = 0 := by
    intro m i hi
    have : (Finset.range (D.count (Ps * 2 ^ m) i)).filter (D.Retained (Ps * 2 ^ m) i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ h => absurd h.1 (by omega)
    rw [this]; simp
  have h3 : ∑ x ∈ (F.filter (fun o => ¬ o.1 = none)).image φ, g x ≤
      ∑ m ∈ Finset.range A, Z m := by
    calc ∑ x ∈ (F.filter (fun o => ¬ o.1 = none)).image φ, g x
        ≤ ∑ x ∈ (F.filter (fun o => ¬ o.1 = none)).image φ, V x :=
          Finset.sum_le_sum fun x _ => hgV x
      _ ≤ ∑ x ∈ Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C), V x :=
          Finset.sum_le_sum_of_subset_of_nonneg hbox (fun x _ _ => hV0 x)
      _ = ∑ m ∈ Finset.range A, ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range C, V (m, i, j) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_product]
      _ ≤ ∑ m ∈ Finset.range A, Z m := by
          refine Finset.sum_le_sum fun m _ => le_trans ?_ (hlev m)
          calc ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range C, V (m, i, j)
              ≤ ∑ i ∈ Finset.range B, (((Finset.range (D.count (Ps * 2 ^ m) i)).filter
                (D.Retained (Ps * 2 ^ m) i)).card : ℝ) * W m i :=
                Finset.sum_le_sum fun i _ => hinner m i
            _ = ∑ i ∈ (Finset.range B).filter (· ≤ D.M),
                (((Finset.range (D.count (Ps * 2 ^ m) i)).filter
                (D.Retained (Ps * 2 ^ m) i)).card : ℝ) * W m i := by
                rw [Finset.sum_filter_of_ne]
                intro i _ hne
                by_contra hle
                exact hne (hzero m i (by omega))
            _ ≤ ∑ i ∈ Finset.range (D.M + 1), (((Finset.range (D.count (Ps * 2 ^ m) i)).filter
                (D.Retained (Ps * 2 ^ m) i)).card : ℝ) * W m i := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => ?_)
                · rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr (by omega)
                · exact mul_nonneg (Nat.cast_nonneg _) (hW m i)
  have h4 : ∑ m ∈ Finset.range A, Z m ≤ ∑' m, Z m :=
    hZ.sum_le_tsum _ (fun m _ => hZ0 m)
  rw [h2]
  linarith

open Classical in
def LenBound (D : Levels) (Ps : ℝ) (ρ : ℕ → ℝ) (Kρ : ℝ) : Prop :=
  ∀ m i, i ≤ D.M →
    (((Finset.range (D.count (Ps * 2 ^ m) i)).filter (D.Retained (Ps * 2 ^ m) i)).card : ℝ) *
      D.len (Ps * 2 ^ m) i ≤ Kρ * (Ps * 2 ^ m) ^ ρ i

theorem Nf_nonneg {d Q ξ K Co Ci : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (hPs : 1 ≤ Ps) (hK : 0 ≤ K)
    (hCo : 0 ≤ Co) (hCi : 0 ≤ Ci) (o : Idx D Ps) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Nf D Ps d Q ξ K Co Ci o.1 s := by
  obtain ⟨o, ho⟩ := o
  match o, ho with
  | none, _ => simp only [Nf]; have := rpow_nonneg hs (-ξ); positivity
  | some (m, i, j), ho => exact Nf_some_nonneg hd hQ hPs hK hCo ho s

theorem Ucell_nonneg {d Q ξ η K Co Ci G : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (hPs : 1 ≤ Ps)
    (hK : 0 ≤ K) (hCo : 0 ≤ Co) (hCi : 0 ≤ Ci) (hG : 0 ≤ G) (e : ℕ → ℝ) (o : Idx D Ps) :
    0 ≤ Ucell d Q (gcell D Ps o.1) (Nf D Ps d Q ξ K Co Ci o.1) (gam d Q G η) e := by
  have hΩ : 0 ≤ Ωc d := by
    unfold Ωc; have := Real.Gamma_pos_of_pos (show 0 < d / 2 by linarith); positivity
  have ha : 0 ≤ (gcell D Ps o.1).a := by
    obtain ⟨o, ho⟩ := o
    match o, ho with
    | none, _ => simp [gcell, pcell]
    | some (m, i, j), ho =>
      obtain ⟨hP, ha, -⟩ := ord_facts (D := D) hPs ho
      simp only [gcell, pcell]; linarith
  unfold Ucell
  refine add_nonneg (setIntegral_nonneg rI_meas fun s hs => ?_)
    (Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _)
      (Nf_nonneg hd hQ hPs hK hCo hCi o (rad_nonneg d hQ (Nat.cast_nonneg n))))
  have hs0 : 0 ≤ s := (rad_nonneg d hQ ha).trans hs.1.le
  exact mul_nonneg (mul_nonneg (Nf_nonneg hd hQ hPs hK hCo hCi o hs0) (gam_nonneg hQ hG hs0))
    (mul_nonneg hΩ (rpow_nonneg hs0 _))

def Wf (D : Levels) (Ps d Q ξ η K Co G E : ℝ) (m i : ℕ) : ℝ :=
  (1 + K) * Co * (2 ^ ξ * (2 * d) ^ ξ * Q ^ (ξ / d) *
    (Ps * 2 ^ m) ^ (ξ - (d - 1) / 2 * D.u i)) *
    ((D.len (Ps * 2 ^ m) i + 1) * (1 + 2 * (Ps * 2 ^ m)) ^ η * (G * Ωc d / (d * Q) + E))

theorem Wf_nonneg {d Q ξ η K Co G E : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (hPs : 1 ≤ Ps) (hK : 0 ≤ K)
    (hCo : 0 ≤ Co) (hG : 0 ≤ G) (hE : 0 ≤ E) (m i : ℕ) :
    0 ≤ Wf D Ps d Q ξ η K Co G E m i := by
  have hP := scale_pos hPs m
  have hl := D.len_pos (by linarith : 0 < Ps * 2 ^ m) i
  have hΩ : 0 ≤ Ωc d := by
    unfold Ωc; have := Real.Gamma_pos_of_pos (show 0 < d / 2 by linarith); positivity
  have hd0 : 0 < d := by linarith
  unfold Wf
  have : 0 ≤ (Ps * 2 ^ m) ^ (ξ - (d - 1) / 2 * D.u i) := rpow_nonneg (by linarith) _
  have : 0 ≤ (1 + 2 * (Ps * 2 ^ m)) ^ η := rpow_nonneg (by linarith) _
  positivity

theorem U_some_le {d Q ξ η K Co Ci G E : ℝ} (hd : 3 ≤ d) (hQ : 1 ≤ Q) (hPs : 4 ≤ Ps)
    (hξ : 0 ≤ ξ) (hξd : ξ < d) (hη : 0 ≤ η) (hK : 0 ≤ K) (hCo : 0 ≤ Co) (hCi : 0 ≤ Ci)
    (hG : 0 ≤ G) (hE : 0 ≤ E) (hu0 : 1 / d ≤ D.u 0) {g : ℝ → ℝ} {e : ℕ → ℝ}
    (hgm : Measurable g) (hg : ∀ s, 0 < s → |g s| ≤ gam d Q G η s)
    (he : ∀ n : ℕ, |e n| ≤ E * (n:ℝ) ^ η) (he0 : ∀ n : ℕ, (n:ℝ) ≤ Ps → e n = 0)
    {m i j : ℕ} (ho : D.Retained (Ps * 2 ^ m) i j) :
    Ucell d Q (gcell D Ps (some (m, i, j))) (Nf D Ps d Q ξ K Co Ci (some (m, i, j)))
      (gam d Q G η) e ≤ Wf D Ps d Q ξ η K Co G E m i := by
  obtain ⟨-, -, hU⟩ := gcell_U hd hQ hPs hξ hξd hη hK hCo hCi hG hE hgm hg he he0
    (some (m, i, j)) ho
  refine hU.trans ?_
  obtain ⟨hP, ha, hY1, hY2, hb, hu, hu1, -⟩ := ord_facts (D := D) (by linarith) ho
  have hN := N_ord (ξ := ξ) (α := (d - 1) / 2) (by linarith) hQ hP ha hY1 hY2 hb (hu0.trans hu)
    hu1 hξ (by linarith)
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hΩ : 0 ≤ Ωc d := by
    unfold Ωc; have := Real.Gamma_pos_of_pos (show 0 < d / 2 by linarith); positivity
  have hlen := D.len_pos (by linarith : 0 < Ps * 2 ^ m) i
  set P := Ps * 2 ^ m
  set a := D.left P i j
  set Y := D.len P i
  have hc0 : 0 ≤ Nf D Ps d Q ξ K Co Ci (some (m, i, j)) 0 :=
    Nf_some_nonneg (by linarith) hQ0 (by linarith) hK hCo ho 0
  have hcle : Nf D Ps d Q ξ K Co Ci (some (m, i, j)) 0 ≤
      (1 + K) * Co * (2 ^ ξ * (2 * d) ^ ξ * Q ^ (ξ / d) * P ^ (ξ - (d - 1) / 2 * D.u i)) := by
    simp only [Nf, gcell, pcell]
    exact mul_le_mul_of_nonneg_left hN (by positivity)
  have hbP : a + Y ≤ 2 * P := hb
  have ha0 : 0 ≤ a := by linarith
  have hpow1 : (1 + (a + Y)) ^ η ≤ (1 + 2 * P) ^ η :=
    rpow_le_rpow (by linarith) (by linarith) hη
  have hpow2 : (a + Y) ^ η ≤ (1 + 2 * P) ^ η := rpow_le_rpow (by linarith) (by linarith) hη
  have hp0 : 0 ≤ (1 + (a + Y)) ^ η := rpow_nonneg (by linarith) _
  have hbr : G * (1 + (a + Y)) ^ η * Ωc d * (a + Y - a) / (d * Q) + E * (a + Y) ^ η * (a + Y - a + 1)
      ≤ (Y + 1) * (1 + 2 * P) ^ η * (G * Ωc d / (d * Q) + E) := by
    rw [show a + Y - a = Y by ring]
    have h1 : G * (1 + (a + Y)) ^ η * Ωc d * Y / (d * Q) ≤
        (Y + 1) * (1 + 2 * P) ^ η * (G * Ωc d / (d * Q)) := by
      rw [show G * (1 + (a + Y)) ^ η * Ωc d * Y / (d * Q) =
        Y * (1 + (a + Y)) ^ η * (G * Ωc d / (d * Q)) by ring]
      have : 0 ≤ G * Ωc d / (d * Q) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hpow1 hp0 (by linarith)) this
    have h2 : E * (a + Y) ^ η * (Y + 1) ≤ (Y + 1) * (1 + 2 * P) ^ η * E := by
      rw [show E * (a + Y) ^ η * (Y + 1) = (Y + 1) * (a + Y) ^ η * E by ring]
      gcongr
    calc _ ≤ (Y + 1) * (1 + 2 * P) ^ η * (G * Ωc d / (d * Q)) + (Y + 1) * (1 + 2 * P) ^ η * E :=
          add_le_add h1 h2
      _ = _ := by ring
  have hbr0 : 0 ≤ G * (1 + (a + Y)) ^ η * Ωc d * (a + Y - a) / (d * Q) +
      E * (a + Y) ^ η * (a + Y - a + 1) := by
    rw [show a + Y - a = Y by ring]
    have : 0 ≤ (1 + (a + Y)) ^ η := rpow_nonneg (by linarith) _
    have : 0 ≤ (a + Y) ^ η := rpow_nonneg (by linarith) _
    positivity
  simp only [gcell, pcell]
  unfold Wf
  exact mul_le_mul hcle hbr hbr0 (by
    have : 0 ≤ P ^ (ξ - (d - 1) / 2 * D.u i) := rpow_nonneg (by linarith) _
    positivity)

theorem pow_two_neg {ς : ℝ} (m : ℕ) : ((2:ℝ) ^ m) ^ (-ς) = ((2:ℝ) ^ (-ς)) ^ m := by
  rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_mul (by norm_num), mul_comm]

open Classical in
theorem lev_le {d Q ξ η K Co G E Kρ ς : ℝ} {ρ : ℕ → ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (hPs : 1 ≤ Ps)
    (hς : 0 ≤ ς)
    (hη : 0 ≤ η) (hK : 0 ≤ K) (hCo : 0 ≤ Co) (hG : 0 ≤ G) (hE : 0 ≤ E) (hKρ : 0 ≤ Kρ)
    (hlen : LenBound D Ps ρ Kρ)
    (hexp : ∀ i ≤ D.M, ξ + η - (d - 1) / 2 * D.u i + ρ i ≤ -ς) (m : ℕ) :
    ∑ i ∈ Finset.range (D.M + 1),
      (((Finset.range (D.count (Ps * 2 ^ m) i)).filter (D.Retained (Ps * 2 ^ m) i)).card : ℝ) *
        Wf D Ps d Q ξ η K Co G E m i ≤
      (D.M + 1) * (2 * Kρ * ((1 + K) * Co * 2 ^ ξ * (2 * d) ^ ξ * 3 ^ η) * Q ^ (ξ / d) *
        (G * Ωc d / (d * Q) + E)) * ((2:ℝ) ^ (-ς)) ^ m := by
  have hP := scale_pos hPs m
  have hP0 : 0 < Ps * 2 ^ m := by linarith
  have hΩ : 0 ≤ Ωc d := by
    unfold Ωc; have := Real.Gamma_pos_of_pos (show 0 < d / 2 by linarith); positivity
  have hd0 : 0 < d := by linarith
  set P := Ps * 2 ^ m
  set X := G * Ωc d / (d * Q) + E
  have hX : 0 ≤ X := by positivity
  set A := (1 + K) * Co * 2 ^ ξ * (2 * d) ^ ξ * 3 ^ η
  have hA : 0 ≤ A := by positivity
  have hterm : ∀ i ∈ Finset.range (D.M + 1),
      (((Finset.range (D.count P i)).filter (D.Retained P i)).card : ℝ) *
        Wf D Ps d Q ξ η K Co G E m i ≤
      2 * Kρ * A * Q ^ (ξ / d) * X * ((2:ℝ) ^ (-ς)) ^ m := by
    intro i hi
    have hiM : i ≤ D.M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set c := (((Finset.range (D.count P i)).filter (D.Retained P i)).card : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hY1 : 1 ≤ D.len P i :=
      (one_le_rpow hP (by linarith [(u_le_last D hiM).trans D.last.le])).trans (len_ge hP i)
    have hcY : c * (D.len P i + 1) ≤ 2 * (Kρ * P ^ ρ i) := by
      have := hlen m i hiM
      nlinarith
    have h3 : (1 + 2 * P) ^ η ≤ 3 ^ η * P ^ η := by
      rw [← mul_rpow (by norm_num) hP0.le]
      exact rpow_le_rpow (by linarith) (by linarith) hη
    have hexpi : P ^ (ξ - (d - 1) / 2 * D.u i) * P ^ ρ i * P ^ η ≤ ((2:ℝ) ^ (-ς)) ^ m := by
      rw [← rpow_add hP0, ← rpow_add hP0, ← pow_two_neg]
      calc P ^ (ξ - (d - 1) / 2 * D.u i + ρ i + η) ≤ P ^ (-ς) :=
            rpow_le_rpow_of_exponent_le hP (by linarith [hexp i hiM])
        _ ≤ ((2:ℝ) ^ m) ^ (-ς) := by
            apply rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
            simp only [P]; exact le_mul_of_one_le_left (by positivity) hPs
    have hpe : 0 ≤ P ^ (ξ - (d - 1) / 2 * D.u i) := rpow_nonneg hP0.le _
    have hQx : 0 ≤ Q ^ (ξ / d) := rpow_nonneg hQ.le _
    have hpη : 0 ≤ (1 + 2 * P) ^ η := rpow_nonneg (by linarith) _
    have hB : 0 ≤ (1 + K) * Co * 2 ^ ξ * (2 * d) ^ ξ * Q ^ (ξ / d) := by positivity
    calc c * Wf D Ps d Q ξ η K Co G E m i
        = ((1 + K) * Co * 2 ^ ξ * (2 * d) ^ ξ * Q ^ (ξ / d)) * P ^ (ξ - (d - 1) / 2 * D.u i) *
            (c * (D.len P i + 1)) * (1 + 2 * P) ^ η * X := by unfold Wf; ring
      _ ≤ ((1 + K) * Co * 2 ^ ξ * (2 * d) ^ ξ * Q ^ (ξ / d)) * P ^ (ξ - (d - 1) / 2 * D.u i) *
            (2 * (Kρ * P ^ ρ i)) * (3 ^ η * P ^ η) * X := by
          gcongr
      _ = 2 * Kρ * A * Q ^ (ξ / d) * X *
            (P ^ (ξ - (d - 1) / 2 * D.u i) * P ^ ρ i * P ^ η) := by simp only [A]; ring
      _ ≤ 2 * Kρ * A * Q ^ (ξ / d) * X * ((2:ℝ) ^ (-ς)) ^ m := by gcongr
  calc _ ≤ ∑ i ∈ Finset.range (D.M + 1), 2 * Kρ * A * Q ^ (ξ / d) * X * ((2:ℝ) ^ (-ς)) ^ m :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem transform_bound (D : Levels) {d ξ η Kρ ς : ℝ} {ρ : ℕ → ℝ} (hd : 3 ≤ d) (hξ : 0 ≤ ξ)
    (hξα : ξ ≤ (d-1)/2) (hαk : (d-1)/2 ≤ D.k) (hu0 : 1 / d ≤ D.u 0) (hη : 0 ≤ η) (hς : 0 < ς)
    (hKρ : 0 ≤ Kρ) (hexp : ∀ i ≤ D.M, ξ + η - (d - 1) / 2 * D.u i + ρ i ≤ -ς) :
    ∃ A P₀ : ℝ, 0 ≤ A ∧ ∀ {Q Ps : ℝ} (hQ : 1 ≤ Q) (hPs : max 4 P₀ ≤ Ps) (hPQ : Ps ≤ Q)
      (hinit : InitAdm D Ps) (hlev : LevelAdm D Ps), LenBound D Ps ρ Kρ →
      ∀ {g : ℝ → ℝ} {e : ℕ → ℝ} {G E : ℝ}, 0 ≤ G → 0 ≤ E → Measurable g →
      (∀ s, 0 < s → |g s| ≤ gam d Q G η s) → (∀ n : ℕ, |e n| ≤ E * (n:ℝ) ^ η) →
      (∀ n : ℕ, (n:ℝ) ≤ Ps → e n = 0) →
      ∃ N : Idx D Ps → ℝ → ℝ,
        (gscheme (d := d) (Q := Q) D Ps (by linarith) (by linarith)
          (by have := D.two_le; omega) (by linarith [le_max_left 4 P₀]) hinit hlev).Dom ξ N
            (gam d Q G η) g e ∧
        ∀ t : ℝ, (1 + |t|) ^ ξ * |(gscheme (d := d) (Q := Q) D Ps (by linarith) (by linarith)
          (by have := D.two_le; omega) (by linarith [le_max_left 4 P₀]) hinit hlev).T g e t| ≤
          A * (G * (1 + Ps) ^ η * (Ps / Q) ^ ((d - ξ) / d) + Q ^ (ξ / d) * (G / Q + E)) := by
  have hk : 0 < D.k := by have := D.two_le; omega
  have hk1 : 1 ≤ D.k := hk
  have hd0 : 0 < d := by linarith
  have hξd : ξ < d := by linarith
  obtain ⟨Co, hCo0, hCo⟩ := ker_ord (k := D.k) hd hk1 hξ hξα hαk
  obtain ⟨Ci, hCi0, hCi⟩ := ker_init (k := D.k) hd hξ hξα
  obtain ⟨K, P₀, hK0, hP₀, hW⟩ := wsum_uniform D (d := d) (by linarith)
  have hΩ : 0 ≤ Ωc d := by
    unfold Ωc; have := Real.Gamma_pos_of_pos (show 0 < d / 2 by linarith); positivity
  set r : ℝ := (2:ℝ) ^ (-ς)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set A' : ℝ := (1 + K) * Co * 2 ^ ξ * (2 * d) ^ ξ * 3 ^ η
  set A : ℝ := Ci * (1 + K) * Ωc d / (d - ξ) +
    (D.M + 1) * (2 * Kρ * A') * (Ωc d / d + 1) / (1 - r)
  have hA' : 0 ≤ A' := by positivity
  have hdξ : 0 < d - ξ := by linarith
  have h1r : 0 < 1 - r := by linarith
  refine ⟨A, P₀, by positivity, fun {Q Ps} hQ hPs hPQ hinit hlev hlen {g e G E} hG hE hgm hg
    he he0 => ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hP4 : 4 ≤ Ps := (le_max_left _ _).trans hPs
  have hPs' : P₀ ≤ Ps := (le_max_right _ _).trans hPs
  set σ := gscheme (d := d) (Q := Q) D Ps (by linarith) (by linarith)
    (by have := D.two_le; omega) (by linarith [le_max_left 4 P₀]) hinit hlev
  set N : Idx D Ps → ℝ → ℝ := fun o => Nf D Ps d Q ξ K Co Ci o.1
  set X : ℝ := G * Ωc d / (d * Q) + E
  set Z : ℕ → ℝ := fun m =>
    (D.M + 1) * (2 * Kρ * A' * Q ^ (ξ / d) * X) * r ^ m
  have hX : 0 ≤ X := by positivity
  have hZ0 : ∀ m, 0 ≤ Z m := fun m => by simp only [Z]; positivity
  have hZs : Summable Z := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hZt : ∑' m, Z m = (D.M + 1) * (2 * Kρ * A' * Q ^ (ξ / d) * X) / (1 - r) := by
    simp only [Z]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    field_simp
  set Vn : ℝ := Ci * (1 + K) * G * (1 + Ps) ^ η * Ωc d * (Ps / Q) ^ ((d - ξ) / d) / (d - ξ)
  have hcellU := fun (o : Idx D Ps) =>
    gcell_U (D := D) hd hQ hP4 hξ hξd hη hK0 hCo0.le hCi0.le hG hE hgm hg he he0 o.1 o.2
  have hbound : ∀ F : Finset (Idx D Ps), ∑ o ∈ F, σ.U N (gam d Q G η) e o ≤ Vn + ∑' m, Z m :=
    sum_idx_le (f := fun o => σ.U N (gam d Q G η) e o)
      (fun o => Ucell_nonneg (by linarith) hQ0 (by linarith) hK0 hCo0.le hCi0.le hG e o)
      (fun m i => Wf_nonneg (by linarith) hQ0 (by linarith) hK0 hCo0.le hG hE m i)
      (hcellU (inone D Ps)).2.2
      (fun m i j h => U_some_le hd hQ hP4 hξ hξd hη hK0 hCo0.le hCi0.le hG hE hu0 hgm hg he he0 h)
      (fun m => lev_le (by linarith) hQ0 (by linarith) hς.le hη hK0 hCo0.le hG hE hKρ hlen hexp m)
      hZs hZ0
  have hdom : σ.Dom ξ N (gam d Q G η) g e :=
    { xi := hξ
      ker := fun o s hs t => gker hd hξ hξα hαk hu0 hQ hP4 hPQ hK0 hCo hCi hinit hlev
        (fun o s hs => hW hQ0 hPs' hinit hlev o s hs) o s hs t
      dens := hg
      meas := hgm
      int := fun o => (hcellU o).1
      gint := fun o => (hcellU o).2.1
      summ := summable_of_sum_le
        (fun o => Ucell_nonneg (by linarith) hQ0 (by linarith) hK0 hCo0.le hCi0.le hG e o) hbound }
  refine ⟨N, hdom, fun t => (Scheme.T_bound hd0 hQ0 hdom t).trans ?_⟩
  have htsum : ∑' o, σ.U N (gam d Q G η) e o ≤ Vn + ∑' m, Z m :=
    hdom.summ.tsum_le_of_sum_le hbound
  refine htsum.trans ?_
  rw [hZt]
  have hX' : X ≤ (Ωc d / d + 1) * (G / Q + E) := by
    simp only [X]
    have : G * Ωc d / (d * Q) = Ωc d / d * (G / Q) := by field_simp
    rw [this]
    have h1 : 0 ≤ Ωc d / d * (G / Q) := by positivity
    have h2 : Ωc d / d * E ≥ 0 := by positivity
    have h3 : G / Q ≥ 0 := by positivity
    nlinarith
  have hQx : 0 ≤ Q ^ (ξ / d) := rpow_nonneg hQ0.le _
  have hT1 : Vn = Ci * (1 + K) * Ωc d / (d - ξ) * (G * (1 + Ps) ^ η * (Ps / Q) ^ ((d - ξ) / d)) := by
    simp only [Vn]; ring
  have hT2 : (D.M + 1) * (2 * Kρ * A' * Q ^ (ξ / d) * X) / (1 - r) ≤
      (D.M + 1) * (2 * Kρ * A') * (Ωc d / d + 1) / (1 - r) * (Q ^ (ξ / d) * (G / Q + E)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1r]
    have : 0 ≤ (D.M + 1 : ℝ) * (2 * Kρ * A') * Q ^ (ξ / d) := by positivity
    calc (D.M + 1 : ℝ) * (2 * Kρ * A' * Q ^ (ξ / d) * X) =
        ((D.M + 1 : ℝ) * (2 * Kρ * A') * Q ^ (ξ / d)) * X := by ring
      _ ≤ ((D.M + 1 : ℝ) * (2 * Kρ * A') * Q ^ (ξ / d)) * ((Ωc d / d + 1) * (G / Q + E)) :=
          mul_le_mul_of_nonneg_left hX' this
      _ = _ := by ring
  set a1 := Ci * (1 + K) * Ωc d / (d - ξ)
  set a2 := (D.M + 1) * (2 * Kρ * A') * (Ωc d / d + 1) / (1 - r)
  set Y1 := G * (1 + Ps) ^ η * (Ps / Q) ^ ((d - ξ) / d)
  set Y2 := Q ^ (ξ / d) * (G / Q + E)
  have ha1 : 0 ≤ a1 := by positivity
  have ha2 : 0 ≤ a2 := by positivity
  have hY1 : 0 ≤ Y1 := by
    have : 0 ≤ (1 + Ps) ^ η := rpow_nonneg (by linarith) _
    have : 0 ≤ (Ps / Q) ^ ((d - ξ) / d) := rpow_nonneg (by positivity) _
    positivity
  have hY2 : 0 ≤ Y2 := by positivity
  have e : A * (Y1 + Y2) = a1 * Y1 + a2 * Y2 + (a1 * Y2 + a2 * Y1) := by simp only [A]; ring
  rw [e, hT1]
  have : 0 ≤ a1 * Y2 + a2 * Y1 := by positivity
  linarith

end Selberg.Radial
